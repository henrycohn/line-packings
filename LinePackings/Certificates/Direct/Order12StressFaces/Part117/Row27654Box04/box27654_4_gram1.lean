module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box04.Bounds

/-! # Gram checks for row 27654 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram0_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_4_gram1_run0 : Option (Grid 12) := box27654_4_gram1_run0Rows.map Grid.ofRows
private theorem box27654_4_gram1_run0_eq : (box27654_4_gram0_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_4_gram1_run0 := by decide +kernel

private theorem box27654_4_gram1_run : box27654_4_gram0_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_4_gram1_run0 :=
  box27654_4_gram1_run0_eq

private def box27654_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram1_run0 0 0 1 7 (-101004760933428) false).map Grid.toRows)
private def box27654_4_gram1_left : Option (Grid 12) := box27654_4_gram1_leftRows.map Grid.ofRows
private theorem box27654_4_gram1_left_eq : splitChild? row27654Orientation.signs box27654_4_gram1_run0 0 0 1 7 (-101004760933428) false = box27654_4_gram1_left := by decide +kernel

private def box27654_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram1_run0 0 0 1 7 (-101004760933428) true).map Grid.toRows)
private def box27654_4_gram1_right : Option (Grid 12) := box27654_4_gram1_rightRows.map Grid.ofRows
private theorem box27654_4_gram1_right_eq : splitChild? row27654Orientation.signs box27654_4_gram1_run0 0 0 1 7 (-101004760933428) true = box27654_4_gram1_right := by decide +kernel

private theorem box27654_4_gram2_run : box27654_4_gram1_left.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram1_left :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram1_left

private def box27654_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram1_left 0 0 0 7 (65789690051755) false).map Grid.toRows)
private def box27654_4_gram2_left : Option (Grid 12) := box27654_4_gram2_leftRows.map Grid.ofRows
private theorem box27654_4_gram2_left_eq : splitChild? row27654Orientation.signs box27654_4_gram1_left 0 0 0 7 (65789690051755) false = box27654_4_gram2_left := by decide +kernel

private def box27654_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram1_left 0 0 0 7 (65789690051755) true).map Grid.toRows)
private def box27654_4_gram2_right : Option (Grid 12) := box27654_4_gram2_rightRows.map Grid.ofRows
private theorem box27654_4_gram2_right_eq : splitChild? row27654Orientation.signs box27654_4_gram1_left 0 0 0 7 (65789690051755) true = box27654_4_gram2_right := by decide +kernel

private def box27654_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram2_left.bind (run row27654Orientation.signs 18 0x80b4b084b0747082b07280728790849098708720b2878493708280728790987097408720))).map Grid.toRows)
private def box27654_4_gram3_run0 : Option (Grid 12) := box27654_4_gram3_run0Rows.map Grid.ofRows
private theorem box27654_4_gram3_run0_eq : (box27654_4_gram2_left.bind (run row27654Orientation.signs 18 0x80b4b084b0747082b07280728790849098708720b2878493708280728790987097408720)) = box27654_4_gram3_run0 := by decide +kernel

private theorem box27654_4_gram3_run : box27654_4_gram2_left.bind (run row27654Orientation.signs 18 0x80b4b084b0747082b07280728790849098708720b2878493708280728790987097408720) = box27654_4_gram3_run0 :=
  box27654_4_gram3_run0_eq

def box27654_4_gram3 : Tree 12 := .close 18 0x80b4b084b0747082b07280728790849098708720b2878493708280728790987097408720
private theorem box27654_4_gram3_checked : box27654_4_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram3_run (by decide +kernel)

private theorem box27654_4_gram4_run : box27654_4_gram2_right.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram2_right :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram2_right

private def box27654_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram2_right 0 0 1 7 (-142554671436187) false).map Grid.toRows)
private def box27654_4_gram4_left : Option (Grid 12) := box27654_4_gram4_leftRows.map Grid.ofRows
private theorem box27654_4_gram4_left_eq : splitChild? row27654Orientation.signs box27654_4_gram2_right 0 0 1 7 (-142554671436187) false = box27654_4_gram4_left := by decide +kernel

private def box27654_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram2_right 0 0 1 7 (-142554671436187) true).map Grid.toRows)
private def box27654_4_gram4_right : Option (Grid 12) := box27654_4_gram4_rightRows.map Grid.ofRows
private theorem box27654_4_gram4_right_eq : splitChild? row27654Orientation.signs box27654_4_gram2_right 0 0 1 7 (-142554671436187) true = box27654_4_gram4_right := by decide +kernel

private def box27654_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_4_gram5_run0 : Option (Grid 12) := box27654_4_gram5_run0Rows.map Grid.ofRows
private theorem box27654_4_gram5_run0_eq : (box27654_4_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_4_gram5_run0 := by decide +kernel

private theorem box27654_4_gram5_run : box27654_4_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_4_gram5_run0 :=
  box27654_4_gram5_run0_eq

def box27654_4_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_4_gram5_checked : box27654_4_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram5_run (by decide +kernel)

private def box27654_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_4_gram6_run0 : Option (Grid 12) := box27654_4_gram6_run0Rows.map Grid.ofRows
private theorem box27654_4_gram6_run0_eq : (box27654_4_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_4_gram6_run0 := by decide +kernel

private theorem box27654_4_gram6_run : box27654_4_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_4_gram6_run0 :=
  box27654_4_gram6_run0_eq

private def box27654_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram6_run0 0 0 0 7 (89097252155325) false).map Grid.toRows)
private def box27654_4_gram6_left : Option (Grid 12) := box27654_4_gram6_leftRows.map Grid.ofRows
private theorem box27654_4_gram6_left_eq : splitChild? row27654Orientation.signs box27654_4_gram6_run0 0 0 0 7 (89097252155325) false = box27654_4_gram6_left := by decide +kernel

private def box27654_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram6_run0 0 0 0 7 (89097252155325) true).map Grid.toRows)
private def box27654_4_gram6_right : Option (Grid 12) := box27654_4_gram6_rightRows.map Grid.ofRows
private theorem box27654_4_gram6_right_eq : splitChild? row27654Orientation.signs box27654_4_gram6_run0 0 0 0 7 (89097252155325) true = box27654_4_gram6_right := by decide +kernel

private def box27654_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram6_left.bind (run row27654Orientation.signs 4 0x8072872150212170))).map Grid.toRows)
private def box27654_4_gram7_run0 : Option (Grid 12) := box27654_4_gram7_run0Rows.map Grid.ofRows
private theorem box27654_4_gram7_run0_eq : (box27654_4_gram6_left.bind (run row27654Orientation.signs 4 0x8072872150212170)) = box27654_4_gram7_run0 := by decide +kernel

private theorem box27654_4_gram7_run : box27654_4_gram6_left.bind (run row27654Orientation.signs 4 0x8072872150212170) = box27654_4_gram7_run0 :=
  box27654_4_gram7_run0_eq

private def box27654_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram7_run0 0 0 1 7 (-121779716184808) false).map Grid.toRows)
private def box27654_4_gram7_left : Option (Grid 12) := box27654_4_gram7_leftRows.map Grid.ofRows
private theorem box27654_4_gram7_left_eq : splitChild? row27654Orientation.signs box27654_4_gram7_run0 0 0 1 7 (-121779716184808) false = box27654_4_gram7_left := by decide +kernel

private def box27654_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram7_run0 0 0 1 7 (-121779716184808) true).map Grid.toRows)
private def box27654_4_gram7_right : Option (Grid 12) := box27654_4_gram7_rightRows.map Grid.ofRows
private theorem box27654_4_gram7_right_eq : splitChild? row27654Orientation.signs box27654_4_gram7_run0 0 0 1 7 (-121779716184808) true = box27654_4_gram7_right := by decide +kernel

private def box27654_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram7_left.bind (run row27654Orientation.signs 26 0x7481847187518451872187908490987085b721b7b17584938072b5428571425187909870974042b7b28754719741872185212170))).map Grid.toRows)
private def box27654_4_gram8_run0 : Option (Grid 12) := box27654_4_gram8_run0Rows.map Grid.ofRows
private theorem box27654_4_gram8_run0_eq : (box27654_4_gram7_left.bind (run row27654Orientation.signs 26 0x7481847187518451872187908490987085b721b7b17584938072b5428571425187909870974042b7b28754719741872185212170)) = box27654_4_gram8_run0 := by decide +kernel

private theorem box27654_4_gram8_run : box27654_4_gram7_left.bind (run row27654Orientation.signs 26 0x7481847187518451872187908490987085b721b7b17584938072b5428571425187909870974042b7b28754719741872185212170) = box27654_4_gram8_run0 :=
  box27654_4_gram8_run0_eq

def box27654_4_gram8 : Tree 12 := .close 26 0x7481847187518451872187908490987085b721b7b17584938072b5428571425187909870974042b7b28754719741872185212170
private theorem box27654_4_gram8_checked : box27654_4_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram8_run (by decide +kernel)

private def box27654_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram7_right.bind (run row27654Orientation.signs 32 0x80b7b08480728452b071425187414270845085b742858475b175857187215021879084909870b54085b721b7b175b0728072b0718721502187908590b540854021b7b287b1758593b0728072879084909870b5409540b2878493b0728072b071879098704350b287b175807287909870974054719741))).map Grid.toRows)
private def box27654_4_gram9_run0 : Option (Grid 12) := box27654_4_gram9_run0Rows.map Grid.ofRows
private theorem box27654_4_gram9_run0_eq : (box27654_4_gram7_right.bind (run row27654Orientation.signs 32 0x80b7b08480728452b071425187414270845085b742858475b175857187215021879084909870b54085b721b7b175b0728072b0718721502187908590b540854021b7b287b1758593b0728072879084909870b5409540b2878493b0728072b071879098704350b287b175807287909870974054719741)) = box27654_4_gram9_run0 := by decide +kernel

private def box27654_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram9_run0.bind (run row27654Orientation.signs 27 0x80b7b08480728452b071425187414270845085b742858475b175857187215021879084909870b54085b721b7b175b0728072b0718721))).map Grid.toRows)
private def box27654_4_gram9_run32 : Option (Grid 12) := box27654_4_gram9_run32Rows.map Grid.ofRows
private theorem box27654_4_gram9_run32_eq : (box27654_4_gram9_run0.bind (run row27654Orientation.signs 27 0x80b7b08480728452b071425187414270845085b742858475b175857187215021879084909870b54085b721b7b175b0728072b0718721)) = box27654_4_gram9_run32 := by decide +kernel

private theorem box27654_4_gram9_run : box27654_4_gram7_right.bind (run row27654Orientation.signs 59 0x80b7b08480728452b071425187414270845085b742858475b175857187215021879084909870b54085b721b7b175b0728072b0718721502187908590b540854021b7b287b1758593b0728072879084909870b5409540b2878493b0728072b071879098704350b287b175807287909870974054719741) = box27654_4_gram9_run32 :=
  run_from_eq row27654Orientation.signs 32 27 0x80b7b08480728452b071425187414270845085b742858475b175857187215021879084909870b54085b721b7b175b0728072b0718721502187908590b540854021b7b287b1758593b0728072879084909870b5409540b2878493b0728072b071879098704350b287b175807287909870974054719741 box27654_4_gram9_run0_eq (box27654_4_gram9_run32_eq)

def box27654_4_gram9 : Tree 12 := .close 59 0x80b7b08480728452b071425187414270845085b742858475b175857187215021879084909870b54085b721b7b175b0728072b0718721502187908590b540854021b7b287b1758593b0728072879084909870b5409540b2878493b0728072b071879098704350b287b175807287909870974054719741
private theorem box27654_4_gram9_checked : box27654_4_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram9_run (by decide +kernel)

def box27654_4_gram7 : Tree 12 := .split 4 0x8072872150212170 1 7 (-121779716184808) box27654_4_gram8 box27654_4_gram9
private theorem box27654_4_gram7_checked : box27654_4_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram7_run box27654_4_gram7_left_eq box27654_4_gram7_right_eq box27654_4_gram8_checked box27654_4_gram9_checked

private theorem box27654_4_gram10_run : box27654_4_gram6_right.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram6_right :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram6_right

private def box27654_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram6_right 0 0 1 7 (-121779716184808) false).map Grid.toRows)
private def box27654_4_gram10_left : Option (Grid 12) := box27654_4_gram10_leftRows.map Grid.ofRows
private theorem box27654_4_gram10_left_eq : splitChild? row27654Orientation.signs box27654_4_gram6_right 0 0 1 7 (-121779716184808) false = box27654_4_gram10_left := by decide +kernel

private def box27654_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram6_right 0 0 1 7 (-121779716184808) true).map Grid.toRows)
private def box27654_4_gram10_right : Option (Grid 12) := box27654_4_gram10_rightRows.map Grid.ofRows
private theorem box27654_4_gram10_right_eq : splitChild? row27654Orientation.signs box27654_4_gram6_right 0 0 1 7 (-121779716184808) true = box27654_4_gram10_right := by decide +kernel

private def box27654_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram10_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_4_gram11_run0 : Option (Grid 12) := box27654_4_gram11_run0Rows.map Grid.ofRows
private theorem box27654_4_gram11_run0_eq : (box27654_4_gram10_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_4_gram11_run0 := by decide +kernel

private theorem box27654_4_gram11_run : box27654_4_gram10_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_4_gram11_run0 :=
  box27654_4_gram11_run0_eq

def box27654_4_gram11 : Tree 12 := .close 1 0x7210
private theorem box27654_4_gram11_checked : box27654_4_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram11_run (by decide +kernel)

private def box27654_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram10_right.bind (run row27654Orientation.signs 10 0xb28797537341534143509540a451504154715071))).map Grid.toRows)
private def box27654_4_gram12_run0 : Option (Grid 12) := box27654_4_gram12_run0Rows.map Grid.ofRows
private theorem box27654_4_gram12_run0_eq : (box27654_4_gram10_right.bind (run row27654Orientation.signs 10 0xb28797537341534143509540a451504154715071)) = box27654_4_gram12_run0 := by decide +kernel

private theorem box27654_4_gram12_run : box27654_4_gram10_right.bind (run row27654Orientation.signs 10 0xb28797537341534143509540a451504154715071) = box27654_4_gram12_run0 :=
  box27654_4_gram12_run0_eq

private def box27654_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram12_run0 0 0 0 7 (100751033207110) false).map Grid.toRows)
private def box27654_4_gram12_left : Option (Grid 12) := box27654_4_gram12_leftRows.map Grid.ofRows
private theorem box27654_4_gram12_left_eq : splitChild? row27654Orientation.signs box27654_4_gram12_run0 0 0 0 7 (100751033207110) false = box27654_4_gram12_left := by decide +kernel

private def box27654_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram12_run0 0 0 0 7 (100751033207110) true).map Grid.toRows)
private def box27654_4_gram12_right : Option (Grid 12) := box27654_4_gram12_rightRows.map Grid.ofRows
private theorem box27654_4_gram12_right_eq : splitChild? row27654Orientation.signs box27654_4_gram12_run0 0 0 0 7 (100751033207110) true = box27654_4_gram12_right := by decide +kernel

private def box27654_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram12_left.bind (run row27654Orientation.signs 22 0x85bab175a8b2b532b2819870b170a097b287b175b9749253b0728072b352b532872192703270217097407310))).map Grid.toRows)
private def box27654_4_gram13_run0 : Option (Grid 12) := box27654_4_gram13_run0Rows.map Grid.ofRows
private theorem box27654_4_gram13_run0_eq : (box27654_4_gram12_left.bind (run row27654Orientation.signs 22 0x85bab175a8b2b532b2819870b170a097b287b175b9749253b0728072b352b532872192703270217097407310)) = box27654_4_gram13_run0 := by decide +kernel

private theorem box27654_4_gram13_run : box27654_4_gram12_left.bind (run row27654Orientation.signs 22 0x85bab175a8b2b532b2819870b170a097b287b175b9749253b0728072b352b532872192703270217097407310) = box27654_4_gram13_run0 :=
  box27654_4_gram13_run0_eq

private def box27654_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram13_run0 0 0 1 7 (-111392238559118) false).map Grid.toRows)
private def box27654_4_gram13_left : Option (Grid 12) := box27654_4_gram13_leftRows.map Grid.ofRows
private theorem box27654_4_gram13_left_eq : splitChild? row27654Orientation.signs box27654_4_gram13_run0 0 0 1 7 (-111392238559118) false = box27654_4_gram13_left := by decide +kernel

private def box27654_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram13_run0 0 0 1 7 (-111392238559118) true).map Grid.toRows)
private def box27654_4_gram13_right : Option (Grid 12) := box27654_4_gram13_rightRows.map Grid.ofRows
private theorem box27654_4_gram13_right_eq : splitChild? row27654Orientation.signs box27654_4_gram13_run0 0 0 1 7 (-111392238559118) true = box27654_4_gram13_right := by decide +kernel

private def box27654_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram13_left.bind (run row27654Orientation.signs 26 0x87508730853050a973b885b780b7b0a5a095b375a0b4b08487938493b53284324371b0715071734142318721b321327021707310))).map Grid.toRows)
private def box27654_4_gram14_run0 : Option (Grid 12) := box27654_4_gram14_run0Rows.map Grid.ofRows
private theorem box27654_4_gram14_run0_eq : (box27654_4_gram13_left.bind (run row27654Orientation.signs 26 0x87508730853050a973b885b780b7b0a5a095b375a0b4b08487938493b53284324371b0715071734142318721b321327021707310)) = box27654_4_gram14_run0 := by decide +kernel

private theorem box27654_4_gram14_run : box27654_4_gram13_left.bind (run row27654Orientation.signs 26 0x87508730853050a973b885b780b7b0a5a095b375a0b4b08487938493b53284324371b0715071734142318721b321327021707310) = box27654_4_gram14_run0 :=
  box27654_4_gram14_run0_eq

def box27654_4_gram14 : Tree 12 := .close 26 0x87508730853050a973b885b780b7b0a5a095b375a0b4b08487938493b53284324371b0715071734142318721b321327021707310
private theorem box27654_4_gram14_checked : box27654_4_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram14_run (by decide +kernel)

private def box27654_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram13_right.bind (run row27654Orientation.signs 24 0xa95095ba50a9a095a0b4b094b98390539852b352b532b281a4515341504132704350b9409540b1755471b07150717341))).map Grid.toRows)
private def box27654_4_gram15_run0 : Option (Grid 12) := box27654_4_gram15_run0Rows.map Grid.ofRows
private theorem box27654_4_gram15_run0_eq : (box27654_4_gram13_right.bind (run row27654Orientation.signs 24 0xa95095ba50a9a095a0b4b094b98390539852b352b532b281a4515341504132704350b9409540b1755471b07150717341)) = box27654_4_gram15_run0 := by decide +kernel

private theorem box27654_4_gram15_run : box27654_4_gram13_right.bind (run row27654Orientation.signs 24 0xa95095ba50a9a095a0b4b094b98390539852b352b532b281a4515341504132704350b9409540b1755471b07150717341) = box27654_4_gram15_run0 :=
  box27654_4_gram15_run0_eq

def box27654_4_gram15 : Tree 12 := .close 24 0xa95095ba50a9a095a0b4b094b98390539852b352b532b281a4515341504132704350b9409540b1755471b07150717341
private theorem box27654_4_gram15_checked : box27654_4_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram15_run (by decide +kernel)

def box27654_4_gram13 : Tree 12 := .split 22 0x85bab175a8b2b532b2819870b170a097b287b175b9749253b0728072b352b532872192703270217097407310 1 7 (-111392238559118) box27654_4_gram14 box27654_4_gram15
private theorem box27654_4_gram13_checked : box27654_4_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram13_run box27654_4_gram13_left_eq box27654_4_gram13_right_eq box27654_4_gram14_checked box27654_4_gram15_checked

private def box27654_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram12_right.bind (run row27654Orientation.signs 32 0x82b7b2818741845085ba80b78475b17587938493a8b2b0729852b5328032b2818541327085bab375b17584939253a8b2b5328432b281734153414231b32198709540b287b175b5324371507187213270b170217097407310))).map Grid.toRows)
private def box27654_4_gram16_run0 : Option (Grid 12) := box27654_4_gram16_run0Rows.map Grid.ofRows
private theorem box27654_4_gram16_run0_eq : (box27654_4_gram12_right.bind (run row27654Orientation.signs 32 0x82b7b2818741845085ba80b78475b17587938493a8b2b0729852b5328032b2818541327085bab375b17584939253a8b2b5328432b281734153414231b32198709540b287b175b5324371507187213270b170217097407310)) = box27654_4_gram16_run0 := by decide +kernel

private def box27654_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram16_run0.bind (run row27654Orientation.signs 12 0x82b7b2818741845085ba80b78475b17587938493a8b2b072))).map Grid.toRows)
private def box27654_4_gram16_run32 : Option (Grid 12) := box27654_4_gram16_run32Rows.map Grid.ofRows
private theorem box27654_4_gram16_run32_eq : (box27654_4_gram16_run0.bind (run row27654Orientation.signs 12 0x82b7b2818741845085ba80b78475b17587938493a8b2b072)) = box27654_4_gram16_run32 := by decide +kernel

private theorem box27654_4_gram16_run : box27654_4_gram12_right.bind (run row27654Orientation.signs 44 0x82b7b2818741845085ba80b78475b17587938493a8b2b0729852b5328032b2818541327085bab375b17584939253a8b2b5328432b281734153414231b32198709540b287b175b5324371507187213270b170217097407310) = box27654_4_gram16_run32 :=
  run_from_eq row27654Orientation.signs 32 12 0x82b7b2818741845085ba80b78475b17587938493a8b2b0729852b5328032b2818541327085bab375b17584939253a8b2b5328432b281734153414231b32198709540b287b175b5324371507187213270b170217097407310 box27654_4_gram16_run0_eq (box27654_4_gram16_run32_eq)

def box27654_4_gram16 : Tree 12 := .close 44 0x82b7b2818741845085ba80b78475b17587938493a8b2b0729852b5328032b2818541327085bab375b17584939253a8b2b5328432b281734153414231b32198709540b287b175b5324371507187213270b170217097407310
private theorem box27654_4_gram16_checked : box27654_4_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram16_run (by decide +kernel)

def box27654_4_gram12 : Tree 12 := .split 10 0xb28797537341534143509540a451504154715071 0 7 (100751033207110) box27654_4_gram13 box27654_4_gram16
private theorem box27654_4_gram12_checked : box27654_4_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram12_run box27654_4_gram12_left_eq box27654_4_gram12_right_eq box27654_4_gram13_checked box27654_4_gram16_checked

def box27654_4_gram10 : Tree 12 := .split 0 0x0 1 7 (-121779716184808) box27654_4_gram11 box27654_4_gram12
private theorem box27654_4_gram10_checked : box27654_4_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram10_run box27654_4_gram10_left_eq box27654_4_gram10_right_eq box27654_4_gram11_checked box27654_4_gram12_checked

def box27654_4_gram6 : Tree 12 := .split 2 0x95415471 0 7 (89097252155325) box27654_4_gram7 box27654_4_gram10
private theorem box27654_4_gram6_checked : box27654_4_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram6_run box27654_4_gram6_left_eq box27654_4_gram6_right_eq box27654_4_gram7_checked box27654_4_gram10_checked

def box27654_4_gram4 : Tree 12 := .split 0 0x0 1 7 (-142554671436187) box27654_4_gram5 box27654_4_gram6
private theorem box27654_4_gram4_checked : box27654_4_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram4_run box27654_4_gram4_left_eq box27654_4_gram4_right_eq box27654_4_gram5_checked box27654_4_gram6_checked

def box27654_4_gram2 : Tree 12 := .split 0 0x0 0 7 (65789690051755) box27654_4_gram3 box27654_4_gram4
private theorem box27654_4_gram2_checked : box27654_4_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram2_run box27654_4_gram2_left_eq box27654_4_gram2_right_eq box27654_4_gram3_checked box27654_4_gram4_checked

private theorem box27654_4_gram17_run : box27654_4_gram1_right.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram1_right :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram1_right

private def box27654_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram1_right 0 0 0 7 (65789690051755) false).map Grid.toRows)
private def box27654_4_gram17_left : Option (Grid 12) := box27654_4_gram17_leftRows.map Grid.ofRows
private theorem box27654_4_gram17_left_eq : splitChild? row27654Orientation.signs box27654_4_gram1_right 0 0 0 7 (65789690051755) false = box27654_4_gram17_left := by decide +kernel

private def box27654_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram1_right 0 0 0 7 (65789690051755) true).map Grid.toRows)
private def box27654_4_gram17_right : Option (Grid 12) := box27654_4_gram17_rightRows.map Grid.ofRows
private theorem box27654_4_gram17_right_eq : splitChild? row27654Orientation.signs box27654_4_gram1_right 0 0 0 7 (65789690051755) true = box27654_4_gram17_right := by decide +kernel

private def box27654_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram17_left.bind (run row27654Orientation.signs 16 0xb084b082b072408180718490847087208710b287849380728790987097408720))).map Grid.toRows)
private def box27654_4_gram18_run0 : Option (Grid 12) := box27654_4_gram18_run0Rows.map Grid.ofRows
private theorem box27654_4_gram18_run0_eq : (box27654_4_gram17_left.bind (run row27654Orientation.signs 16 0xb084b082b072408180718490847087208710b287849380728790987097408720)) = box27654_4_gram18_run0 := by decide +kernel

private theorem box27654_4_gram18_run : box27654_4_gram17_left.bind (run row27654Orientation.signs 16 0xb084b082b072408180718490847087208710b287849380728790987097408720) = box27654_4_gram18_run0 :=
  box27654_4_gram18_run0_eq

def box27654_4_gram18 : Tree 12 := .close 16 0xb084b082b072408180718490847087208710b287849380728790987097408720
private theorem box27654_4_gram18_checked : box27654_4_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram18_run (by decide +kernel)

private theorem box27654_4_gram19_run : box27654_4_gram17_right.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram17_right :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram17_right

private def box27654_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram17_right 0 0 1 7 (-59454850430669) false).map Grid.toRows)
private def box27654_4_gram19_left : Option (Grid 12) := box27654_4_gram19_leftRows.map Grid.ofRows
private theorem box27654_4_gram19_left_eq : splitChild? row27654Orientation.signs box27654_4_gram17_right 0 0 1 7 (-59454850430669) false = box27654_4_gram19_left := by decide +kernel

private def box27654_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram17_right 0 0 1 7 (-59454850430669) true).map Grid.toRows)
private def box27654_4_gram19_right : Option (Grid 12) := box27654_4_gram19_rightRows.map Grid.ofRows
private theorem box27654_4_gram19_right_eq : splitChild? row27654Orientation.signs box27654_4_gram17_right 0 0 1 7 (-59454850430669) true = box27654_4_gram19_right := by decide +kernel

private theorem box27654_4_gram20_run : box27654_4_gram19_left.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram19_left :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram19_left

private def box27654_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram19_left 0 0 0 7 (89097252155325) false).map Grid.toRows)
private def box27654_4_gram20_left : Option (Grid 12) := box27654_4_gram20_leftRows.map Grid.ofRows
private theorem box27654_4_gram20_left_eq : splitChild? row27654Orientation.signs box27654_4_gram19_left 0 0 0 7 (89097252155325) false = box27654_4_gram20_left := by decide +kernel

private def box27654_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram19_left 0 0 0 7 (89097252155325) true).map Grid.toRows)
private def box27654_4_gram20_right : Option (Grid 12) := box27654_4_gram20_rightRows.map Grid.ofRows
private theorem box27654_4_gram20_right_eq : splitChild? row27654Orientation.signs box27654_4_gram19_left 0 0 0 7 (89097252155325) true = box27654_4_gram20_right := by decide +kernel

private def box27654_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram20_left.bind (run row27654Orientation.signs 3 0x328080728720))).map Grid.toRows)
private def box27654_4_gram21_run0 : Option (Grid 12) := box27654_4_gram21_run0Rows.map Grid.ofRows
private theorem box27654_4_gram21_run0_eq : (box27654_4_gram20_left.bind (run row27654Orientation.signs 3 0x328080728720)) = box27654_4_gram21_run0 := by decide +kernel

private theorem box27654_4_gram21_run : box27654_4_gram20_left.bind (run row27654Orientation.signs 3 0x328080728720) = box27654_4_gram21_run0 :=
  box27654_4_gram21_run0_eq

private def box27654_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram21_run0 0 0 1 7 (-80229805682049) false).map Grid.toRows)
private def box27654_4_gram21_left : Option (Grid 12) := box27654_4_gram21_leftRows.map Grid.ofRows
private theorem box27654_4_gram21_left_eq : splitChild? row27654Orientation.signs box27654_4_gram21_run0 0 0 1 7 (-80229805682049) false = box27654_4_gram21_left := by decide +kernel

private def box27654_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram21_run0 0 0 1 7 (-80229805682049) true).map Grid.toRows)
private def box27654_4_gram21_right : Option (Grid 12) := box27654_4_gram21_rightRows.map Grid.ofRows
private theorem box27654_4_gram21_right_eq : splitChild? row27654Orientation.signs box27654_4_gram21_run0 0 0 1 7 (-80229805682049) true = box27654_4_gram21_right := by decide +kernel

private def box27654_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram21_left.bind (run row27654Orientation.signs 25 0x82b7b2818790b17021702130b175b572b07280728790328032707310b2877382807287909870872080728790987097404071))).map Grid.toRows)
private def box27654_4_gram22_run0 : Option (Grid 12) := box27654_4_gram22_run0Rows.map Grid.ofRows
private theorem box27654_4_gram22_run0_eq : (box27654_4_gram21_left.bind (run row27654Orientation.signs 25 0x82b7b2818790b17021702130b175b572b07280728790328032707310b2877382807287909870872080728790987097404071)) = box27654_4_gram22_run0 := by decide +kernel

private theorem box27654_4_gram22_run : box27654_4_gram21_left.bind (run row27654Orientation.signs 25 0x82b7b2818790b17021702130b175b572b07280728790328032707310b2877382807287909870872080728790987097404071) = box27654_4_gram22_run0 :=
  box27654_4_gram22_run0_eq

def box27654_4_gram22 : Tree 12 := .close 25 0x82b7b2818790b17021702130b175b572b07280728790328032707310b2877382807287909870872080728790987097404071
private theorem box27654_4_gram22_checked : box27654_4_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram22_run (by decide +kernel)

private def box27654_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram21_right.bind (run row27654Orientation.signs 23 0xb094b983b073b372b072b281405150219870b1702130b974b07380735071327097407310b1745074547140717351))).map Grid.toRows)
private def box27654_4_gram23_run0 : Option (Grid 12) := box27654_4_gram23_run0Rows.map Grid.ofRows
private theorem box27654_4_gram23_run0_eq : (box27654_4_gram21_right.bind (run row27654Orientation.signs 23 0xb094b983b073b372b072b281405150219870b1702130b974b07380735071327097407310b1745074547140717351)) = box27654_4_gram23_run0 := by decide +kernel

private theorem box27654_4_gram23_run : box27654_4_gram21_right.bind (run row27654Orientation.signs 23 0xb094b983b073b372b072b281405150219870b1702130b974b07380735071327097407310b1745074547140717351) = box27654_4_gram23_run0 :=
  box27654_4_gram23_run0_eq

def box27654_4_gram23 : Tree 12 := .close 23 0xb094b983b073b372b072b281405150219870b1702130b974b07380735071327097407310b1745074547140717351
private theorem box27654_4_gram23_checked : box27654_4_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram23_run (by decide +kernel)

def box27654_4_gram21 : Tree 12 := .split 3 0x328080728720 1 7 (-80229805682049) box27654_4_gram22 box27654_4_gram23
private theorem box27654_4_gram21_checked : box27654_4_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram21_run box27654_4_gram21_left_eq box27654_4_gram21_right_eq box27654_4_gram22_checked box27654_4_gram23_checked

private theorem box27654_4_gram24_run : box27654_4_gram20_right.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram20_right :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram20_right

private def box27654_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram20_right 0 0 1 7 (-80229805682049) false).map Grid.toRows)
private def box27654_4_gram24_left : Option (Grid 12) := box27654_4_gram24_leftRows.map Grid.ofRows
private theorem box27654_4_gram24_left_eq : splitChild? row27654Orientation.signs box27654_4_gram20_right 0 0 1 7 (-80229805682049) false = box27654_4_gram24_left := by decide +kernel

private def box27654_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram20_right 0 0 1 7 (-80229805682049) true).map Grid.toRows)
private def box27654_4_gram24_right : Option (Grid 12) := box27654_4_gram24_rightRows.map Grid.ofRows
private theorem box27654_4_gram24_right_eq : splitChild? row27654Orientation.signs box27654_4_gram20_right 0 0 1 7 (-80229805682049) true = box27654_4_gram24_right := by decide +kernel

private theorem box27654_4_gram25_run : box27654_4_gram24_left.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram24_left :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram24_left

private def box27654_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram24_left 0 0 0 7 (100751033207110) false).map Grid.toRows)
private def box27654_4_gram25_left : Option (Grid 12) := box27654_4_gram25_leftRows.map Grid.ofRows
private theorem box27654_4_gram25_left_eq : splitChild? row27654Orientation.signs box27654_4_gram24_left 0 0 0 7 (100751033207110) false = box27654_4_gram25_left := by decide +kernel

private def box27654_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram24_left 0 0 0 7 (100751033207110) true).map Grid.toRows)
private def box27654_4_gram25_right : Option (Grid 12) := box27654_4_gram25_rightRows.map Grid.ofRows
private theorem box27654_4_gram25_right_eq : splitChild? row27654Orientation.signs box27654_4_gram24_left 0 0 0 7 (100751033207110) true = box27654_4_gram25_right := by decide +kernel

private def box27654_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram25_left.bind (run row27654Orientation.signs 4 0xb072b28780727310))).map Grid.toRows)
private def box27654_4_gram26_run0 : Option (Grid 12) := box27654_4_gram26_run0Rows.map Grid.ofRows
private theorem box27654_4_gram26_run0_eq : (box27654_4_gram25_left.bind (run row27654Orientation.signs 4 0xb072b28780727310)) = box27654_4_gram26_run0 := by decide +kernel

private theorem box27654_4_gram26_run : box27654_4_gram25_left.bind (run row27654Orientation.signs 4 0xb072b28780727310) = box27654_4_gram26_run0 :=
  box27654_4_gram26_run0_eq

private def box27654_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram26_run0 0 0 1 7 (-90617283307739) false).map Grid.toRows)
private def box27654_4_gram26_left : Option (Grid 12) := box27654_4_gram26_leftRows.map Grid.ofRows
private theorem box27654_4_gram26_left_eq : splitChild? row27654Orientation.signs box27654_4_gram26_run0 0 0 1 7 (-90617283307739) false = box27654_4_gram26_left := by decide +kernel

private def box27654_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram26_run0 0 0 1 7 (-90617283307739) true).map Grid.toRows)
private def box27654_4_gram26_right : Option (Grid 12) := box27654_4_gram26_rightRows.map Grid.ofRows
private theorem box27654_4_gram26_right_eq : splitChild? row27654Orientation.signs box27654_4_gram26_run0 0 0 1 7 (-90617283307739) true = box27654_4_gram26_right := by decide +kernel

private def box27654_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram26_left.bind (run row27654Orientation.signs 32 0x823080b7b0a5a095b0948793b9839852b352b532b281b0713270b170731085b7a097b287b175b9747341534187909870927043509740b54095404310b074507454715071407187212170))).map Grid.toRows)
private def box27654_4_gram27_run0 : Option (Grid 12) := box27654_4_gram27_run0Rows.map Grid.ofRows
private theorem box27654_4_gram27_run0_eq : (box27654_4_gram26_left.bind (run row27654Orientation.signs 32 0x823080b7b0a5a095b0948793b9839852b352b532b281b0713270b170731085b7a097b287b175b9747341534187909870927043509740b54095404310b074507454715071407187212170)) = box27654_4_gram27_run0 := by decide +kernel

private def box27654_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram27_run0.bind (run row27654Orientation.signs 5 0x823080b7b0a5a095b094))).map Grid.toRows)
private def box27654_4_gram27_run32 : Option (Grid 12) := box27654_4_gram27_run32Rows.map Grid.ofRows
private theorem box27654_4_gram27_run32_eq : (box27654_4_gram27_run0.bind (run row27654Orientation.signs 5 0x823080b7b0a5a095b094)) = box27654_4_gram27_run32 := by decide +kernel

private theorem box27654_4_gram27_run : box27654_4_gram26_left.bind (run row27654Orientation.signs 37 0x823080b7b0a5a095b0948793b9839852b352b532b281b0713270b170731085b7a097b287b175b9747341534187909870927043509740b54095404310b074507454715071407187212170) = box27654_4_gram27_run32 :=
  run_from_eq row27654Orientation.signs 32 5 0x823080b7b0a5a095b0948793b9839852b352b532b281b0713270b170731085b7a097b287b175b9747341534187909870927043509740b54095404310b074507454715071407187212170 box27654_4_gram27_run0_eq (box27654_4_gram27_run32_eq)

def box27654_4_gram27 : Tree 12 := .close 37 0x823080b7b0a5a095b0948793b9839852b352b532b281b0713270b170731085b7a097b287b175b9747341534187909870927043509740b54095404310b074507454715071407187212170
private theorem box27654_4_gram27_checked : box27654_4_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram27_run (by decide +kernel)

private def box27654_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram26_right.bind (run row27654Orientation.signs 32 0xb983b372b2813270b17021702150b9407310b0a9a095b175b974b983b352a052987150717341872132709170435021509740b5409540b07450745471507140717341))).map Grid.toRows)
private def box27654_4_gram28_run0 : Option (Grid 12) := box27654_4_gram28_run0Rows.map Grid.ofRows
private theorem box27654_4_gram28_run0_eq : (box27654_4_gram26_right.bind (run row27654Orientation.signs 32 0xb983b372b2813270b17021702150b9407310b0a9a095b175b974b983b352a052987150717341872132709170435021509740b5409540b07450745471507140717341)) = box27654_4_gram28_run0 := by decide +kernel

private def box27654_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram28_run0.bind (run row27654Orientation.signs 1 0xb983))).map Grid.toRows)
private def box27654_4_gram28_run32 : Option (Grid 12) := box27654_4_gram28_run32Rows.map Grid.ofRows
private theorem box27654_4_gram28_run32_eq : (box27654_4_gram28_run0.bind (run row27654Orientation.signs 1 0xb983)) = box27654_4_gram28_run32 := by decide +kernel

private theorem box27654_4_gram28_run : box27654_4_gram26_right.bind (run row27654Orientation.signs 33 0xb983b372b2813270b17021702150b9407310b0a9a095b175b974b983b352a052987150717341872132709170435021509740b5409540b07450745471507140717341) = box27654_4_gram28_run32 :=
  run_from_eq row27654Orientation.signs 32 1 0xb983b372b2813270b17021702150b9407310b0a9a095b175b974b983b352a052987150717341872132709170435021509740b5409540b07450745471507140717341 box27654_4_gram28_run0_eq (box27654_4_gram28_run32_eq)

def box27654_4_gram28 : Tree 12 := .close 33 0xb983b372b2813270b17021702150b9407310b0a9a095b175b974b983b352a052987150717341872132709170435021509740b5409540b07450745471507140717341
private theorem box27654_4_gram28_checked : box27654_4_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram28_run (by decide +kernel)

def box27654_4_gram26 : Tree 12 := .split 4 0xb072b28780727310 1 7 (-90617283307739) box27654_4_gram27 box27654_4_gram28
private theorem box27654_4_gram26_checked : box27654_4_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram26_run box27654_4_gram26_left_eq box27654_4_gram26_right_eq box27654_4_gram27_checked box27654_4_gram28_checked

private theorem box27654_4_gram29_run : box27654_4_gram25_right.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram25_right :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram25_right

private def box27654_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram25_right 0 0 1 7 (-90617283307739) false).map Grid.toRows)
private def box27654_4_gram29_left : Option (Grid 12) := box27654_4_gram29_leftRows.map Grid.ofRows
private theorem box27654_4_gram29_left_eq : splitChild? row27654Orientation.signs box27654_4_gram25_right 0 0 1 7 (-90617283307739) false = box27654_4_gram29_left := by decide +kernel

private def box27654_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram25_right 0 0 1 7 (-90617283307739) true).map Grid.toRows)
private def box27654_4_gram29_right : Option (Grid 12) := box27654_4_gram29_rightRows.map Grid.ofRows
private theorem box27654_4_gram29_right_eq : splitChild? row27654Orientation.signs box27654_4_gram25_right 0 0 1 7 (-90617283307739) true = box27654_4_gram29_right := by decide +kernel

private def box27654_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram29_left.bind (run row27654Orientation.signs 24 0xb175b352a052b5329540a295925390533270954097539053b072a4517341534143509540b28754715071872121707310))).map Grid.toRows)
private def box27654_4_gram30_run0 : Option (Grid 12) := box27654_4_gram30_run0Rows.map Grid.ofRows
private theorem box27654_4_gram30_run0_eq : (box27654_4_gram29_left.bind (run row27654Orientation.signs 24 0xb175b352a052b5329540a295925390533270954097539053b072a4517341534143509540b28754715071872121707310)) = box27654_4_gram30_run0 := by decide +kernel

private theorem box27654_4_gram30_run : box27654_4_gram29_left.bind (run row27654Orientation.signs 24 0xb175b352a052b5329540a295925390533270954097539053b072a4517341534143509540b28754715071872121707310) = box27654_4_gram30_run0 :=
  box27654_4_gram30_run0_eq

private def box27654_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram30_run0 0 0 0 7 (106577923733003) false).map Grid.toRows)
private def box27654_4_gram30_left : Option (Grid 12) := box27654_4_gram30_leftRows.map Grid.ofRows
private theorem box27654_4_gram30_left_eq : splitChild? row27654Orientation.signs box27654_4_gram30_run0 0 0 0 7 (106577923733003) false = box27654_4_gram30_left := by decide +kernel

private def box27654_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram30_run0 0 0 0 7 (106577923733003) true).map Grid.toRows)
private def box27654_4_gram30_right : Option (Grid 12) := box27654_4_gram30_rightRows.map Grid.ofRows
private theorem box27654_4_gram30_right_eq : splitChild? row27654Orientation.signs box27654_4_gram30_run0 0 0 0 7 (106577923733003) true = box27654_4_gram30_right := by decide +kernel

private def box27654_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram30_left.bind (run row27654Orientation.signs 32 0xb950b540954095bab0a950a9b9a5a095a0b4b983b0729852b352b532b281b970b17085baa097b287b175b974a8b2b072b352b532b28187213270b170217097407310))).map Grid.toRows)
private def box27654_4_gram31_run0 : Option (Grid 12) := box27654_4_gram31_run0Rows.map Grid.ofRows
private theorem box27654_4_gram31_run0_eq : (box27654_4_gram30_left.bind (run row27654Orientation.signs 32 0xb950b540954095bab0a950a9b9a5a095a0b4b983b0729852b352b532b281b970b17085baa097b287b175b974a8b2b072b352b532b28187213270b170217097407310)) = box27654_4_gram31_run0 := by decide +kernel

private def box27654_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram31_run0.bind (run row27654Orientation.signs 1 0xb950))).map Grid.toRows)
private def box27654_4_gram31_run32 : Option (Grid 12) := box27654_4_gram31_run32Rows.map Grid.ofRows
private theorem box27654_4_gram31_run32_eq : (box27654_4_gram31_run0.bind (run row27654Orientation.signs 1 0xb950)) = box27654_4_gram31_run32 := by decide +kernel

private theorem box27654_4_gram31_run : box27654_4_gram30_left.bind (run row27654Orientation.signs 33 0xb950b540954095bab0a950a9b9a5a095a0b4b983b0729852b352b532b281b970b17085baa097b287b175b974a8b2b072b352b532b28187213270b170217097407310) = box27654_4_gram31_run32 :=
  run_from_eq row27654Orientation.signs 32 1 0xb950b540954095bab0a950a9b9a5a095a0b4b983b0729852b352b532b281b970b17085baa097b287b175b974a8b2b072b352b532b28187213270b170217097407310 box27654_4_gram31_run0_eq (box27654_4_gram31_run32_eq)

def box27654_4_gram31 : Tree 12 := .close 33 0xb950b540954095bab0a950a9b9a5a095a0b4b983b0729852b352b532b281b970b17085baa097b287b175b974a8b2b072b352b532b28187213270b170217097407310
private theorem box27654_4_gram31_checked : box27654_4_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram31_run (by decide +kernel)

private def box27654_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram30_right.bind (run row27654Orientation.signs 18 0x50a9a0b750b7b0a5a095b072b2819540a097b1759053b53250713270b170217097407310))).map Grid.toRows)
private def box27654_4_gram32_run0 : Option (Grid 12) := box27654_4_gram32_run0Rows.map Grid.ofRows
private theorem box27654_4_gram32_run0_eq : (box27654_4_gram30_right.bind (run row27654Orientation.signs 18 0x50a9a0b750b7b0a5a095b072b2819540a097b1759053b53250713270b170217097407310)) = box27654_4_gram32_run0 := by decide +kernel

private theorem box27654_4_gram32_run : box27654_4_gram30_right.bind (run row27654Orientation.signs 18 0x50a9a0b750b7b0a5a095b072b2819540a097b1759053b53250713270b170217097407310) = box27654_4_gram32_run0 :=
  box27654_4_gram32_run0_eq

def box27654_4_gram32 : Tree 12 := .close 18 0x50a9a0b750b7b0a5a095b072b2819540a097b1759053b53250713270b170217097407310
private theorem box27654_4_gram32_checked : box27654_4_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram32_run (by decide +kernel)

def box27654_4_gram30 : Tree 12 := .split 24 0xb175b352a052b5329540a295925390533270954097539053b072a4517341534143509540b28754715071872121707310 0 7 (106577923733003) box27654_4_gram31 box27654_4_gram32
private theorem box27654_4_gram30_checked : box27654_4_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram30_run box27654_4_gram30_left_eq box27654_4_gram30_right_eq box27654_4_gram31_checked box27654_4_gram32_checked

private def box27654_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram29_right.bind (run row27654Orientation.signs 5 0x73414350954054715071))).map Grid.toRows)
private def box27654_4_gram33_run0 : Option (Grid 12) := box27654_4_gram33_run0Rows.map Grid.ofRows
private theorem box27654_4_gram33_run0_eq : (box27654_4_gram29_right.bind (run row27654Orientation.signs 5 0x73414350954054715071)) = box27654_4_gram33_run0 := by decide +kernel

private theorem box27654_4_gram33_run : box27654_4_gram29_right.bind (run row27654Orientation.signs 5 0x73414350954054715071) = box27654_4_gram33_run0 :=
  box27654_4_gram33_run0_eq

private def box27654_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram33_run0 0 0 0 7 (106577923733003) false).map Grid.toRows)
private def box27654_4_gram33_left : Option (Grid 12) := box27654_4_gram33_leftRows.map Grid.ofRows
private theorem box27654_4_gram33_left_eq : splitChild? row27654Orientation.signs box27654_4_gram33_run0 0 0 0 7 (106577923733003) false = box27654_4_gram33_left := by decide +kernel

private def box27654_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram33_run0 0 0 0 7 (106577923733003) true).map Grid.toRows)
private def box27654_4_gram33_right : Option (Grid 12) := box27654_4_gram33_rightRows.map Grid.ofRows
private theorem box27654_4_gram33_right_eq : splitChild? row27654Orientation.signs box27654_4_gram33_run0 0 0 0 7 (106577923733003) true = box27654_4_gram33_right := by decide +kernel

private def box27654_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram33_left.bind (run row27654Orientation.signs 18 0x80b780b4b084b0748493b073985298328732853284328032437140719270327097307310))).map Grid.toRows)
private def box27654_4_gram34_run0 : Option (Grid 12) := box27654_4_gram34_run0Rows.map Grid.ofRows
private theorem box27654_4_gram34_run0_eq : (box27654_4_gram33_left.bind (run row27654Orientation.signs 18 0x80b780b4b084b0748493b073985298328732853284328032437140719270327097307310)) = box27654_4_gram34_run0 := by decide +kernel

private theorem box27654_4_gram34_run : box27654_4_gram33_left.bind (run row27654Orientation.signs 18 0x80b780b4b084b0748493b073985298328732853284328032437140719270327097307310) = box27654_4_gram34_run0 :=
  box27654_4_gram34_run0_eq

def box27654_4_gram34 : Tree 12 := .close 18 0x80b780b4b084b0748493b073985298328732853284328032437140719270327097307310
private theorem box27654_4_gram34_checked : box27654_4_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram34_run (by decide +kernel)

private def box27654_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram33_right.bind (run row27654Orientation.signs 7 0xb0717341534143509540b1755071))).map Grid.toRows)
private def box27654_4_gram35_run0 : Option (Grid 12) := box27654_4_gram35_run0Rows.map Grid.ofRows
private theorem box27654_4_gram35_run0_eq : (box27654_4_gram33_right.bind (run row27654Orientation.signs 7 0xb0717341534143509540b1755071)) = box27654_4_gram35_run0 := by decide +kernel

private theorem box27654_4_gram35_run : box27654_4_gram33_right.bind (run row27654Orientation.signs 7 0xb0717341534143509540b1755071) = box27654_4_gram35_run0 :=
  box27654_4_gram35_run0_eq

private def box27654_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram35_run0 0 0 1 7 (-85423544494894) false).map Grid.toRows)
private def box27654_4_gram35_left : Option (Grid 12) := box27654_4_gram35_leftRows.map Grid.ofRows
private theorem box27654_4_gram35_left_eq : splitChild? row27654Orientation.signs box27654_4_gram35_run0 0 0 1 7 (-85423544494894) false = box27654_4_gram35_left := by decide +kernel

private def box27654_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram35_run0 0 0 1 7 (-85423544494894) true).map Grid.toRows)
private def box27654_4_gram35_right : Option (Grid 12) := box27654_4_gram35_rightRows.map Grid.ofRows
private theorem box27654_4_gram35_right_eq : splitChild? row27654Orientation.signs box27654_4_gram35_run0 0 0 1 7 (-85423544494894) true = box27654_4_gram35_right := by decide +kernel

private def box27654_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram35_left.bind (run row27654Orientation.signs 32 0xa451a490a15050a9a095a175a7b4a0b49053b072a052b281a451a490b1709540a495a295b17592539053b072a152a052b532534132709540b287a295925354714371507173418721327021707310))).map Grid.toRows)
private def box27654_4_gram36_run0 : Option (Grid 12) := box27654_4_gram36_run0Rows.map Grid.ofRows
private theorem box27654_4_gram36_run0_eq : (box27654_4_gram35_left.bind (run row27654Orientation.signs 32 0xa451a490a15050a9a095a175a7b4a0b49053b072a052b281a451a490b1709540a495a295b17592539053b072a152a052b532534132709540b287a295925354714371507173418721327021707310)) = box27654_4_gram36_run0 := by decide +kernel

private def box27654_4_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram36_run0.bind (run row27654Orientation.signs 7 0xa451a490a15050a9a095a175a7b4))).map Grid.toRows)
private def box27654_4_gram36_run32 : Option (Grid 12) := box27654_4_gram36_run32Rows.map Grid.ofRows
private theorem box27654_4_gram36_run32_eq : (box27654_4_gram36_run0.bind (run row27654Orientation.signs 7 0xa451a490a15050a9a095a175a7b4)) = box27654_4_gram36_run32 := by decide +kernel

private theorem box27654_4_gram36_run : box27654_4_gram35_left.bind (run row27654Orientation.signs 39 0xa451a490a15050a9a095a175a7b4a0b49053b072a052b281a451a490b1709540a495a295b17592539053b072a152a052b532534132709540b287a295925354714371507173418721327021707310) = box27654_4_gram36_run32 :=
  run_from_eq row27654Orientation.signs 32 7 0xa451a490a15050a9a095a175a7b4a0b49053b072a052b281a451a490b1709540a495a295b17592539053b072a152a052b532534132709540b287a295925354714371507173418721327021707310 box27654_4_gram36_run0_eq (box27654_4_gram36_run32_eq)

def box27654_4_gram36 : Tree 12 := .close 39 0xa451a490a15050a9a095a175a7b4a0b49053b072a052b281a451a490b1709540a495a295b17592539053b072a152a052b532534132709540b287a295925354714371507173418721327021707310
private theorem box27654_4_gram36_checked : box27654_4_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram36_run (by decide +kernel)

private def box27654_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram35_right.bind (run row27654Orientation.signs 16 0x80b4b0848493b073985285328432803243714071b37092703270974097307310))).map Grid.toRows)
private def box27654_4_gram37_run0 : Option (Grid 12) := box27654_4_gram37_run0Rows.map Grid.ofRows
private theorem box27654_4_gram37_run0_eq : (box27654_4_gram35_right.bind (run row27654Orientation.signs 16 0x80b4b0848493b073985285328432803243714071b37092703270974097307310)) = box27654_4_gram37_run0 := by decide +kernel

private theorem box27654_4_gram37_run : box27654_4_gram35_right.bind (run row27654Orientation.signs 16 0x80b4b0848493b073985285328432803243714071b37092703270974097307310) = box27654_4_gram37_run0 :=
  box27654_4_gram37_run0_eq

def box27654_4_gram37 : Tree 12 := .close 16 0x80b4b0848493b073985285328432803243714071b37092703270974097307310
private theorem box27654_4_gram37_checked : box27654_4_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram37_run (by decide +kernel)

def box27654_4_gram35 : Tree 12 := .split 7 0xb0717341534143509540b1755071 1 7 (-85423544494894) box27654_4_gram36 box27654_4_gram37
private theorem box27654_4_gram35_checked : box27654_4_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram33_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram35_run box27654_4_gram35_left_eq box27654_4_gram35_right_eq box27654_4_gram36_checked box27654_4_gram37_checked

def box27654_4_gram33 : Tree 12 := .split 5 0x73414350954054715071 0 7 (106577923733003) box27654_4_gram34 box27654_4_gram35
private theorem box27654_4_gram33_checked : box27654_4_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram33_run box27654_4_gram33_left_eq box27654_4_gram33_right_eq box27654_4_gram34_checked box27654_4_gram35_checked

def box27654_4_gram29 : Tree 12 := .split 0 0x0 1 7 (-90617283307739) box27654_4_gram30 box27654_4_gram33
private theorem box27654_4_gram29_checked : box27654_4_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram29_run box27654_4_gram29_left_eq box27654_4_gram29_right_eq box27654_4_gram30_checked box27654_4_gram33_checked

def box27654_4_gram25 : Tree 12 := .split 0 0x0 0 7 (100751033207110) box27654_4_gram26 box27654_4_gram29
private theorem box27654_4_gram25_checked : box27654_4_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram25_run box27654_4_gram25_left_eq box27654_4_gram25_right_eq box27654_4_gram26_checked box27654_4_gram29_checked

private def box27654_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram24_right.bind (run row27654Orientation.signs 2 0xb1747351))).map Grid.toRows)
private def box27654_4_gram38_run0 : Option (Grid 12) := box27654_4_gram38_run0Rows.map Grid.ofRows
private theorem box27654_4_gram38_run0_eq : (box27654_4_gram24_right.bind (run row27654Orientation.signs 2 0xb1747351)) = box27654_4_gram38_run0 := by decide +kernel

private theorem box27654_4_gram38_run : box27654_4_gram24_right.bind (run row27654Orientation.signs 2 0xb1747351) = box27654_4_gram38_run0 :=
  box27654_4_gram38_run0_eq

private def box27654_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram38_run0 0 0 0 7 (100751033207110) false).map Grid.toRows)
private def box27654_4_gram38_left : Option (Grid 12) := box27654_4_gram38_leftRows.map Grid.ofRows
private theorem box27654_4_gram38_left_eq : splitChild? row27654Orientation.signs box27654_4_gram38_run0 0 0 0 7 (100751033207110) false = box27654_4_gram38_left := by decide +kernel

private def box27654_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram38_run0 0 0 0 7 (100751033207110) true).map Grid.toRows)
private def box27654_4_gram38_right : Option (Grid 12) := box27654_4_gram38_rightRows.map Grid.ofRows
private theorem box27654_4_gram38_right_eq : splitChild? row27654Orientation.signs box27654_4_gram38_run0 0 0 0 7 (100751033207110) true = box27654_4_gram38_right := by decide +kernel

private def box27654_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram38_left.bind (run row27654Orientation.signs 17 0xb094b983b372b072b2819870b1702170974021308720b07380734071327087307310))).map Grid.toRows)
private def box27654_4_gram39_run0 : Option (Grid 12) := box27654_4_gram39_run0Rows.map Grid.ofRows
private theorem box27654_4_gram39_run0_eq : (box27654_4_gram38_left.bind (run row27654Orientation.signs 17 0xb094b983b372b072b2819870b1702170974021308720b07380734071327087307310)) = box27654_4_gram39_run0 := by decide +kernel

private theorem box27654_4_gram39_run : box27654_4_gram38_left.bind (run row27654Orientation.signs 17 0xb094b983b372b072b2819870b1702170974021308720b07380734071327087307310) = box27654_4_gram39_run0 :=
  box27654_4_gram39_run0_eq

def box27654_4_gram39 : Tree 12 := .close 17 0xb094b983b372b072b2819870b1702170974021308720b07380734071327087307310
private theorem box27654_4_gram39_checked : box27654_4_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram39_run (by decide +kernel)

private def box27654_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram38_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_4_gram40_run0 : Option (Grid 12) := box27654_4_gram40_run0Rows.map Grid.ofRows
private theorem box27654_4_gram40_run0_eq : (box27654_4_gram38_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_4_gram40_run0 := by decide +kernel

private theorem box27654_4_gram40_run : box27654_4_gram38_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_4_gram40_run0 :=
  box27654_4_gram40_run0_eq

private def box27654_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram40_run0 0 0 1 7 (-69842328056359) false).map Grid.toRows)
private def box27654_4_gram40_left : Option (Grid 12) := box27654_4_gram40_leftRows.map Grid.ofRows
private theorem box27654_4_gram40_left_eq : splitChild? row27654Orientation.signs box27654_4_gram40_run0 0 0 1 7 (-69842328056359) false = box27654_4_gram40_left := by decide +kernel

private def box27654_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram40_run0 0 0 1 7 (-69842328056359) true).map Grid.toRows)
private def box27654_4_gram40_right : Option (Grid 12) := box27654_4_gram40_rightRows.map Grid.ofRows
private theorem box27654_4_gram40_right_eq : splitChild? row27654Orientation.signs box27654_4_gram40_run0 0 0 1 7 (-69842328056359) true = box27654_4_gram40_right := by decide +kernel

private def box27654_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram40_left.bind (run row27654Orientation.signs 29 0xa095a0b490b4b094b983b073b372b281987187213270b17021707310a097b974917421747341427097409540431042b7b2875471507140719741))).map Grid.toRows)
private def box27654_4_gram41_run0 : Option (Grid 12) := box27654_4_gram41_run0Rows.map Grid.ofRows
private theorem box27654_4_gram41_run0_eq : (box27654_4_gram40_left.bind (run row27654Orientation.signs 29 0xa095a0b490b4b094b983b073b372b281987187213270b17021707310a097b974917421747341427097409540431042b7b2875471507140719741)) = box27654_4_gram41_run0 := by decide +kernel

private theorem box27654_4_gram41_run : box27654_4_gram40_left.bind (run row27654Orientation.signs 29 0xa095a0b490b4b094b983b073b372b281987187213270b17021707310a097b974917421747341427097409540431042b7b2875471507140719741) = box27654_4_gram41_run0 :=
  box27654_4_gram41_run0_eq

def box27654_4_gram41 : Tree 12 := .close 29 0xa095a0b490b4b094b983b073b372b281987187213270b17021707310a097b974917421747341427097409540431042b7b2875471507140719741
private theorem box27654_4_gram41_checked : box27654_4_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram41_run (by decide +kernel)

private def box27654_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram40_right.bind (run row27654Orientation.signs 17 0x8720871080b7b094b974b983b073983280324071b370927032709740973087307310))).map Grid.toRows)
private def box27654_4_gram42_run0 : Option (Grid 12) := box27654_4_gram42_run0Rows.map Grid.ofRows
private theorem box27654_4_gram42_run0_eq : (box27654_4_gram40_right.bind (run row27654Orientation.signs 17 0x8720871080b7b094b974b983b073983280324071b370927032709740973087307310)) = box27654_4_gram42_run0 := by decide +kernel

private theorem box27654_4_gram42_run : box27654_4_gram40_right.bind (run row27654Orientation.signs 17 0x8720871080b7b094b974b983b073983280324071b370927032709740973087307310) = box27654_4_gram42_run0 :=
  box27654_4_gram42_run0_eq

def box27654_4_gram42 : Tree 12 := .close 17 0x8720871080b7b094b974b983b073983280324071b370927032709740973087307310
private theorem box27654_4_gram42_checked : box27654_4_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram42_run (by decide +kernel)

def box27654_4_gram40 : Tree 12 := .split 1 0xb074 1 7 (-69842328056359) box27654_4_gram41 box27654_4_gram42
private theorem box27654_4_gram40_checked : box27654_4_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram40_run box27654_4_gram40_left_eq box27654_4_gram40_right_eq box27654_4_gram41_checked box27654_4_gram42_checked

def box27654_4_gram38 : Tree 12 := .split 2 0xb1747351 0 7 (100751033207110) box27654_4_gram39 box27654_4_gram40
private theorem box27654_4_gram38_checked : box27654_4_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram38_run box27654_4_gram38_left_eq box27654_4_gram38_right_eq box27654_4_gram39_checked box27654_4_gram40_checked

def box27654_4_gram24 : Tree 12 := .split 0 0x0 1 7 (-80229805682049) box27654_4_gram25 box27654_4_gram38
private theorem box27654_4_gram24_checked : box27654_4_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram24_run box27654_4_gram24_left_eq box27654_4_gram24_right_eq box27654_4_gram25_checked box27654_4_gram38_checked

def box27654_4_gram20 : Tree 12 := .split 0 0x0 0 7 (89097252155325) box27654_4_gram21 box27654_4_gram24
private theorem box27654_4_gram20_checked : box27654_4_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram20_run box27654_4_gram20_left_eq box27654_4_gram20_right_eq box27654_4_gram21_checked box27654_4_gram24_checked

private def box27654_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram19_right.bind (run row27654Orientation.signs 2 0x71545471))).map Grid.toRows)
private def box27654_4_gram43_run0 : Option (Grid 12) := box27654_4_gram43_run0Rows.map Grid.ofRows
private theorem box27654_4_gram43_run0_eq : (box27654_4_gram19_right.bind (run row27654Orientation.signs 2 0x71545471)) = box27654_4_gram43_run0 := by decide +kernel

private theorem box27654_4_gram43_run : box27654_4_gram19_right.bind (run row27654Orientation.signs 2 0x71545471) = box27654_4_gram43_run0 :=
  box27654_4_gram43_run0_eq

def box27654_4_gram43 : Tree 12 := .close 2 0x71545471
private theorem box27654_4_gram43_checked : box27654_4_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram43_run (by decide +kernel)

def box27654_4_gram19 : Tree 12 := .split 0 0x0 1 7 (-59454850430669) box27654_4_gram20 box27654_4_gram43
private theorem box27654_4_gram19_checked : box27654_4_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram19_run box27654_4_gram19_left_eq box27654_4_gram19_right_eq box27654_4_gram20_checked box27654_4_gram43_checked

def box27654_4_gram17 : Tree 12 := .split 0 0x0 0 7 (65789690051755) box27654_4_gram18 box27654_4_gram19
private theorem box27654_4_gram17_checked : box27654_4_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram17_run box27654_4_gram17_left_eq box27654_4_gram17_right_eq box27654_4_gram18_checked box27654_4_gram19_checked

def box27654_4_gram1 : Tree 12 := .split 1 0x8072 1 7 (-101004760933428) box27654_4_gram2 box27654_4_gram17
theorem box27654_4_gram1_checked : box27654_4_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram1_run box27654_4_gram1_left_eq box27654_4_gram1_right_eq box27654_4_gram2_checked box27654_4_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

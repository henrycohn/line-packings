module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box05.Bounds

/-! # Gram checks for row 27654 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram0_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_5_gram1_run0 : Option (Grid 12) := box27654_5_gram1_run0Rows.map Grid.ofRows
private theorem box27654_5_gram1_run0_eq : (box27654_5_gram0_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_5_gram1_run0 := by decide +kernel

private theorem box27654_5_gram1_run : box27654_5_gram0_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_5_gram1_run0 :=
  box27654_5_gram1_run0_eq

private def box27654_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram1_run0 0 0 1 7 (-100682575136052) false).map Grid.toRows)
private def box27654_5_gram1_left : Option (Grid 12) := box27654_5_gram1_leftRows.map Grid.ofRows
private theorem box27654_5_gram1_left_eq : splitChild? row27654Orientation.signs box27654_5_gram1_run0 0 0 1 7 (-100682575136052) false = box27654_5_gram1_left := by decide +kernel

private def box27654_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram1_run0 0 0 1 7 (-100682575136052) true).map Grid.toRows)
private def box27654_5_gram1_right : Option (Grid 12) := box27654_5_gram1_rightRows.map Grid.ofRows
private theorem box27654_5_gram1_right_eq : splitChild? row27654Orientation.signs box27654_5_gram1_run0 0 0 1 7 (-100682575136052) true = box27654_5_gram1_right := by decide +kernel

private theorem box27654_5_gram2_run : box27654_5_gram1_left.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram1_left :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram1_left

private def box27654_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram1_left 0 0 0 7 (67311522499290) false).map Grid.toRows)
private def box27654_5_gram2_left : Option (Grid 12) := box27654_5_gram2_leftRows.map Grid.ofRows
private theorem box27654_5_gram2_left_eq : splitChild? row27654Orientation.signs box27654_5_gram1_left 0 0 0 7 (67311522499290) false = box27654_5_gram2_left := by decide +kernel

private def box27654_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram1_left 0 0 0 7 (67311522499290) true).map Grid.toRows)
private def box27654_5_gram2_right : Option (Grid 12) := box27654_5_gram2_rightRows.map Grid.ofRows
private theorem box27654_5_gram2_right_eq : splitChild? row27654Orientation.signs box27654_5_gram1_left 0 0 0 7 (67311522499290) true = box27654_5_gram2_right := by decide +kernel

private def box27654_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram2_left.bind (run row27654Orientation.signs 21 0x8430431040b880b4b0747082b072807287908490987097408720b2878493708280728790987097408720))).map Grid.toRows)
private def box27654_5_gram3_run0 : Option (Grid 12) := box27654_5_gram3_run0Rows.map Grid.ofRows
private theorem box27654_5_gram3_run0_eq : (box27654_5_gram2_left.bind (run row27654Orientation.signs 21 0x8430431040b880b4b0747082b072807287908490987097408720b2878493708280728790987097408720)) = box27654_5_gram3_run0 := by decide +kernel

private theorem box27654_5_gram3_run : box27654_5_gram2_left.bind (run row27654Orientation.signs 21 0x8430431040b880b4b0747082b072807287908490987097408720b2878493708280728790987097408720) = box27654_5_gram3_run0 :=
  box27654_5_gram3_run0_eq

def box27654_5_gram3 : Tree 12 := .close 21 0x8430431040b880b4b0747082b072807287908490987097408720b2878493708280728790987097408720
private theorem box27654_5_gram3_checked : box27654_5_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram3_run (by decide +kernel)

private theorem box27654_5_gram4_run : box27654_5_gram2_right.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram2_right :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram2_right

private def box27654_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram2_right 0 0 1 7 (-141532085585235) false).map Grid.toRows)
private def box27654_5_gram4_left : Option (Grid 12) := box27654_5_gram4_leftRows.map Grid.ofRows
private theorem box27654_5_gram4_left_eq : splitChild? row27654Orientation.signs box27654_5_gram2_right 0 0 1 7 (-141532085585235) false = box27654_5_gram4_left := by decide +kernel

private def box27654_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram2_right 0 0 1 7 (-141532085585235) true).map Grid.toRows)
private def box27654_5_gram4_right : Option (Grid 12) := box27654_5_gram4_rightRows.map Grid.ofRows
private theorem box27654_5_gram4_right_eq : splitChild? row27654Orientation.signs box27654_5_gram2_right 0 0 1 7 (-141532085585235) true = box27654_5_gram4_right := by decide +kernel

private def box27654_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_5_gram5_run0 : Option (Grid 12) := box27654_5_gram5_run0Rows.map Grid.ofRows
private theorem box27654_5_gram5_run0_eq : (box27654_5_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_5_gram5_run0 := by decide +kernel

private theorem box27654_5_gram5_run : box27654_5_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_5_gram5_run0 :=
  box27654_5_gram5_run0_eq

def box27654_5_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_5_gram5_checked : box27654_5_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram5_run (by decide +kernel)

private def box27654_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_5_gram6_run0 : Option (Grid 12) := box27654_5_gram6_run0Rows.map Grid.ofRows
private theorem box27654_5_gram6_run0_eq : (box27654_5_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_5_gram6_run0 := by decide +kernel

private theorem box27654_5_gram6_run : box27654_5_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_5_gram6_run0 :=
  box27654_5_gram6_run0_eq

private def box27654_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram6_run0 0 0 0 7 (90427018512760) false).map Grid.toRows)
private def box27654_5_gram6_left : Option (Grid 12) := box27654_5_gram6_leftRows.map Grid.ofRows
private theorem box27654_5_gram6_left_eq : splitChild? row27654Orientation.signs box27654_5_gram6_run0 0 0 0 7 (90427018512760) false = box27654_5_gram6_left := by decide +kernel

private def box27654_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram6_run0 0 0 0 7 (90427018512760) true).map Grid.toRows)
private def box27654_5_gram6_right : Option (Grid 12) := box27654_5_gram6_rightRows.map Grid.ofRows
private theorem box27654_5_gram6_right_eq : splitChild? row27654Orientation.signs box27654_5_gram6_run0 0 0 0 7 (90427018512760) true = box27654_5_gram6_right := by decide +kernel

private def box27654_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram6_left.bind (run row27654Orientation.signs 6 0xb072b2878072872150212170))).map Grid.toRows)
private def box27654_5_gram7_run0 : Option (Grid 12) := box27654_5_gram7_run0Rows.map Grid.ofRows
private theorem box27654_5_gram7_run0_eq : (box27654_5_gram6_left.bind (run row27654Orientation.signs 6 0xb072b2878072872150212170)) = box27654_5_gram7_run0 := by decide +kernel

private theorem box27654_5_gram7_run : box27654_5_gram6_left.bind (run row27654Orientation.signs 6 0xb072b2878072872150212170) = box27654_5_gram7_run0 :=
  box27654_5_gram7_run0_eq

private def box27654_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram7_run0 0 0 1 7 (-121107330360644) false).map Grid.toRows)
private def box27654_5_gram7_left : Option (Grid 12) := box27654_5_gram7_leftRows.map Grid.ofRows
private theorem box27654_5_gram7_left_eq : splitChild? row27654Orientation.signs box27654_5_gram7_run0 0 0 1 7 (-121107330360644) false = box27654_5_gram7_left := by decide +kernel

private def box27654_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram7_run0 0 0 1 7 (-121107330360644) true).map Grid.toRows)
private def box27654_5_gram7_right : Option (Grid 12) := box27654_5_gram7_rightRows.map Grid.ofRows
private theorem box27654_5_gram7_right_eq : splitChild? row27654Orientation.signs box27654_5_gram7_run0 0 0 1 7 (-121107330360644) true = box27654_5_gram7_right := by decide +kernel

private def box27654_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram7_left.bind (run row27654Orientation.signs 25 0x8254845285714251872187908490987085b742b721b7b175849380728790987043509740b540547150719741872185212170))).map Grid.toRows)
private def box27654_5_gram8_run0 : Option (Grid 12) := box27654_5_gram8_run0Rows.map Grid.ofRows
private theorem box27654_5_gram8_run0_eq : (box27654_5_gram7_left.bind (run row27654Orientation.signs 25 0x8254845285714251872187908490987085b742b721b7b175849380728790987043509740b540547150719741872185212170)) = box27654_5_gram8_run0 := by decide +kernel

private theorem box27654_5_gram8_run : box27654_5_gram7_left.bind (run row27654Orientation.signs 25 0x8254845285714251872187908490987085b742b721b7b175849380728790987043509740b540547150719741872185212170) = box27654_5_gram8_run0 :=
  box27654_5_gram8_run0_eq

def box27654_5_gram8 : Tree 12 := .close 25 0x8254845285714251872187908490987085b742b721b7b175849380728790987043509740b540547150719741872185212170
private theorem box27654_5_gram8_checked : box27654_5_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram8_run (by decide +kernel)

private def box27654_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram7_right.bind (run row27654Orientation.signs 32 0x90848074408184718751854180318490984085b7847581758072874185418721849098708470b54085b721b7b2878475b175b07280728571b07187215021879084909870b54085b721b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287215021879085909870b540854021b7b287b1758072b07187215021879084909870b54021b7b1758593b072807287909870b5409540b287b0728072b07187215021879021b7b287b175849380728790987043509740b54054719741))).map Grid.toRows)
private def box27654_5_gram9_run0 : Option (Grid 12) := box27654_5_gram9_run0Rows.map Grid.ofRows
private theorem box27654_5_gram9_run0_eq : (box27654_5_gram7_right.bind (run row27654Orientation.signs 32 0x90848074408184718751854180318490984085b7847581758072874185418721849098708470b54085b721b7b2878475b175b07280728571b07187215021879084909870b54085b721b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287215021879085909870b540854021b7b287b1758072b07187215021879084909870b54021b7b1758593b072807287909870b5409540b287b0728072b07187215021879021b7b287b175849380728790987043509740b54054719741)) = box27654_5_gram9_run0 := by decide +kernel

private def box27654_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram9_run0.bind (run row27654Orientation.signs 32 0x90848074408184718751854180318490984085b7847581758072874185418721849098708470b54085b721b7b2878475b175b07280728571b07187215021879084909870b54085b721b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287215021879085909870b540854021b7b287b1758072b07187215021))).map Grid.toRows)
private def box27654_5_gram9_run32 : Option (Grid 12) := box27654_5_gram9_run32Rows.map Grid.ofRows
private theorem box27654_5_gram9_run32_eq : (box27654_5_gram9_run0.bind (run row27654Orientation.signs 32 0x90848074408184718751854180318490984085b7847581758072874185418721849098708470b54085b721b7b2878475b175b07280728571b07187215021879084909870b54085b721b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287215021879085909870b540854021b7b287b1758072b07187215021)) = box27654_5_gram9_run32 := by decide +kernel

private def box27654_5_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram9_run32.bind (run row27654Orientation.signs 32 0x90848074408184718751854180318490984085b7847581758072874185418721849098708470b54085b721b7b2878475b175b07280728571b07187215021879084909870))).map Grid.toRows)
private def box27654_5_gram9_run64 : Option (Grid 12) := box27654_5_gram9_run64Rows.map Grid.ofRows
private theorem box27654_5_gram9_run64_eq : (box27654_5_gram9_run32.bind (run row27654Orientation.signs 32 0x90848074408184718751854180318490984085b7847581758072874185418721849098708470b54085b721b7b2878475b175b07280728571b07187215021879084909870)) = box27654_5_gram9_run64 := by decide +kernel

private def box27654_5_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram9_run64.bind (run row27654Orientation.signs 2 0x90848074))).map Grid.toRows)
private def box27654_5_gram9_run96 : Option (Grid 12) := box27654_5_gram9_run96Rows.map Grid.ofRows
private theorem box27654_5_gram9_run96_eq : (box27654_5_gram9_run64.bind (run row27654Orientation.signs 2 0x90848074)) = box27654_5_gram9_run96 := by decide +kernel

private theorem box27654_5_gram9_run : box27654_5_gram7_right.bind (run row27654Orientation.signs 98 0x90848074408184718751854180318490984085b7847581758072874185418721849098708470b54085b721b7b2878475b175b07280728571b07187215021879084909870b54085b721b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287215021879085909870b540854021b7b287b1758072b07187215021879084909870b54021b7b1758593b072807287909870b5409540b287b0728072b07187215021879021b7b287b175849380728790987043509740b54054719741) = box27654_5_gram9_run96 :=
  run_from_eq row27654Orientation.signs 32 66 0x90848074408184718751854180318490984085b7847581758072874185418721849098708470b54085b721b7b2878475b175b07280728571b07187215021879084909870b54085b721b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287215021879085909870b540854021b7b287b1758072b07187215021879084909870b54021b7b1758593b072807287909870b5409540b287b0728072b07187215021879021b7b287b175849380728790987043509740b54054719741 box27654_5_gram9_run0_eq (run_from_eq row27654Orientation.signs 32 34 0x90848074408184718751854180318490984085b7847581758072874185418721849098708470b54085b721b7b2878475b175b07280728571b07187215021879084909870b54085b721b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287215021879085909870b540854021b7b287b1758072b07187215021 box27654_5_gram9_run32_eq (run_from_eq row27654Orientation.signs 32 2 0x90848074408184718751854180318490984085b7847581758072874185418721849098708470b54085b721b7b2878475b175b07280728571b07187215021879084909870 box27654_5_gram9_run64_eq (box27654_5_gram9_run96_eq)))

def box27654_5_gram9 : Tree 12 := .close 98 0x90848074408184718751854180318490984085b7847581758072874185418721849098708470b54085b721b7b2878475b175b07280728571b07187215021879084909870b54085b721b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287215021879085909870b540854021b7b287b1758072b07187215021879084909870b54021b7b1758593b072807287909870b5409540b287b0728072b07187215021879021b7b287b175849380728790987043509740b54054719741
private theorem box27654_5_gram9_checked : box27654_5_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram9_run (by decide +kernel)

def box27654_5_gram7 : Tree 12 := .split 6 0xb072b2878072872150212170 1 7 (-121107330360644) box27654_5_gram8 box27654_5_gram9
private theorem box27654_5_gram7_checked : box27654_5_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram7_run box27654_5_gram7_left_eq box27654_5_gram7_right_eq box27654_5_gram8_checked box27654_5_gram9_checked

private def box27654_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram6_right.bind (run row27654Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27654_5_gram10_run0 : Option (Grid 12) := box27654_5_gram10_run0Rows.map Grid.ofRows
private theorem box27654_5_gram10_run0_eq : (box27654_5_gram6_right.bind (run row27654Orientation.signs 1 0x7310)) = box27654_5_gram10_run0 := by decide +kernel

private theorem box27654_5_gram10_run : box27654_5_gram6_right.bind (run row27654Orientation.signs 1 0x7310) = box27654_5_gram10_run0 :=
  box27654_5_gram10_run0_eq

private def box27654_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram10_run0 0 0 1 7 (-121107330360644) false).map Grid.toRows)
private def box27654_5_gram10_left : Option (Grid 12) := box27654_5_gram10_leftRows.map Grid.ofRows
private theorem box27654_5_gram10_left_eq : splitChild? row27654Orientation.signs box27654_5_gram10_run0 0 0 1 7 (-121107330360644) false = box27654_5_gram10_left := by decide +kernel

private def box27654_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram10_run0 0 0 1 7 (-121107330360644) true).map Grid.toRows)
private def box27654_5_gram10_right : Option (Grid 12) := box27654_5_gram10_rightRows.map Grid.ofRows
private theorem box27654_5_gram10_right_eq : splitChild? row27654Orientation.signs box27654_5_gram10_run0 0 0 1 7 (-121107330360644) true = box27654_5_gram10_right := by decide +kernel

private def box27654_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram10_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_5_gram11_run0 : Option (Grid 12) := box27654_5_gram11_run0Rows.map Grid.ofRows
private theorem box27654_5_gram11_run0_eq : (box27654_5_gram10_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_5_gram11_run0 := by decide +kernel

private theorem box27654_5_gram11_run : box27654_5_gram10_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_5_gram11_run0 :=
  box27654_5_gram11_run0_eq

def box27654_5_gram11 : Tree 12 := .close 1 0x7210
private theorem box27654_5_gram11_checked : box27654_5_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram11_run (by decide +kernel)

private def box27654_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram10_right.bind (run row27654Orientation.signs 16 0xb287872121b7b175b352b5323270b28797537341534150414350954054715071))).map Grid.toRows)
private def box27654_5_gram12_run0 : Option (Grid 12) := box27654_5_gram12_run0Rows.map Grid.ofRows
private theorem box27654_5_gram12_run0_eq : (box27654_5_gram10_right.bind (run row27654Orientation.signs 16 0xb287872121b7b175b352b5323270b28797537341534150414350954054715071)) = box27654_5_gram12_run0 := by decide +kernel

private theorem box27654_5_gram12_run : box27654_5_gram10_right.bind (run row27654Orientation.signs 16 0xb287872121b7b175b352b5323270b28797537341534150414350954054715071) = box27654_5_gram12_run0 :=
  box27654_5_gram12_run0_eq

private def box27654_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram12_run0 0 0 0 7 (101984766519495) false).map Grid.toRows)
private def box27654_5_gram12_left : Option (Grid 12) := box27654_5_gram12_leftRows.map Grid.ofRows
private theorem box27654_5_gram12_left_eq : splitChild? row27654Orientation.signs box27654_5_gram12_run0 0 0 0 7 (101984766519495) false = box27654_5_gram12_left := by decide +kernel

private def box27654_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram12_run0 0 0 0 7 (101984766519495) true).map Grid.toRows)
private def box27654_5_gram12_right : Option (Grid 12) := box27654_5_gram12_rightRows.map Grid.ofRows
private theorem box27654_5_gram12_right_eq : splitChild? row27654Orientation.signs box27654_5_gram12_run0 0 0 0 7 (101984766519495) true = box27654_5_gram12_right := by decide +kernel

private def box27654_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram12_left.bind (run row27654Orientation.signs 32 0x85baa8b2b281b175b352b532b281b175b352b532b281b175b352b532b2819870b170a097b287b175b9749253b0728072b5328532872192703270217097407310))).map Grid.toRows)
private def box27654_5_gram13_run0 : Option (Grid 12) := box27654_5_gram13_run0Rows.map Grid.ofRows
private theorem box27654_5_gram13_run0_eq : (box27654_5_gram12_left.bind (run row27654Orientation.signs 32 0x85baa8b2b281b175b352b532b281b175b352b532b281b175b352b532b2819870b170a097b287b175b9749253b0728072b5328532872192703270217097407310)) = box27654_5_gram13_run0 := by decide +kernel

private theorem box27654_5_gram13_run : box27654_5_gram12_left.bind (run row27654Orientation.signs 32 0x85baa8b2b281b175b352b532b281b175b352b532b281b175b352b532b2819870b170a097b287b175b9749253b0728072b5328532872192703270217097407310) = box27654_5_gram13_run0 :=
  box27654_5_gram13_run0_eq

private def box27654_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram13_run0 0 0 1 7 (-110894952748348) false).map Grid.toRows)
private def box27654_5_gram13_left : Option (Grid 12) := box27654_5_gram13_leftRows.map Grid.ofRows
private theorem box27654_5_gram13_left_eq : splitChild? row27654Orientation.signs box27654_5_gram13_run0 0 0 1 7 (-110894952748348) false = box27654_5_gram13_left := by decide +kernel

private def box27654_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram13_run0 0 0 1 7 (-110894952748348) true).map Grid.toRows)
private def box27654_5_gram13_right : Option (Grid 12) := box27654_5_gram13_rightRows.map Grid.ofRows
private theorem box27654_5_gram13_right_eq : splitChild? row27654Orientation.signs box27654_5_gram13_run0 0 0 1 7 (-110894952748348) true = box27654_5_gram13_right := by decide +kernel

private def box27654_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram13_left.bind (run row27654Orientation.signs 24 0x853050a985b7a0b780b7b0a5a095b084879384938452b5328432857154714371b0715071425173418721327021707310))).map Grid.toRows)
private def box27654_5_gram14_run0 : Option (Grid 12) := box27654_5_gram14_run0Rows.map Grid.ofRows
private theorem box27654_5_gram14_run0_eq : (box27654_5_gram13_left.bind (run row27654Orientation.signs 24 0x853050a985b7a0b780b7b0a5a095b084879384938452b5328432857154714371b0715071425173418721327021707310)) = box27654_5_gram14_run0 := by decide +kernel

private theorem box27654_5_gram14_run : box27654_5_gram13_left.bind (run row27654Orientation.signs 24 0x853050a985b7a0b780b7b0a5a095b084879384938452b5328432857154714371b0715071425173418721327021707310) = box27654_5_gram14_run0 :=
  box27654_5_gram14_run0_eq

def box27654_5_gram14 : Tree 12 := .close 24 0x853050a985b7a0b780b7b0a5a095b084879384938452b5328432857154714371b0715071425173418721327021707310
private theorem box27654_5_gram14_checked : box27654_5_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram14_run (by decide +kernel)

private def box27654_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram13_right.bind (run row27654Orientation.signs 26 0x95a0a950954095ba50a9a095a0b4b094b98390539852b352b532b281a451534150413270b9409540b17554714371b07150717341))).map Grid.toRows)
private def box27654_5_gram15_run0 : Option (Grid 12) := box27654_5_gram15_run0Rows.map Grid.ofRows
private theorem box27654_5_gram15_run0_eq : (box27654_5_gram13_right.bind (run row27654Orientation.signs 26 0x95a0a950954095ba50a9a095a0b4b094b98390539852b352b532b281a451534150413270b9409540b17554714371b07150717341)) = box27654_5_gram15_run0 := by decide +kernel

private theorem box27654_5_gram15_run : box27654_5_gram13_right.bind (run row27654Orientation.signs 26 0x95a0a950954095ba50a9a095a0b4b094b98390539852b352b532b281a451534150413270b9409540b17554714371b07150717341) = box27654_5_gram15_run0 :=
  box27654_5_gram15_run0_eq

def box27654_5_gram15 : Tree 12 := .close 26 0x95a0a950954095ba50a9a095a0b4b094b98390539852b352b532b281a451534150413270b9409540b17554714371b07150717341
private theorem box27654_5_gram15_checked : box27654_5_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram15_run (by decide +kernel)

def box27654_5_gram13 : Tree 12 := .split 32 0x85baa8b2b281b175b352b532b281b175b352b532b281b175b352b532b2819870b170a097b287b175b9749253b0728072b5328532872192703270217097407310 1 7 (-110894952748348) box27654_5_gram14 box27654_5_gram15
private theorem box27654_5_gram13_checked : box27654_5_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram13_run box27654_5_gram13_left_eq box27654_5_gram13_right_eq box27654_5_gram14_checked box27654_5_gram15_checked

private def box27654_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram12_right.bind (run row27654Orientation.signs 32 0x82b7b2818741b175849398528452853232708450954085ba52739253a8b29832b53285328432b2817341534142314031b321b175b5328032b281437150713270b17021707310))).map Grid.toRows)
private def box27654_5_gram16_run0 : Option (Grid 12) := box27654_5_gram16_run0Rows.map Grid.ofRows
private theorem box27654_5_gram16_run0_eq : (box27654_5_gram12_right.bind (run row27654Orientation.signs 32 0x82b7b2818741b175849398528452853232708450954085ba52739253a8b29832b53285328432b2817341534142314031b321b175b5328032b281437150713270b17021707310)) = box27654_5_gram16_run0 := by decide +kernel

private def box27654_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram16_run0.bind (run row27654Orientation.signs 3 0x82b7b2818741))).map Grid.toRows)
private def box27654_5_gram16_run32 : Option (Grid 12) := box27654_5_gram16_run32Rows.map Grid.ofRows
private theorem box27654_5_gram16_run32_eq : (box27654_5_gram16_run0.bind (run row27654Orientation.signs 3 0x82b7b2818741)) = box27654_5_gram16_run32 := by decide +kernel

private theorem box27654_5_gram16_run : box27654_5_gram12_right.bind (run row27654Orientation.signs 35 0x82b7b2818741b175849398528452853232708450954085ba52739253a8b29832b53285328432b2817341534142314031b321b175b5328032b281437150713270b17021707310) = box27654_5_gram16_run32 :=
  run_from_eq row27654Orientation.signs 32 3 0x82b7b2818741b175849398528452853232708450954085ba52739253a8b29832b53285328432b2817341534142314031b321b175b5328032b281437150713270b17021707310 box27654_5_gram16_run0_eq (box27654_5_gram16_run32_eq)

def box27654_5_gram16 : Tree 12 := .close 35 0x82b7b2818741b175849398528452853232708450954085ba52739253a8b29832b53285328432b2817341534142314031b321b175b5328032b281437150713270b17021707310
private theorem box27654_5_gram16_checked : box27654_5_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram16_run (by decide +kernel)

def box27654_5_gram12 : Tree 12 := .split 16 0xb287872121b7b175b352b5323270b28797537341534150414350954054715071 0 7 (101984766519495) box27654_5_gram13 box27654_5_gram16
private theorem box27654_5_gram12_checked : box27654_5_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram12_run box27654_5_gram12_left_eq box27654_5_gram12_right_eq box27654_5_gram13_checked box27654_5_gram16_checked

def box27654_5_gram10 : Tree 12 := .split 1 0x7310 1 7 (-121107330360644) box27654_5_gram11 box27654_5_gram12
private theorem box27654_5_gram10_checked : box27654_5_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram10_run box27654_5_gram10_left_eq box27654_5_gram10_right_eq box27654_5_gram11_checked box27654_5_gram12_checked

def box27654_5_gram6 : Tree 12 := .split 2 0x95415471 0 7 (90427018512760) box27654_5_gram7 box27654_5_gram10
private theorem box27654_5_gram6_checked : box27654_5_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram6_run box27654_5_gram6_left_eq box27654_5_gram6_right_eq box27654_5_gram7_checked box27654_5_gram10_checked

def box27654_5_gram4 : Tree 12 := .split 0 0x0 1 7 (-141532085585235) box27654_5_gram5 box27654_5_gram6
private theorem box27654_5_gram4_checked : box27654_5_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram4_run box27654_5_gram4_left_eq box27654_5_gram4_right_eq box27654_5_gram5_checked box27654_5_gram6_checked

def box27654_5_gram2 : Tree 12 := .split 0 0x0 0 7 (67311522499290) box27654_5_gram3 box27654_5_gram4
private theorem box27654_5_gram2_checked : box27654_5_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram2_run box27654_5_gram2_left_eq box27654_5_gram2_right_eq box27654_5_gram3_checked box27654_5_gram4_checked

private def box27654_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram1_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_5_gram17_run0 : Option (Grid 12) := box27654_5_gram17_run0Rows.map Grid.ofRows
private theorem box27654_5_gram17_run0_eq : (box27654_5_gram1_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_5_gram17_run0 := by decide +kernel

private theorem box27654_5_gram17_run : box27654_5_gram1_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_5_gram17_run0 :=
  box27654_5_gram17_run0_eq

private def box27654_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram17_run0 0 0 0 7 (67311522499290) false).map Grid.toRows)
private def box27654_5_gram17_left : Option (Grid 12) := box27654_5_gram17_leftRows.map Grid.ofRows
private theorem box27654_5_gram17_left_eq : splitChild? row27654Orientation.signs box27654_5_gram17_run0 0 0 0 7 (67311522499290) false = box27654_5_gram17_left := by decide +kernel

private def box27654_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram17_run0 0 0 0 7 (67311522499290) true).map Grid.toRows)
private def box27654_5_gram17_right : Option (Grid 12) := box27654_5_gram17_rightRows.map Grid.ofRows
private theorem box27654_5_gram17_right_eq : splitChild? row27654Orientation.signs box27654_5_gram17_run0 0 0 0 7 (67311522499290) true = box27654_5_gram17_right := by decide +kernel

private def box27654_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram17_left.bind (run row27654Orientation.signs 16 0xb084b082b072408180718490987084708710b287807287908490987097408720))).map Grid.toRows)
private def box27654_5_gram18_run0 : Option (Grid 12) := box27654_5_gram18_run0Rows.map Grid.ofRows
private theorem box27654_5_gram18_run0_eq : (box27654_5_gram17_left.bind (run row27654Orientation.signs 16 0xb084b082b072408180718490987084708710b287807287908490987097408720)) = box27654_5_gram18_run0 := by decide +kernel

private theorem box27654_5_gram18_run : box27654_5_gram17_left.bind (run row27654Orientation.signs 16 0xb084b082b072408180718490987084708710b287807287908490987097408720) = box27654_5_gram18_run0 :=
  box27654_5_gram18_run0_eq

def box27654_5_gram18 : Tree 12 := .close 16 0xb084b082b072408180718490987084708710b287807287908490987097408720
private theorem box27654_5_gram18_checked : box27654_5_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram18_run (by decide +kernel)

private theorem box27654_5_gram19_run : box27654_5_gram17_right.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram17_right :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram17_right

private def box27654_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram17_right 0 0 1 7 (-59833064686869) false).map Grid.toRows)
private def box27654_5_gram19_left : Option (Grid 12) := box27654_5_gram19_leftRows.map Grid.ofRows
private theorem box27654_5_gram19_left_eq : splitChild? row27654Orientation.signs box27654_5_gram17_right 0 0 1 7 (-59833064686869) false = box27654_5_gram19_left := by decide +kernel

private def box27654_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram17_right 0 0 1 7 (-59833064686869) true).map Grid.toRows)
private def box27654_5_gram19_right : Option (Grid 12) := box27654_5_gram19_rightRows.map Grid.ofRows
private theorem box27654_5_gram19_right_eq : splitChild? row27654Orientation.signs box27654_5_gram17_right 0 0 1 7 (-59833064686869) true = box27654_5_gram19_right := by decide +kernel

private theorem box27654_5_gram20_run : box27654_5_gram19_left.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram19_left :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram19_left

private def box27654_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram19_left 0 0 0 7 (90427018512760) false).map Grid.toRows)
private def box27654_5_gram20_left : Option (Grid 12) := box27654_5_gram20_leftRows.map Grid.ofRows
private theorem box27654_5_gram20_left_eq : splitChild? row27654Orientation.signs box27654_5_gram19_left 0 0 0 7 (90427018512760) false = box27654_5_gram20_left := by decide +kernel

private def box27654_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram19_left 0 0 0 7 (90427018512760) true).map Grid.toRows)
private def box27654_5_gram20_right : Option (Grid 12) := box27654_5_gram20_rightRows.map Grid.ofRows
private theorem box27654_5_gram20_right_eq : splitChild? row27654Orientation.signs box27654_5_gram19_left 0 0 0 7 (90427018512760) true = box27654_5_gram20_right := by decide +kernel

private def box27654_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram20_left.bind (run row27654Orientation.signs 2 0x87208072))).map Grid.toRows)
private def box27654_5_gram21_run0 : Option (Grid 12) := box27654_5_gram21_run0Rows.map Grid.ofRows
private theorem box27654_5_gram21_run0_eq : (box27654_5_gram20_left.bind (run row27654Orientation.signs 2 0x87208072)) = box27654_5_gram21_run0 := by decide +kernel

private theorem box27654_5_gram21_run : box27654_5_gram20_left.bind (run row27654Orientation.signs 2 0x87208072) = box27654_5_gram21_run0 :=
  box27654_5_gram21_run0_eq

private def box27654_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram21_run0 0 0 1 7 (-80257819911461) false).map Grid.toRows)
private def box27654_5_gram21_left : Option (Grid 12) := box27654_5_gram21_leftRows.map Grid.ofRows
private theorem box27654_5_gram21_left_eq : splitChild? row27654Orientation.signs box27654_5_gram21_run0 0 0 1 7 (-80257819911461) false = box27654_5_gram21_left := by decide +kernel

private def box27654_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram21_run0 0 0 1 7 (-80257819911461) true).map Grid.toRows)
private def box27654_5_gram21_right : Option (Grid 12) := box27654_5_gram21_rightRows.map Grid.ofRows
private theorem box27654_5_gram21_right_eq : splitChild? row27654Orientation.signs box27654_5_gram21_run0 0 0 1 7 (-80257819911461) true = box27654_5_gram21_right := by decide +kernel

private def box27654_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram21_left.bind (run row27654Orientation.signs 32 0x80b7b084b0728072b2818790849021702130321082b7b175b5728072b281847187909870b17021308720b287b175b572b072807287903280327087207310b2877382807287909870872080728790987080728790987097404071))).map Grid.toRows)
private def box27654_5_gram22_run0 : Option (Grid 12) := box27654_5_gram22_run0Rows.map Grid.ofRows
private theorem box27654_5_gram22_run0_eq : (box27654_5_gram21_left.bind (run row27654Orientation.signs 32 0x80b7b084b0728072b2818790849021702130321082b7b175b5728072b281847187909870b17021308720b287b175b572b072807287903280327087207310b2877382807287909870872080728790987080728790987097404071)) = box27654_5_gram22_run0 := by decide +kernel

private def box27654_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram22_run0.bind (run row27654Orientation.signs 13 0x80b7b084b0728072b2818790849021702130321082b7b175b572))).map Grid.toRows)
private def box27654_5_gram22_run32 : Option (Grid 12) := box27654_5_gram22_run32Rows.map Grid.ofRows
private theorem box27654_5_gram22_run32_eq : (box27654_5_gram22_run0.bind (run row27654Orientation.signs 13 0x80b7b084b0728072b2818790849021702130321082b7b175b572)) = box27654_5_gram22_run32 := by decide +kernel

private theorem box27654_5_gram22_run : box27654_5_gram21_left.bind (run row27654Orientation.signs 45 0x80b7b084b0728072b2818790849021702130321082b7b175b5728072b281847187909870b17021308720b287b175b572b072807287903280327087207310b2877382807287909870872080728790987080728790987097404071) = box27654_5_gram22_run32 :=
  run_from_eq row27654Orientation.signs 32 13 0x80b7b084b0728072b2818790849021702130321082b7b175b5728072b281847187909870b17021308720b287b175b572b072807287903280327087207310b2877382807287909870872080728790987080728790987097404071 box27654_5_gram22_run0_eq (box27654_5_gram22_run32_eq)

def box27654_5_gram22 : Tree 12 := .close 45 0x80b7b084b0728072b2818790849021702130321082b7b175b5728072b281847187909870b17021308720b287b175b572b072807287903280327087207310b2877382807287909870872080728790987080728790987097404071
private theorem box27654_5_gram22_checked : box27654_5_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram22_run (by decide +kernel)

private def box27654_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram21_right.bind (run row27654Orientation.signs 26 0x80b4b094b983b073b372b072b281849032809870b1702130872087108493b0738073987043703270973087307310b17440717351))).map Grid.toRows)
private def box27654_5_gram23_run0 : Option (Grid 12) := box27654_5_gram23_run0Rows.map Grid.ofRows
private theorem box27654_5_gram23_run0_eq : (box27654_5_gram21_right.bind (run row27654Orientation.signs 26 0x80b4b094b983b073b372b072b281849032809870b1702130872087108493b0738073987043703270973087307310b17440717351)) = box27654_5_gram23_run0 := by decide +kernel

private theorem box27654_5_gram23_run : box27654_5_gram21_right.bind (run row27654Orientation.signs 26 0x80b4b094b983b073b372b072b281849032809870b1702130872087108493b0738073987043703270973087307310b17440717351) = box27654_5_gram23_run0 :=
  box27654_5_gram23_run0_eq

def box27654_5_gram23 : Tree 12 := .close 26 0x80b4b094b983b073b372b072b281849032809870b1702130872087108493b0738073987043703270973087307310b17440717351
private theorem box27654_5_gram23_checked : box27654_5_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram23_run (by decide +kernel)

def box27654_5_gram21 : Tree 12 := .split 2 0x87208072 1 7 (-80257819911461) box27654_5_gram22 box27654_5_gram23
private theorem box27654_5_gram21_checked : box27654_5_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram21_run box27654_5_gram21_left_eq box27654_5_gram21_right_eq box27654_5_gram22_checked box27654_5_gram23_checked

private theorem box27654_5_gram24_run : box27654_5_gram20_right.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram20_right :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram20_right

private def box27654_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram20_right 0 0 1 7 (-80257819911461) false).map Grid.toRows)
private def box27654_5_gram24_left : Option (Grid 12) := box27654_5_gram24_leftRows.map Grid.ofRows
private theorem box27654_5_gram24_left_eq : splitChild? row27654Orientation.signs box27654_5_gram20_right 0 0 1 7 (-80257819911461) false = box27654_5_gram24_left := by decide +kernel

private def box27654_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram20_right 0 0 1 7 (-80257819911461) true).map Grid.toRows)
private def box27654_5_gram24_right : Option (Grid 12) := box27654_5_gram24_rightRows.map Grid.ofRows
private theorem box27654_5_gram24_right_eq : splitChild? row27654Orientation.signs box27654_5_gram20_right 0 0 1 7 (-80257819911461) true = box27654_5_gram24_right := by decide +kernel

private theorem box27654_5_gram25_run : box27654_5_gram24_left.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram24_left :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram24_left

private def box27654_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram24_left 0 0 0 7 (101984766519495) false).map Grid.toRows)
private def box27654_5_gram25_left : Option (Grid 12) := box27654_5_gram25_leftRows.map Grid.ofRows
private theorem box27654_5_gram25_left_eq : splitChild? row27654Orientation.signs box27654_5_gram24_left 0 0 0 7 (101984766519495) false = box27654_5_gram25_left := by decide +kernel

private def box27654_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram24_left 0 0 0 7 (101984766519495) true).map Grid.toRows)
private def box27654_5_gram25_right : Option (Grid 12) := box27654_5_gram25_rightRows.map Grid.ofRows
private theorem box27654_5_gram25_right_eq : splitChild? row27654Orientation.signs box27654_5_gram24_left 0 0 0 7 (101984766519495) true = box27654_5_gram25_right := by decide +kernel

private def box27654_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram25_left.bind (run row27654Orientation.signs 2 0x42b7b287))).map Grid.toRows)
private def box27654_5_gram26_run0 : Option (Grid 12) := box27654_5_gram26_run0Rows.map Grid.ofRows
private theorem box27654_5_gram26_run0_eq : (box27654_5_gram25_left.bind (run row27654Orientation.signs 2 0x42b7b287)) = box27654_5_gram26_run0 := by decide +kernel

private theorem box27654_5_gram26_run : box27654_5_gram25_left.bind (run row27654Orientation.signs 2 0x42b7b287) = box27654_5_gram26_run0 :=
  box27654_5_gram26_run0_eq

private def box27654_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram26_run0 0 0 1 7 (-90470197523757) false).map Grid.toRows)
private def box27654_5_gram26_left : Option (Grid 12) := box27654_5_gram26_leftRows.map Grid.ofRows
private theorem box27654_5_gram26_left_eq : splitChild? row27654Orientation.signs box27654_5_gram26_run0 0 0 1 7 (-90470197523757) false = box27654_5_gram26_left := by decide +kernel

private def box27654_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram26_run0 0 0 1 7 (-90470197523757) true).map Grid.toRows)
private def box27654_5_gram26_right : Option (Grid 12) := box27654_5_gram26_rightRows.map Grid.ofRows
private theorem box27654_5_gram26_right_eq : splitChild? row27654Orientation.signs box27654_5_gram26_run0 0 0 1 7 (-90470197523757) true = box27654_5_gram26_right := by decide +kernel

private def box27654_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram26_left.bind (run row27654Orientation.signs 16 0xb175a097b97498709740b5409753b072a4517341435095405471507187212170))).map Grid.toRows)
private def box27654_5_gram27_run0 : Option (Grid 12) := box27654_5_gram27_run0Rows.map Grid.ofRows
private theorem box27654_5_gram27_run0_eq : (box27654_5_gram26_left.bind (run row27654Orientation.signs 16 0xb175a097b97498709740b5409753b072a4517341435095405471507187212170)) = box27654_5_gram27_run0 := by decide +kernel

private theorem box27654_5_gram27_run : box27654_5_gram26_left.bind (run row27654Orientation.signs 16 0xb175a097b97498709740b5409753b072a4517341435095405471507187212170) = box27654_5_gram27_run0 :=
  box27654_5_gram27_run0_eq

private def box27654_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram27_run0 0 0 0 7 (96205892516127) false).map Grid.toRows)
private def box27654_5_gram27_left : Option (Grid 12) := box27654_5_gram27_leftRows.map Grid.ofRows
private theorem box27654_5_gram27_left_eq : splitChild? row27654Orientation.signs box27654_5_gram27_run0 0 0 0 7 (96205892516127) false = box27654_5_gram27_left := by decide +kernel

private def box27654_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram27_run0 0 0 0 7 (96205892516127) true).map Grid.toRows)
private def box27654_5_gram27_right : Option (Grid 12) := box27654_5_gram27_rightRows.map Grid.ofRows
private theorem box27654_5_gram27_right_eq : splitChild? row27654Orientation.signs box27654_5_gram27_run0 0 0 0 7 (96205892516127) true = box27654_5_gram27_right := by decide +kernel

private def box27654_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram27_left.bind (run row27654Orientation.signs 17 0x953050a990a5a0b4b0845074849398528532843280324371b0714071927032707310))).map Grid.toRows)
private def box27654_5_gram28_run0 : Option (Grid 12) := box27654_5_gram28_run0Rows.map Grid.ofRows
private theorem box27654_5_gram28_run0_eq : (box27654_5_gram27_left.bind (run row27654Orientation.signs 17 0x953050a990a5a0b4b0845074849398528532843280324371b0714071927032707310)) = box27654_5_gram28_run0 := by decide +kernel

private theorem box27654_5_gram28_run : box27654_5_gram27_left.bind (run row27654Orientation.signs 17 0x953050a990a5a0b4b0845074849398528532843280324371b0714071927032707310) = box27654_5_gram28_run0 :=
  box27654_5_gram28_run0_eq

def box27654_5_gram28 : Tree 12 := .close 17 0x953050a990a5a0b4b0845074849398528532843280324371b0714071927032707310
private theorem box27654_5_gram28_checked : box27654_5_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram28_run (by decide +kernel)

private def box27654_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram27_right.bind (run row27654Orientation.signs 22 0x95bab9839852b35253414350b940b5409540b0a950a9b287a095b9839852b3528532b0715071927032707310))).map Grid.toRows)
private def box27654_5_gram29_run0 : Option (Grid 12) := box27654_5_gram29_run0Rows.map Grid.ofRows
private theorem box27654_5_gram29_run0_eq : (box27654_5_gram27_right.bind (run row27654Orientation.signs 22 0x95bab9839852b35253414350b940b5409540b0a950a9b287a095b9839852b3528532b0715071927032707310)) = box27654_5_gram29_run0 := by decide +kernel

private theorem box27654_5_gram29_run : box27654_5_gram27_right.bind (run row27654Orientation.signs 22 0x95bab9839852b35253414350b940b5409540b0a950a9b287a095b9839852b3528532b0715071927032707310) = box27654_5_gram29_run0 :=
  box27654_5_gram29_run0_eq

def box27654_5_gram29 : Tree 12 := .close 22 0x95bab9839852b35253414350b940b5409540b0a950a9b287a095b9839852b3528532b0715071927032707310
private theorem box27654_5_gram29_checked : box27654_5_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram29_run (by decide +kernel)

def box27654_5_gram27 : Tree 12 := .split 16 0xb175a097b97498709740b5409753b072a4517341435095405471507187212170 0 7 (96205892516127) box27654_5_gram28 box27654_5_gram29
private theorem box27654_5_gram27_checked : box27654_5_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram27_run box27654_5_gram27_left_eq box27654_5_gram27_right_eq box27654_5_gram28_checked box27654_5_gram29_checked

private def box27654_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram26_right.bind (run row27654Orientation.signs 30 0xb08484938073843287b19871437187213270b170217043507310b0a950a9a0952174a052507173414270974095404310b174b0745074547150714071))).map Grid.toRows)
private def box27654_5_gram30_run0 : Option (Grid 12) := box27654_5_gram30_run0Rows.map Grid.ofRows
private theorem box27654_5_gram30_run0_eq : (box27654_5_gram26_right.bind (run row27654Orientation.signs 30 0xb08484938073843287b19871437187213270b170217043507310b0a950a9a0952174a052507173414270974095404310b174b0745074547150714071)) = box27654_5_gram30_run0 := by decide +kernel

private theorem box27654_5_gram30_run : box27654_5_gram26_right.bind (run row27654Orientation.signs 30 0xb08484938073843287b19871437187213270b170217043507310b0a950a9a0952174a052507173414270974095404310b174b0745074547150714071) = box27654_5_gram30_run0 :=
  box27654_5_gram30_run0_eq

def box27654_5_gram30 : Tree 12 := .close 30 0xb08484938073843287b19871437187213270b170217043507310b0a950a9a0952174a052507173414270974095404310b174b0745074547150714071
private theorem box27654_5_gram30_checked : box27654_5_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram30_run (by decide +kernel)

def box27654_5_gram26 : Tree 12 := .split 2 0x42b7b287 1 7 (-90470197523757) box27654_5_gram27 box27654_5_gram30
private theorem box27654_5_gram26_checked : box27654_5_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram26_run box27654_5_gram26_left_eq box27654_5_gram26_right_eq box27654_5_gram27_checked box27654_5_gram30_checked

private def box27654_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram25_right.bind (run row27654Orientation.signs 3 0xb28787212170))).map Grid.toRows)
private def box27654_5_gram31_run0 : Option (Grid 12) := box27654_5_gram31_run0Rows.map Grid.ofRows
private theorem box27654_5_gram31_run0_eq : (box27654_5_gram25_right.bind (run row27654Orientation.signs 3 0xb28787212170)) = box27654_5_gram31_run0 := by decide +kernel

private theorem box27654_5_gram31_run : box27654_5_gram25_right.bind (run row27654Orientation.signs 3 0xb28787212170) = box27654_5_gram31_run0 :=
  box27654_5_gram31_run0_eq

private def box27654_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram31_run0 0 0 1 7 (-90470197523757) false).map Grid.toRows)
private def box27654_5_gram31_left : Option (Grid 12) := box27654_5_gram31_leftRows.map Grid.ofRows
private theorem box27654_5_gram31_left_eq : splitChild? row27654Orientation.signs box27654_5_gram31_run0 0 0 1 7 (-90470197523757) false = box27654_5_gram31_left := by decide +kernel

private def box27654_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram31_run0 0 0 1 7 (-90470197523757) true).map Grid.toRows)
private def box27654_5_gram31_right : Option (Grid 12) := box27654_5_gram31_rightRows.map Grid.ofRows
private theorem box27654_5_gram31_right_eq : splitChild? row27654Orientation.signs box27654_5_gram31_run0 0 0 1 7 (-90470197523757) true = box27654_5_gram31_right := by decide +kernel

private def box27654_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram31_left.bind (run row27654Orientation.signs 25 0xa495a295b175b352b53285329870327097409540975392539053b072a4517341534143509540b28754715071872121707310))).map Grid.toRows)
private def box27654_5_gram32_run0 : Option (Grid 12) := box27654_5_gram32_run0Rows.map Grid.ofRows
private theorem box27654_5_gram32_run0_eq : (box27654_5_gram31_left.bind (run row27654Orientation.signs 25 0xa495a295b175b352b53285329870327097409540975392539053b072a4517341534143509540b28754715071872121707310)) = box27654_5_gram32_run0 := by decide +kernel

private theorem box27654_5_gram32_run : box27654_5_gram31_left.bind (run row27654Orientation.signs 25 0xa495a295b175b352b53285329870327097409540975392539053b072a4517341534143509540b28754715071872121707310) = box27654_5_gram32_run0 :=
  box27654_5_gram32_run0_eq

private def box27654_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram32_run0 0 0 0 7 (107763640522862) false).map Grid.toRows)
private def box27654_5_gram32_left : Option (Grid 12) := box27654_5_gram32_leftRows.map Grid.ofRows
private theorem box27654_5_gram32_left_eq : splitChild? row27654Orientation.signs box27654_5_gram32_run0 0 0 0 7 (107763640522862) false = box27654_5_gram32_left := by decide +kernel

private def box27654_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram32_run0 0 0 0 7 (107763640522862) true).map Grid.toRows)
private def box27654_5_gram32_right : Option (Grid 12) := box27654_5_gram32_rightRows.map Grid.ofRows
private theorem box27654_5_gram32_right_eq : splitChild? row27654Orientation.signs box27654_5_gram32_run0 0 0 0 7 (107763640522862) true = box27654_5_gram32_right := by decide +kernel

private def box27654_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram32_left.bind (run row27654Orientation.signs 32 0x985385b2b28198b095b021b0b570b2705270b940b54085bab0a950a9a095a0b4b983a8b2b0729852b281b17085baa097b175b9749253a8b2b072b352b532b2813270b170217097407310))).map Grid.toRows)
private def box27654_5_gram33_run0 : Option (Grid 12) := box27654_5_gram33_run0Rows.map Grid.ofRows
private theorem box27654_5_gram33_run0_eq : (box27654_5_gram32_left.bind (run row27654Orientation.signs 32 0x985385b2b28198b095b021b0b570b2705270b940b54085bab0a950a9a095a0b4b983a8b2b0729852b281b17085baa097b175b9749253a8b2b072b352b532b2813270b170217097407310)) = box27654_5_gram33_run0 := by decide +kernel

private def box27654_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram33_run0.bind (run row27654Orientation.signs 5 0x985385b2b28198b095b0))).map Grid.toRows)
private def box27654_5_gram33_run32 : Option (Grid 12) := box27654_5_gram33_run32Rows.map Grid.ofRows
private theorem box27654_5_gram33_run32_eq : (box27654_5_gram33_run0.bind (run row27654Orientation.signs 5 0x985385b2b28198b095b0)) = box27654_5_gram33_run32 := by decide +kernel

private theorem box27654_5_gram33_run : box27654_5_gram32_left.bind (run row27654Orientation.signs 37 0x985385b2b28198b095b021b0b570b2705270b940b54085bab0a950a9a095a0b4b983a8b2b0729852b281b17085baa097b175b9749253a8b2b072b352b532b2813270b170217097407310) = box27654_5_gram33_run32 :=
  run_from_eq row27654Orientation.signs 32 5 0x985385b2b28198b095b021b0b570b2705270b940b54085bab0a950a9a095a0b4b983a8b2b0729852b281b17085baa097b175b9749253a8b2b072b352b532b2813270b170217097407310 box27654_5_gram33_run0_eq (box27654_5_gram33_run32_eq)

def box27654_5_gram33 : Tree 12 := .close 37 0x985385b2b28198b095b021b0b570b2705270b940b54085bab0a950a9a095a0b4b983a8b2b0729852b281b17085baa097b175b9749253a8b2b072b352b532b2813270b170217097407310
private theorem box27654_5_gram33_checked : box27654_5_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram33_run (by decide +kernel)

private def box27654_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram32_right.bind (run row27654Orientation.signs 31 0xa95050a9a0b7a097a7b49053b072b281a451a4909540b175a0b4b08484939053b0729852a152b53284328032b28143715071423192703270b17021707310))).map Grid.toRows)
private def box27654_5_gram34_run0 : Option (Grid 12) := box27654_5_gram34_run0Rows.map Grid.ofRows
private theorem box27654_5_gram34_run0_eq : (box27654_5_gram32_right.bind (run row27654Orientation.signs 31 0xa95050a9a0b7a097a7b49053b072b281a451a4909540b175a0b4b08484939053b0729852a152b53284328032b28143715071423192703270b17021707310)) = box27654_5_gram34_run0 := by decide +kernel

private theorem box27654_5_gram34_run : box27654_5_gram32_right.bind (run row27654Orientation.signs 31 0xa95050a9a0b7a097a7b49053b072b281a451a4909540b175a0b4b08484939053b0729852a152b53284328032b28143715071423192703270b17021707310) = box27654_5_gram34_run0 :=
  box27654_5_gram34_run0_eq

def box27654_5_gram34 : Tree 12 := .close 31 0xa95050a9a0b7a097a7b49053b072b281a451a4909540b175a0b4b08484939053b0729852a152b53284328032b28143715071423192703270b17021707310
private theorem box27654_5_gram34_checked : box27654_5_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram34_run (by decide +kernel)

def box27654_5_gram32 : Tree 12 := .split 25 0xa495a295b175b352b53285329870327097409540975392539053b072a4517341534143509540b28754715071872121707310 0 7 (107763640522862) box27654_5_gram33 box27654_5_gram34
private theorem box27654_5_gram32_checked : box27654_5_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram32_run box27654_5_gram32_left_eq box27654_5_gram32_right_eq box27654_5_gram33_checked box27654_5_gram34_checked

private def box27654_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram31_right.bind (run row27654Orientation.signs 4 0x7341435054715071))).map Grid.toRows)
private def box27654_5_gram35_run0 : Option (Grid 12) := box27654_5_gram35_run0Rows.map Grid.ofRows
private theorem box27654_5_gram35_run0_eq : (box27654_5_gram31_right.bind (run row27654Orientation.signs 4 0x7341435054715071)) = box27654_5_gram35_run0 := by decide +kernel

private theorem box27654_5_gram35_run : box27654_5_gram31_right.bind (run row27654Orientation.signs 4 0x7341435054715071) = box27654_5_gram35_run0 :=
  box27654_5_gram35_run0_eq

private def box27654_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram35_run0 0 0 0 7 (107763640522862) false).map Grid.toRows)
private def box27654_5_gram35_left : Option (Grid 12) := box27654_5_gram35_leftRows.map Grid.ofRows
private theorem box27654_5_gram35_left_eq : splitChild? row27654Orientation.signs box27654_5_gram35_run0 0 0 0 7 (107763640522862) false = box27654_5_gram35_left := by decide +kernel

private def box27654_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram35_run0 0 0 0 7 (107763640522862) true).map Grid.toRows)
private def box27654_5_gram35_right : Option (Grid 12) := box27654_5_gram35_rightRows.map Grid.ofRows
private theorem box27654_5_gram35_right_eq : splitChild? row27654Orientation.signs box27654_5_gram35_run0 0 0 0 7 (107763640522862) true = box27654_5_gram35_right := by decide +kernel

private def box27654_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram35_left.bind (run row27654Orientation.signs 31 0xb072b2812170b120b0a9a095b1752174b9839053b352a052987150715341872142704350425021509740b540954091404310b0745074b072407132707310))).map Grid.toRows)
private def box27654_5_gram36_run0 : Option (Grid 12) := box27654_5_gram36_run0Rows.map Grid.ofRows
private theorem box27654_5_gram36_run0_eq : (box27654_5_gram35_left.bind (run row27654Orientation.signs 31 0xb072b2812170b120b0a9a095b1752174b9839053b352a052987150715341872142704350425021509740b540954091404310b0745074b072407132707310)) = box27654_5_gram36_run0 := by decide +kernel

private theorem box27654_5_gram36_run : box27654_5_gram35_left.bind (run row27654Orientation.signs 31 0xb072b2812170b120b0a9a095b1752174b9839053b352a052987150715341872142704350425021509740b540954091404310b0745074b072407132707310) = box27654_5_gram36_run0 :=
  box27654_5_gram36_run0_eq

def box27654_5_gram36 : Tree 12 := .close 31 0xb072b2812170b120b0a9a095b1752174b9839053b352a052987150715341872142704350425021509740b540954091404310b0745074b072407132707310
private theorem box27654_5_gram36_checked : box27654_5_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram36_run (by decide +kernel)

private def box27654_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram35_right.bind (run row27654Orientation.signs 4 0x7341534143505071))).map Grid.toRows)
private def box27654_5_gram37_run0 : Option (Grid 12) := box27654_5_gram37_run0Rows.map Grid.ofRows
private theorem box27654_5_gram37_run0_eq : (box27654_5_gram35_right.bind (run row27654Orientation.signs 4 0x7341534143505071)) = box27654_5_gram37_run0 := by decide +kernel

private theorem box27654_5_gram37_run : box27654_5_gram35_right.bind (run row27654Orientation.signs 4 0x7341534143505071) = box27654_5_gram37_run0 :=
  box27654_5_gram37_run0_eq

private def box27654_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram37_run0 0 0 1 7 (-85364008717609) false).map Grid.toRows)
private def box27654_5_gram37_left : Option (Grid 12) := box27654_5_gram37_leftRows.map Grid.ofRows
private theorem box27654_5_gram37_left_eq : splitChild? row27654Orientation.signs box27654_5_gram37_run0 0 0 1 7 (-85364008717609) false = box27654_5_gram37_left := by decide +kernel

private def box27654_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram37_run0 0 0 1 7 (-85364008717609) true).map Grid.toRows)
private def box27654_5_gram37_right : Option (Grid 12) := box27654_5_gram37_rightRows.map Grid.ofRows
private theorem box27654_5_gram37_right_eq : splitChild? row27654Orientation.signs box27654_5_gram37_run0 0 0 1 7 (-85364008717609) true = box27654_5_gram37_right := by decide +kernel

private def box27654_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram37_left.bind (run row27654Orientation.signs 31 0x10baa0959053b072a052b281b1709540a295b17592539053b072b532b281534132709540b287b175b352b532547143715071734187213270b17021707310))).map Grid.toRows)
private def box27654_5_gram38_run0 : Option (Grid 12) := box27654_5_gram38_run0Rows.map Grid.ofRows
private theorem box27654_5_gram38_run0_eq : (box27654_5_gram37_left.bind (run row27654Orientation.signs 31 0x10baa0959053b072a052b281b1709540a295b17592539053b072b532b281534132709540b287b175b352b532547143715071734187213270b17021707310)) = box27654_5_gram38_run0 := by decide +kernel

private theorem box27654_5_gram38_run : box27654_5_gram37_left.bind (run row27654Orientation.signs 31 0x10baa0959053b072a052b281b1709540a295b17592539053b072b532b281534132709540b287b175b352b532547143715071734187213270b17021707310) = box27654_5_gram38_run0 :=
  box27654_5_gram38_run0_eq

def box27654_5_gram38 : Tree 12 := .close 31 0x10baa0959053b072a052b281b1709540a295b17592539053b072b532b281534132709540b287b175b352b532547143715071734187213270b17021707310
private theorem box27654_5_gram38_checked : box27654_5_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram38_run (by decide +kernel)

private def box27654_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram37_right.bind (run row27654Orientation.signs 25 0xa095a0b4b0848493b0738073905398714371b0715071a45153418721215097409540914097307310b1755074547140717341))).map Grid.toRows)
private def box27654_5_gram39_run0 : Option (Grid 12) := box27654_5_gram39_run0Rows.map Grid.ofRows
private theorem box27654_5_gram39_run0_eq : (box27654_5_gram37_right.bind (run row27654Orientation.signs 25 0xa095a0b4b0848493b0738073905398714371b0715071a45153418721215097409540914097307310b1755074547140717341)) = box27654_5_gram39_run0 := by decide +kernel

private theorem box27654_5_gram39_run : box27654_5_gram37_right.bind (run row27654Orientation.signs 25 0xa095a0b4b0848493b0738073905398714371b0715071a45153418721215097409540914097307310b1755074547140717341) = box27654_5_gram39_run0 :=
  box27654_5_gram39_run0_eq

def box27654_5_gram39 : Tree 12 := .close 25 0xa095a0b4b0848493b0738073905398714371b0715071a45153418721215097409540914097307310b1755074547140717341
private theorem box27654_5_gram39_checked : box27654_5_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram39_run (by decide +kernel)

def box27654_5_gram37 : Tree 12 := .split 4 0x7341534143505071 1 7 (-85364008717609) box27654_5_gram38 box27654_5_gram39
private theorem box27654_5_gram37_checked : box27654_5_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram37_run box27654_5_gram37_left_eq box27654_5_gram37_right_eq box27654_5_gram38_checked box27654_5_gram39_checked

def box27654_5_gram35 : Tree 12 := .split 4 0x7341435054715071 0 7 (107763640522862) box27654_5_gram36 box27654_5_gram37
private theorem box27654_5_gram35_checked : box27654_5_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram35_run box27654_5_gram35_left_eq box27654_5_gram35_right_eq box27654_5_gram36_checked box27654_5_gram37_checked

def box27654_5_gram31 : Tree 12 := .split 3 0xb28787212170 1 7 (-90470197523757) box27654_5_gram32 box27654_5_gram35
private theorem box27654_5_gram31_checked : box27654_5_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram31_run box27654_5_gram31_left_eq box27654_5_gram31_right_eq box27654_5_gram32_checked box27654_5_gram35_checked

def box27654_5_gram25 : Tree 12 := .split 0 0x0 0 7 (101984766519495) box27654_5_gram26 box27654_5_gram31
private theorem box27654_5_gram25_checked : box27654_5_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram25_run box27654_5_gram25_left_eq box27654_5_gram25_right_eq box27654_5_gram26_checked box27654_5_gram31_checked

private def box27654_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram24_right.bind (run row27654Orientation.signs 2 0xb1747351))).map Grid.toRows)
private def box27654_5_gram40_run0 : Option (Grid 12) := box27654_5_gram40_run0Rows.map Grid.ofRows
private theorem box27654_5_gram40_run0_eq : (box27654_5_gram24_right.bind (run row27654Orientation.signs 2 0xb1747351)) = box27654_5_gram40_run0 := by decide +kernel

private theorem box27654_5_gram40_run : box27654_5_gram24_right.bind (run row27654Orientation.signs 2 0xb1747351) = box27654_5_gram40_run0 :=
  box27654_5_gram40_run0_eq

private def box27654_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram40_run0 0 0 0 7 (101984766519495) false).map Grid.toRows)
private def box27654_5_gram40_left : Option (Grid 12) := box27654_5_gram40_leftRows.map Grid.ofRows
private theorem box27654_5_gram40_left_eq : splitChild? row27654Orientation.signs box27654_5_gram40_run0 0 0 0 7 (101984766519495) false = box27654_5_gram40_left := by decide +kernel

private def box27654_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram40_run0 0 0 0 7 (101984766519495) true).map Grid.toRows)
private def box27654_5_gram40_right : Option (Grid 12) := box27654_5_gram40_rightRows.map Grid.ofRows
private theorem box27654_5_gram40_right_eq : splitChild? row27654Orientation.signs box27654_5_gram40_run0 0 0 0 7 (101984766519495) true = box27654_5_gram40_right := by decide +kernel

private def box27654_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram40_left.bind (run row27654Orientation.signs 20 0xb094b983b372b2819870b170b940974021308720b974b074b0738073407132709730873087207310))).map Grid.toRows)
private def box27654_5_gram41_run0 : Option (Grid 12) := box27654_5_gram41_run0Rows.map Grid.ofRows
private theorem box27654_5_gram41_run0_eq : (box27654_5_gram40_left.bind (run row27654Orientation.signs 20 0xb094b983b372b2819870b170b940974021308720b974b074b0738073407132709730873087207310)) = box27654_5_gram41_run0 := by decide +kernel

private theorem box27654_5_gram41_run : box27654_5_gram40_left.bind (run row27654Orientation.signs 20 0xb094b983b372b2819870b170b940974021308720b974b074b0738073407132709730873087207310) = box27654_5_gram41_run0 :=
  box27654_5_gram41_run0_eq

def box27654_5_gram41 : Tree 12 := .close 20 0xb094b983b372b2819870b170b940974021308720b974b074b0738073407132709730873087207310
private theorem box27654_5_gram41_checked : box27654_5_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram41_run (by decide +kernel)

private theorem box27654_5_gram42_run : box27654_5_gram40_right.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram40_right :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram40_right

private def box27654_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram40_right 0 0 1 7 (-70045442299165) false).map Grid.toRows)
private def box27654_5_gram42_left : Option (Grid 12) := box27654_5_gram42_leftRows.map Grid.ofRows
private theorem box27654_5_gram42_left_eq : splitChild? row27654Orientation.signs box27654_5_gram40_right 0 0 1 7 (-70045442299165) false = box27654_5_gram42_left := by decide +kernel

private def box27654_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram40_right 0 0 1 7 (-70045442299165) true).map Grid.toRows)
private def box27654_5_gram42_right : Option (Grid 12) := box27654_5_gram42_rightRows.map Grid.ofRows
private theorem box27654_5_gram42_right_eq : splitChild? row27654Orientation.signs box27654_5_gram40_right 0 0 1 7 (-70045442299165) true = box27654_5_gram42_right := by decide +kernel

private def box27654_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram42_left.bind (run row27654Orientation.signs 29 0xa095a0b4b094b974b983b073b372a052b281987187213270b1702170974095407310217450719741734142709140431042b7b287507454714071))).map Grid.toRows)
private def box27654_5_gram43_run0 : Option (Grid 12) := box27654_5_gram43_run0Rows.map Grid.ofRows
private theorem box27654_5_gram43_run0_eq : (box27654_5_gram42_left.bind (run row27654Orientation.signs 29 0xa095a0b4b094b974b983b073b372a052b281987187213270b1702170974095407310217450719741734142709140431042b7b287507454714071)) = box27654_5_gram43_run0 := by decide +kernel

private theorem box27654_5_gram43_run : box27654_5_gram42_left.bind (run row27654Orientation.signs 29 0xa095a0b4b094b974b983b073b372a052b281987187213270b1702170974095407310217450719741734142709140431042b7b287507454714071) = box27654_5_gram43_run0 :=
  box27654_5_gram43_run0_eq

def box27654_5_gram43 : Tree 12 := .close 29 0xa095a0b4b094b974b983b073b372a052b281987187213270b1702170974095407310217450719741734142709140431042b7b287507454714071
private theorem box27654_5_gram43_checked : box27654_5_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram43_run (by decide +kernel)

private def box27654_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram42_right.bind (run row27654Orientation.signs 20 0x80b48493b07380739871437187212170435021509740914097307310b07450745471507140717351))).map Grid.toRows)
private def box27654_5_gram44_run0 : Option (Grid 12) := box27654_5_gram44_run0Rows.map Grid.ofRows
private theorem box27654_5_gram44_run0_eq : (box27654_5_gram42_right.bind (run row27654Orientation.signs 20 0x80b48493b07380739871437187212170435021509740914097307310b07450745471507140717351)) = box27654_5_gram44_run0 := by decide +kernel

private theorem box27654_5_gram44_run : box27654_5_gram42_right.bind (run row27654Orientation.signs 20 0x80b48493b07380739871437187212170435021509740914097307310b07450745471507140717351) = box27654_5_gram44_run0 :=
  box27654_5_gram44_run0_eq

def box27654_5_gram44 : Tree 12 := .close 20 0x80b48493b07380739871437187212170435021509740914097307310b07450745471507140717351
private theorem box27654_5_gram44_checked : box27654_5_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram44_run (by decide +kernel)

def box27654_5_gram42 : Tree 12 := .split 0 0x0 1 7 (-70045442299165) box27654_5_gram43 box27654_5_gram44
private theorem box27654_5_gram42_checked : box27654_5_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram42_run box27654_5_gram42_left_eq box27654_5_gram42_right_eq box27654_5_gram43_checked box27654_5_gram44_checked

def box27654_5_gram40 : Tree 12 := .split 2 0xb1747351 0 7 (101984766519495) box27654_5_gram41 box27654_5_gram42
private theorem box27654_5_gram40_checked : box27654_5_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram40_run box27654_5_gram40_left_eq box27654_5_gram40_right_eq box27654_5_gram41_checked box27654_5_gram42_checked

def box27654_5_gram24 : Tree 12 := .split 0 0x0 1 7 (-80257819911461) box27654_5_gram25 box27654_5_gram40
private theorem box27654_5_gram24_checked : box27654_5_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram24_run box27654_5_gram24_left_eq box27654_5_gram24_right_eq box27654_5_gram25_checked box27654_5_gram40_checked

def box27654_5_gram20 : Tree 12 := .split 0 0x0 0 7 (90427018512760) box27654_5_gram21 box27654_5_gram24
private theorem box27654_5_gram20_checked : box27654_5_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram20_run box27654_5_gram20_left_eq box27654_5_gram20_right_eq box27654_5_gram21_checked box27654_5_gram24_checked

private def box27654_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram19_right.bind (run row27654Orientation.signs 2 0x71545471))).map Grid.toRows)
private def box27654_5_gram45_run0 : Option (Grid 12) := box27654_5_gram45_run0Rows.map Grid.ofRows
private theorem box27654_5_gram45_run0_eq : (box27654_5_gram19_right.bind (run row27654Orientation.signs 2 0x71545471)) = box27654_5_gram45_run0 := by decide +kernel

private theorem box27654_5_gram45_run : box27654_5_gram19_right.bind (run row27654Orientation.signs 2 0x71545471) = box27654_5_gram45_run0 :=
  box27654_5_gram45_run0_eq

def box27654_5_gram45 : Tree 12 := .close 2 0x71545471
private theorem box27654_5_gram45_checked : box27654_5_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram45_run (by decide +kernel)

def box27654_5_gram19 : Tree 12 := .split 0 0x0 1 7 (-59833064686869) box27654_5_gram20 box27654_5_gram45
private theorem box27654_5_gram19_checked : box27654_5_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram19_run box27654_5_gram19_left_eq box27654_5_gram19_right_eq box27654_5_gram20_checked box27654_5_gram45_checked

def box27654_5_gram17 : Tree 12 := .split 2 0x95415471 0 7 (67311522499290) box27654_5_gram18 box27654_5_gram19
private theorem box27654_5_gram17_checked : box27654_5_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram17_run box27654_5_gram17_left_eq box27654_5_gram17_right_eq box27654_5_gram18_checked box27654_5_gram19_checked

def box27654_5_gram1 : Tree 12 := .split 1 0x8072 1 7 (-100682575136052) box27654_5_gram2 box27654_5_gram17
theorem box27654_5_gram1_checked : box27654_5_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram1_run box27654_5_gram1_left_eq box27654_5_gram1_right_eq box27654_5_gram2_checked box27654_5_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

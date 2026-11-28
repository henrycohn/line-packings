module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box06.Bounds

/-! # Gram checks for row 27654 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_6_gram2_run : box27654_6_gram1_left.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram1_left :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram1_left

private def box27654_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram1_left 0 0 0 7 (68803698755954) false).map Grid.toRows)
private def box27654_6_gram2_left : Option (Grid 12) := box27654_6_gram2_leftRows.map Grid.ofRows
private theorem box27654_6_gram2_left_eq : splitChild? row27654Orientation.signs box27654_6_gram1_left 0 0 0 7 (68803698755954) false = box27654_6_gram2_left := by decide +kernel

private def box27654_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram1_left 0 0 0 7 (68803698755954) true).map Grid.toRows)
private def box27654_6_gram2_right : Option (Grid 12) := box27654_6_gram2_rightRows.map Grid.ofRows
private theorem box27654_6_gram2_right_eq : splitChild? row27654Orientation.signs box27654_6_gram1_left 0 0 0 7 (68803698755954) true = box27654_6_gram2_right := by decide +kernel

private def box27654_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram2_left.bind (run row27654Orientation.signs 19 0x80418490847040b8b0747082b07280728790849098708720b287849380728790987097408720))).map Grid.toRows)
private def box27654_6_gram3_run0 : Option (Grid 12) := box27654_6_gram3_run0Rows.map Grid.ofRows
private theorem box27654_6_gram3_run0_eq : (box27654_6_gram2_left.bind (run row27654Orientation.signs 19 0x80418490847040b8b0747082b07280728790849098708720b287849380728790987097408720)) = box27654_6_gram3_run0 := by decide +kernel

private theorem box27654_6_gram3_run : box27654_6_gram2_left.bind (run row27654Orientation.signs 19 0x80418490847040b8b0747082b07280728790849098708720b287849380728790987097408720) = box27654_6_gram3_run0 :=
  box27654_6_gram3_run0_eq

def box27654_6_gram3 : Tree 12 := .close 19 0x80418490847040b8b0747082b07280728790849098708720b287849380728790987097408720
private theorem box27654_6_gram3_checked : box27654_6_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram3_run (by decide +kernel)

private theorem box27654_6_gram4_run : box27654_6_gram2_right.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram2_right :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram2_right

private def box27654_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram2_right 0 0 1 7 (-140466102525514) false).map Grid.toRows)
private def box27654_6_gram4_left : Option (Grid 12) := box27654_6_gram4_leftRows.map Grid.ofRows
private theorem box27654_6_gram4_left_eq : splitChild? row27654Orientation.signs box27654_6_gram2_right 0 0 1 7 (-140466102525514) false = box27654_6_gram4_left := by decide +kernel

private def box27654_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram2_right 0 0 1 7 (-140466102525514) true).map Grid.toRows)
private def box27654_6_gram4_right : Option (Grid 12) := box27654_6_gram4_rightRows.map Grid.ofRows
private theorem box27654_6_gram4_right_eq : splitChild? row27654Orientation.signs box27654_6_gram2_right 0 0 1 7 (-140466102525514) true = box27654_6_gram4_right := by decide +kernel

private def box27654_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_6_gram5_run0 : Option (Grid 12) := box27654_6_gram5_run0Rows.map Grid.ofRows
private theorem box27654_6_gram5_run0_eq : (box27654_6_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_6_gram5_run0 := by decide +kernel

private theorem box27654_6_gram5_run : box27654_6_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_6_gram5_run0 :=
  box27654_6_gram5_run0_eq

def box27654_6_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_6_gram5_checked : box27654_6_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram5_run (by decide +kernel)

private def box27654_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_6_gram6_run0 : Option (Grid 12) := box27654_6_gram6_run0Rows.map Grid.ofRows
private theorem box27654_6_gram6_run0_eq : (box27654_6_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_6_gram6_run0 := by decide +kernel

private theorem box27654_6_gram6_run : box27654_6_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_6_gram6_run0 :=
  box27654_6_gram6_run0_eq

private def box27654_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram6_run0 0 0 0 7 (91681040534573) false).map Grid.toRows)
private def box27654_6_gram6_left : Option (Grid 12) := box27654_6_gram6_leftRows.map Grid.ofRows
private theorem box27654_6_gram6_left_eq : splitChild? row27654Orientation.signs box27654_6_gram6_run0 0 0 0 7 (91681040534573) false = box27654_6_gram6_left := by decide +kernel

private def box27654_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram6_run0 0 0 0 7 (91681040534573) true).map Grid.toRows)
private def box27654_6_gram6_right : Option (Grid 12) := box27654_6_gram6_rightRows.map Grid.ofRows
private theorem box27654_6_gram6_right_eq : splitChild? row27654Orientation.signs box27654_6_gram6_run0 0 0 0 7 (91681040534573) true = box27654_6_gram6_right := by decide +kernel

private def box27654_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram6_left.bind (run row27654Orientation.signs 4 0x8072872150212170))).map Grid.toRows)
private def box27654_6_gram7_run0 : Option (Grid 12) := box27654_6_gram7_run0Rows.map Grid.ofRows
private theorem box27654_6_gram7_run0_eq : (box27654_6_gram6_left.bind (run row27654Orientation.signs 4 0x8072872150212170)) = box27654_6_gram7_run0 := by decide +kernel

private theorem box27654_6_gram7_run : box27654_6_gram6_left.bind (run row27654Orientation.signs 4 0x8072872150212170) = box27654_6_gram7_run0 :=
  box27654_6_gram7_run0_eq

private def box27654_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram7_run0 0 0 1 7 (-120399103452258) false).map Grid.toRows)
private def box27654_6_gram7_left : Option (Grid 12) := box27654_6_gram7_leftRows.map Grid.ofRows
private theorem box27654_6_gram7_left_eq : splitChild? row27654Orientation.signs box27654_6_gram7_run0 0 0 1 7 (-120399103452258) false = box27654_6_gram7_left := by decide +kernel

private def box27654_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram7_run0 0 0 1 7 (-120399103452258) true).map Grid.toRows)
private def box27654_6_gram7_right : Option (Grid 12) := box27654_6_gram7_rightRows.map Grid.ofRows
private theorem box27654_6_gram7_right_eq : splitChild? row27654Orientation.signs box27654_6_gram7_run0 0 0 1 7 (-120399103452258) true = box27654_6_gram7_right := by decide +kernel

private def box27654_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram7_left.bind (run row27654Orientation.signs 24 0x8254845285718721849085b742b721b7b287b17584938072b54242518790987043509740b28754715071974187212170))).map Grid.toRows)
private def box27654_6_gram8_run0 : Option (Grid 12) := box27654_6_gram8_run0Rows.map Grid.ofRows
private theorem box27654_6_gram8_run0_eq : (box27654_6_gram7_left.bind (run row27654Orientation.signs 24 0x8254845285718721849085b742b721b7b287b17584938072b54242518790987043509740b28754715071974187212170)) = box27654_6_gram8_run0 := by decide +kernel

private theorem box27654_6_gram8_run : box27654_6_gram7_left.bind (run row27654Orientation.signs 24 0x8254845285718721849085b742b721b7b287b17584938072b54242518790987043509740b28754715071974187212170) = box27654_6_gram8_run0 :=
  box27654_6_gram8_run0_eq

def box27654_6_gram8 : Tree 12 := .close 24 0x8254845285718721849085b742b721b7b287b17584938072b54242518790987043509740b28754715071974187212170
private theorem box27654_6_gram8_checked : box27654_6_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram8_run (by decide +kernel)

private def box27654_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram7_right.bind (run row27654Orientation.signs 32 0xb0728072b07150218790987021b7b287b1758072879098708721879085909870b540854021b7b287b1758593b0728072b07187215021879084909870b540954021b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287909870b540b2878493b0728072b0718790b287b1758072879098704350974054719741))).map Grid.toRows)
private def box27654_6_gram9_run0 : Option (Grid 12) := box27654_6_gram9_run0Rows.map Grid.ofRows
private theorem box27654_6_gram9_run0_eq : (box27654_6_gram7_right.bind (run row27654Orientation.signs 32 0xb0728072b07150218790987021b7b287b1758072879098708721879085909870b540854021b7b287b1758593b0728072b07187215021879084909870b540954021b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287909870b540b2878493b0728072b0718790b287b1758072879098704350974054719741)) = box27654_6_gram9_run0 := by decide +kernel

private def box27654_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram9_run0.bind (run row27654Orientation.signs 32 0xb0728072b07150218790987021b7b287b1758072879098708721879085909870b540854021b7b287b1758593b0728072b07187215021879084909870b540954021b7b287))).map Grid.toRows)
private def box27654_6_gram9_run32 : Option (Grid 12) := box27654_6_gram9_run32Rows.map Grid.ofRows
private theorem box27654_6_gram9_run32_eq : (box27654_6_gram9_run0.bind (run row27654Orientation.signs 32 0xb0728072b07150218790987021b7b287b1758072879098708721879085909870b540854021b7b287b1758593b0728072b07187215021879084909870b540954021b7b287)) = box27654_6_gram9_run32 := by decide +kernel

private def box27654_6_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram9_run32.bind (run row27654Orientation.signs 2 0xb0728072))).map Grid.toRows)
private def box27654_6_gram9_run64 : Option (Grid 12) := box27654_6_gram9_run64Rows.map Grid.ofRows
private theorem box27654_6_gram9_run64_eq : (box27654_6_gram9_run32.bind (run row27654Orientation.signs 2 0xb0728072)) = box27654_6_gram9_run64 := by decide +kernel

private theorem box27654_6_gram9_run : box27654_6_gram7_right.bind (run row27654Orientation.signs 66 0xb0728072b07150218790987021b7b287b1758072879098708721879085909870b540854021b7b287b1758593b0728072b07187215021879084909870b540954021b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287909870b540b2878493b0728072b0718790b287b1758072879098704350974054719741) = box27654_6_gram9_run64 :=
  run_from_eq row27654Orientation.signs 32 34 0xb0728072b07150218790987021b7b287b1758072879098708721879085909870b540854021b7b287b1758593b0728072b07187215021879084909870b540954021b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287909870b540b2878493b0728072b0718790b287b1758072879098704350974054719741 box27654_6_gram9_run0_eq (run_from_eq row27654Orientation.signs 32 2 0xb0728072b07150218790987021b7b287b1758072879098708721879085909870b540854021b7b287b1758593b0728072b07187215021879084909870b540954021b7b287 box27654_6_gram9_run32_eq (box27654_6_gram9_run64_eq))

private def box27654_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram9_run64 0 0 0 7 (80242369645263) false).map Grid.toRows)
private def box27654_6_gram9_left : Option (Grid 12) := box27654_6_gram9_leftRows.map Grid.ofRows
private theorem box27654_6_gram9_left_eq : splitChild? row27654Orientation.signs box27654_6_gram9_run64 0 0 0 7 (80242369645263) false = box27654_6_gram9_left := by decide +kernel

private def box27654_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram9_run64 0 0 0 7 (80242369645263) true).map Grid.toRows)
private def box27654_6_gram9_right : Option (Grid 12) := box27654_6_gram9_rightRows.map Grid.ofRows
private theorem box27654_6_gram9_right_eq : splitChild? row27654Orientation.signs box27654_6_gram9_run64 0 0 0 7 (80242369645263) true = box27654_6_gram9_right := by decide +kernel

private def box27654_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram9_left.bind (run row27654Orientation.signs 19 0x8754548187518451854184b0849098709740872085b7b07280724071879098709740b5408720))).map Grid.toRows)
private def box27654_6_gram10_run0 : Option (Grid 12) := box27654_6_gram10_run0Rows.map Grid.ofRows
private theorem box27654_6_gram10_run0_eq : (box27654_6_gram9_left.bind (run row27654Orientation.signs 19 0x8754548187518451854184b0849098709740872085b7b07280724071879098709740b5408720)) = box27654_6_gram10_run0 := by decide +kernel

private theorem box27654_6_gram10_run : box27654_6_gram9_left.bind (run row27654Orientation.signs 19 0x8754548187518451854184b0849098709740872085b7b07280724071879098709740b5408720) = box27654_6_gram10_run0 :=
  box27654_6_gram10_run0_eq

def box27654_6_gram10 : Tree 12 := .close 19 0x8754548187518451854184b0849098709740872085b7b07280724071879098709740b5408720
private theorem box27654_6_gram10_checked : box27654_6_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram10_run (by decide +kernel)

private def box27654_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram9_right.bind (run row27654Orientation.signs 19 0x80b7b084b0718475b17585718490987085b7872187909870b54021b7b175b07150719740b540))).map Grid.toRows)
private def box27654_6_gram11_run0 : Option (Grid 12) := box27654_6_gram11_run0Rows.map Grid.ofRows
private theorem box27654_6_gram11_run0_eq : (box27654_6_gram9_right.bind (run row27654Orientation.signs 19 0x80b7b084b0718475b17585718490987085b7872187909870b54021b7b175b07150719740b540)) = box27654_6_gram11_run0 := by decide +kernel

private theorem box27654_6_gram11_run : box27654_6_gram9_right.bind (run row27654Orientation.signs 19 0x80b7b084b0718475b17585718490987085b7872187909870b54021b7b175b07150719740b540) = box27654_6_gram11_run0 :=
  box27654_6_gram11_run0_eq

def box27654_6_gram11 : Tree 12 := .close 19 0x80b7b084b0718475b17585718490987085b7872187909870b54021b7b175b07150719740b540
private theorem box27654_6_gram11_checked : box27654_6_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram11_run (by decide +kernel)

def box27654_6_gram9 : Tree 12 := .split 66 0xb0728072b07150218790987021b7b287b1758072879098708721879085909870b540854021b7b287b1758593b0728072b07187215021879084909870b540954021b7b287b175b0728072b0718721502187909870b54021b7b287b175b072807287909870b540b2878493b0728072b0718790b287b1758072879098704350974054719741 0 7 (80242369645263) box27654_6_gram10 box27654_6_gram11
private theorem box27654_6_gram9_checked : box27654_6_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram9_run box27654_6_gram9_left_eq box27654_6_gram9_right_eq box27654_6_gram10_checked box27654_6_gram11_checked

def box27654_6_gram7 : Tree 12 := .split 4 0x8072872150212170 1 7 (-120399103452258) box27654_6_gram8 box27654_6_gram9
private theorem box27654_6_gram7_checked : box27654_6_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram7_run box27654_6_gram7_left_eq box27654_6_gram7_right_eq box27654_6_gram8_checked box27654_6_gram9_checked

private def box27654_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram6_right.bind (run row27654Orientation.signs 1 0x2170))).map Grid.toRows)
private def box27654_6_gram12_run0 : Option (Grid 12) := box27654_6_gram12_run0Rows.map Grid.ofRows
private theorem box27654_6_gram12_run0_eq : (box27654_6_gram6_right.bind (run row27654Orientation.signs 1 0x2170)) = box27654_6_gram12_run0 := by decide +kernel

private theorem box27654_6_gram12_run : box27654_6_gram6_right.bind (run row27654Orientation.signs 1 0x2170) = box27654_6_gram12_run0 :=
  box27654_6_gram12_run0_eq

private def box27654_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram12_run0 0 0 1 7 (-120399103452258) false).map Grid.toRows)
private def box27654_6_gram12_left : Option (Grid 12) := box27654_6_gram12_leftRows.map Grid.ofRows
private theorem box27654_6_gram12_left_eq : splitChild? row27654Orientation.signs box27654_6_gram12_run0 0 0 1 7 (-120399103452258) false = box27654_6_gram12_left := by decide +kernel

private def box27654_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram12_run0 0 0 1 7 (-120399103452258) true).map Grid.toRows)
private def box27654_6_gram12_right : Option (Grid 12) := box27654_6_gram12_rightRows.map Grid.ofRows
private theorem box27654_6_gram12_right_eq : splitChild? row27654Orientation.signs box27654_6_gram12_run0 0 0 1 7 (-120399103452258) true = box27654_6_gram12_right := by decide +kernel

private def box27654_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram12_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_6_gram13_run0 : Option (Grid 12) := box27654_6_gram13_run0Rows.map Grid.ofRows
private theorem box27654_6_gram13_run0_eq : (box27654_6_gram12_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_6_gram13_run0 := by decide +kernel

private theorem box27654_6_gram13_run : box27654_6_gram12_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_6_gram13_run0 :=
  box27654_6_gram13_run0_eq

def box27654_6_gram13 : Tree 12 := .close 1 0x7210
private theorem box27654_6_gram13_checked : box27654_6_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram13_run (by decide +kernel)

private def box27654_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram12_right.bind (run row27654Orientation.signs 11 0xb352b287872132709753734153414350954054715071))).map Grid.toRows)
private def box27654_6_gram14_run0 : Option (Grid 12) := box27654_6_gram14_run0Rows.map Grid.ofRows
private theorem box27654_6_gram14_run0_eq : (box27654_6_gram12_right.bind (run row27654Orientation.signs 11 0xb352b287872132709753734153414350954054715071)) = box27654_6_gram14_run0 := by decide +kernel

private theorem box27654_6_gram14_run : box27654_6_gram12_right.bind (run row27654Orientation.signs 11 0xb352b287872132709753734153414350954054715071) = box27654_6_gram14_run0 :=
  box27654_6_gram14_run0_eq

private def box27654_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram14_run0 0 0 0 7 (103119711423883) false).map Grid.toRows)
private def box27654_6_gram14_left : Option (Grid 12) := box27654_6_gram14_leftRows.map Grid.ofRows
private theorem box27654_6_gram14_left_eq : splitChild? row27654Orientation.signs box27654_6_gram14_run0 0 0 0 7 (103119711423883) false = box27654_6_gram14_left := by decide +kernel

private def box27654_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram14_run0 0 0 0 7 (103119711423883) true).map Grid.toRows)
private def box27654_6_gram14_right : Option (Grid 12) := box27654_6_gram14_rightRows.map Grid.ofRows
private theorem box27654_6_gram14_right_eq : splitChild? row27654Orientation.signs box27654_6_gram14_run0 0 0 0 7 (103119711423883) true = box27654_6_gram14_right := by decide +kernel

private def box27654_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram14_left.bind (run row27654Orientation.signs 12 0x9870a097b175b974b0728072b53287213270217097407310))).map Grid.toRows)
private def box27654_6_gram15_run0 : Option (Grid 12) := box27654_6_gram15_run0Rows.map Grid.ofRows
private theorem box27654_6_gram15_run0_eq : (box27654_6_gram14_left.bind (run row27654Orientation.signs 12 0x9870a097b175b974b0728072b53287213270217097407310)) = box27654_6_gram15_run0 := by decide +kernel

private theorem box27654_6_gram15_run : box27654_6_gram14_left.bind (run row27654Orientation.signs 12 0x9870a097b175b974b0728072b53287213270217097407310) = box27654_6_gram15_run0 :=
  box27654_6_gram15_run0_eq

private def box27654_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram15_run0 0 0 1 7 (-110365603915630) false).map Grid.toRows)
private def box27654_6_gram15_left : Option (Grid 12) := box27654_6_gram15_leftRows.map Grid.ofRows
private theorem box27654_6_gram15_left_eq : splitChild? row27654Orientation.signs box27654_6_gram15_run0 0 0 1 7 (-110365603915630) false = box27654_6_gram15_left := by decide +kernel

private def box27654_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram15_run0 0 0 1 7 (-110365603915630) true).map Grid.toRows)
private def box27654_6_gram15_right : Option (Grid 12) := box27654_6_gram15_rightRows.map Grid.ofRows
private theorem box27654_6_gram15_right_eq : splitChild? row27654Orientation.signs box27654_6_gram15_run0 0 0 1 7 (-110365603915630) true = box27654_6_gram15_right := by decide +kernel

private def box27654_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram15_left.bind (run row27654Orientation.signs 15 0x8541845085b7879384938432547143714251b54173418721b17021707310))).map Grid.toRows)
private def box27654_6_gram16_run0 : Option (Grid 12) := box27654_6_gram16_run0Rows.map Grid.ofRows
private theorem box27654_6_gram16_run0_eq : (box27654_6_gram15_left.bind (run row27654Orientation.signs 15 0x8541845085b7879384938432547143714251b54173418721b17021707310)) = box27654_6_gram16_run0 := by decide +kernel

private theorem box27654_6_gram16_run : box27654_6_gram15_left.bind (run row27654Orientation.signs 15 0x8541845085b7879384938432547143714251b54173418721b17021707310) = box27654_6_gram16_run0 :=
  box27654_6_gram16_run0_eq

def box27654_6_gram16 : Tree 12 := .close 15 0x8541845085b7879384938432547143714251b54173418721b17021707310
private theorem box27654_6_gram16_checked : box27654_6_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram16_run (by decide +kernel)

private def box27654_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram15_right.bind (run row27654Orientation.signs 32 0xb0a4b094a094b9839053b352b281a45198b0b2703270b1707350a150b940b5409540b0a950a9a095b175b9839053b352b532b0715341504132709540b1755471437150717341))).map Grid.toRows)
private def box27654_6_gram17_run0 : Option (Grid 12) := box27654_6_gram17_run0Rows.map Grid.ofRows
private theorem box27654_6_gram17_run0_eq : (box27654_6_gram15_right.bind (run row27654Orientation.signs 32 0xb0a4b094a094b9839053b352b281a45198b0b2703270b1707350a150b940b5409540b0a950a9a095b175b9839053b352b532b0715341504132709540b1755471437150717341)) = box27654_6_gram17_run0 := by decide +kernel

private def box27654_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram17_run0.bind (run row27654Orientation.signs 3 0xb0a4b094a094))).map Grid.toRows)
private def box27654_6_gram17_run32 : Option (Grid 12) := box27654_6_gram17_run32Rows.map Grid.ofRows
private theorem box27654_6_gram17_run32_eq : (box27654_6_gram17_run0.bind (run row27654Orientation.signs 3 0xb0a4b094a094)) = box27654_6_gram17_run32 := by decide +kernel

private theorem box27654_6_gram17_run : box27654_6_gram15_right.bind (run row27654Orientation.signs 35 0xb0a4b094a094b9839053b352b281a45198b0b2703270b1707350a150b940b5409540b0a950a9a095b175b9839053b352b532b0715341504132709540b1755471437150717341) = box27654_6_gram17_run32 :=
  run_from_eq row27654Orientation.signs 32 3 0xb0a4b094a094b9839053b352b281a45198b0b2703270b1707350a150b940b5409540b0a950a9a095b175b9839053b352b532b0715341504132709540b1755471437150717341 box27654_6_gram17_run0_eq (box27654_6_gram17_run32_eq)

def box27654_6_gram17 : Tree 12 := .close 35 0xb0a4b094a094b9839053b352b281a45198b0b2703270b1707350a150b940b5409540b0a950a9a095b175b9839053b352b532b0715341504132709540b1755471437150717341
private theorem box27654_6_gram17_checked : box27654_6_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram17_run (by decide +kernel)

def box27654_6_gram15 : Tree 12 := .split 12 0x9870a097b175b974b0728072b53287213270217097407310 1 7 (-110365603915630) box27654_6_gram16 box27654_6_gram17
private theorem box27654_6_gram15_checked : box27654_6_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram15_run box27654_6_gram15_left_eq box27654_6_gram15_right_eq box27654_6_gram16_checked box27654_6_gram17_checked

private def box27654_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram14_right.bind (run row27654Orientation.signs 32 0x82b7b2818741b17584939852b532847132708450954085ba9253a8b2b532b28173415341b321b287b1755273b5328532843280324371507187213270b17021707310))).map Grid.toRows)
private def box27654_6_gram18_run0 : Option (Grid 12) := box27654_6_gram18_run0Rows.map Grid.ofRows
private theorem box27654_6_gram18_run0_eq : (box27654_6_gram14_right.bind (run row27654Orientation.signs 32 0x82b7b2818741b17584939852b532847132708450954085ba9253a8b2b532b28173415341b321b287b1755273b5328532843280324371507187213270b17021707310)) = box27654_6_gram18_run0 := by decide +kernel

private def box27654_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram18_run0.bind (run row27654Orientation.signs 1 0x82b7))).map Grid.toRows)
private def box27654_6_gram18_run32 : Option (Grid 12) := box27654_6_gram18_run32Rows.map Grid.ofRows
private theorem box27654_6_gram18_run32_eq : (box27654_6_gram18_run0.bind (run row27654Orientation.signs 1 0x82b7)) = box27654_6_gram18_run32 := by decide +kernel

private theorem box27654_6_gram18_run : box27654_6_gram14_right.bind (run row27654Orientation.signs 33 0x82b7b2818741b17584939852b532847132708450954085ba9253a8b2b532b28173415341b321b287b1755273b5328532843280324371507187213270b17021707310) = box27654_6_gram18_run32 :=
  run_from_eq row27654Orientation.signs 32 1 0x82b7b2818741b17584939852b532847132708450954085ba9253a8b2b532b28173415341b321b287b1755273b5328532843280324371507187213270b17021707310 box27654_6_gram18_run0_eq (box27654_6_gram18_run32_eq)

def box27654_6_gram18 : Tree 12 := .close 33 0x82b7b2818741b17584939852b532847132708450954085ba9253a8b2b532b28173415341b321b287b1755273b5328532843280324371507187213270b17021707310
private theorem box27654_6_gram18_checked : box27654_6_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram18_run (by decide +kernel)

def box27654_6_gram14 : Tree 12 := .split 11 0xb352b287872132709753734153414350954054715071 0 7 (103119711423883) box27654_6_gram15 box27654_6_gram18
private theorem box27654_6_gram14_checked : box27654_6_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram14_run box27654_6_gram14_left_eq box27654_6_gram14_right_eq box27654_6_gram15_checked box27654_6_gram18_checked

def box27654_6_gram12 : Tree 12 := .split 1 0x2170 1 7 (-120399103452258) box27654_6_gram13 box27654_6_gram14
private theorem box27654_6_gram12_checked : box27654_6_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram12_run box27654_6_gram12_left_eq box27654_6_gram12_right_eq box27654_6_gram13_checked box27654_6_gram14_checked

def box27654_6_gram6 : Tree 12 := .split 2 0x95415471 0 7 (91681040534573) box27654_6_gram7 box27654_6_gram12
private theorem box27654_6_gram6_checked : box27654_6_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram6_run box27654_6_gram6_left_eq box27654_6_gram6_right_eq box27654_6_gram7_checked box27654_6_gram12_checked

def box27654_6_gram4 : Tree 12 := .split 0 0x0 1 7 (-140466102525514) box27654_6_gram5 box27654_6_gram6
private theorem box27654_6_gram4_checked : box27654_6_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram4_run box27654_6_gram4_left_eq box27654_6_gram4_right_eq box27654_6_gram5_checked box27654_6_gram6_checked

def box27654_6_gram2 : Tree 12 := .split 0 0x0 0 7 (68803698755954) box27654_6_gram3 box27654_6_gram4
theorem box27654_6_gram2_checked : box27654_6_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram2_run box27654_6_gram2_left_eq box27654_6_gram2_right_eq box27654_6_gram3_checked box27654_6_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

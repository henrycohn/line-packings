module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box07.Bounds

/-! # Gram checks for row 27654 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_7_gram2_run : box27654_7_gram1_left.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram1_left :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram1_left

private def box27654_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram1_left 0 0 0 7 (70118228610379) false).map Grid.toRows)
private def box27654_7_gram2_left : Option (Grid 12) := box27654_7_gram2_leftRows.map Grid.ofRows
private theorem box27654_7_gram2_left_eq : splitChild? row27654Orientation.signs box27654_7_gram1_left 0 0 0 7 (70118228610379) false = box27654_7_gram2_left := by decide +kernel

private def box27654_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram1_left 0 0 0 7 (70118228610379) true).map Grid.toRows)
private def box27654_7_gram2_right : Option (Grid 12) := box27654_7_gram2_rightRows.map Grid.ofRows
private theorem box27654_7_gram2_right_eq : splitChild? row27654Orientation.signs box27654_7_gram1_left 0 0 0 7 (70118228610379) true = box27654_7_gram2_right := by decide +kernel

private def box27654_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram2_left.bind (run row27654Orientation.signs 29 0x854184908190548098708470872085b750879174b5a270828072502187908490978098709740872085b7a2967082807287909870927097408720))).map Grid.toRows)
private def box27654_7_gram3_run0 : Option (Grid 12) := box27654_7_gram3_run0Rows.map Grid.ofRows
private theorem box27654_7_gram3_run0_eq : (box27654_7_gram2_left.bind (run row27654Orientation.signs 29 0x854184908190548098708470872085b750879174b5a270828072502187908490978098709740872085b7a2967082807287909870927097408720)) = box27654_7_gram3_run0 := by decide +kernel

private theorem box27654_7_gram3_run : box27654_7_gram2_left.bind (run row27654Orientation.signs 29 0x854184908190548098708470872085b750879174b5a270828072502187908490978098709740872085b7a2967082807287909870927097408720) = box27654_7_gram3_run0 :=
  box27654_7_gram3_run0_eq

def box27654_7_gram3 : Tree 12 := .close 29 0x854184908190548098708470872085b750879174b5a270828072502187908490978098709740872085b7a2967082807287909870927097408720
private theorem box27654_7_gram3_checked : box27654_7_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram3_run (by decide +kernel)

private theorem box27654_7_gram4_run : box27654_7_gram2_right.bind (run row27654Orientation.signs 0 0x0) = box27654_7_gram2_right :=
  run_from_zero row27654Orientation.signs 0 box27654_7_gram2_right

private def box27654_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram2_right 0 0 1 7 (-139355852808280) false).map Grid.toRows)
private def box27654_7_gram4_left : Option (Grid 12) := box27654_7_gram4_leftRows.map Grid.ofRows
private theorem box27654_7_gram4_left_eq : splitChild? row27654Orientation.signs box27654_7_gram2_right 0 0 1 7 (-139355852808280) false = box27654_7_gram4_left := by decide +kernel

private def box27654_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram2_right 0 0 1 7 (-139355852808280) true).map Grid.toRows)
private def box27654_7_gram4_right : Option (Grid 12) := box27654_7_gram4_rightRows.map Grid.ofRows
private theorem box27654_7_gram4_right_eq : splitChild? row27654Orientation.signs box27654_7_gram2_right 0 0 1 7 (-139355852808280) true = box27654_7_gram4_right := by decide +kernel

private def box27654_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_7_gram5_run0 : Option (Grid 12) := box27654_7_gram5_run0Rows.map Grid.ofRows
private theorem box27654_7_gram5_run0_eq : (box27654_7_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_7_gram5_run0 := by decide +kernel

private theorem box27654_7_gram5_run : box27654_7_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_7_gram5_run0 :=
  box27654_7_gram5_run0_eq

def box27654_7_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_7_gram5_checked : box27654_7_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram5_run (by decide +kernel)

private def box27654_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_7_gram6_run0 : Option (Grid 12) := box27654_7_gram6_run0Rows.map Grid.ofRows
private theorem box27654_7_gram6_run0_eq : (box27654_7_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_7_gram6_run0 := by decide +kernel

private theorem box27654_7_gram6_run : box27654_7_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_7_gram6_run0 :=
  box27654_7_gram6_run0_eq

private def box27654_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram6_run0 0 0 0 7 (92636851790662) false).map Grid.toRows)
private def box27654_7_gram6_left : Option (Grid 12) := box27654_7_gram6_leftRows.map Grid.ofRows
private theorem box27654_7_gram6_left_eq : splitChild? row27654Orientation.signs box27654_7_gram6_run0 0 0 0 7 (92636851790662) false = box27654_7_gram6_left := by decide +kernel

private def box27654_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram6_run0 0 0 0 7 (92636851790662) true).map Grid.toRows)
private def box27654_7_gram6_right : Option (Grid 12) := box27654_7_gram6_rightRows.map Grid.ofRows
private theorem box27654_7_gram6_right_eq : splitChild? row27654Orientation.signs box27654_7_gram6_run0 0 0 0 7 (92636851790662) true = box27654_7_gram6_right := by decide +kernel

private def box27654_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram6_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_7_gram7_run0 : Option (Grid 12) := box27654_7_gram7_run0Rows.map Grid.ofRows
private theorem box27654_7_gram7_run0_eq : (box27654_7_gram6_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_7_gram7_run0 := by decide +kernel

private theorem box27654_7_gram7_run : box27654_7_gram6_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_7_gram7_run0 :=
  box27654_7_gram7_run0_eq

private def box27654_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram7_run0 0 0 1 7 (-119654310919030) false).map Grid.toRows)
private def box27654_7_gram7_left : Option (Grid 12) := box27654_7_gram7_leftRows.map Grid.ofRows
private theorem box27654_7_gram7_left_eq : splitChild? row27654Orientation.signs box27654_7_gram7_run0 0 0 1 7 (-119654310919030) false = box27654_7_gram7_left := by decide +kernel

private def box27654_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram7_run0 0 0 1 7 (-119654310919030) true).map Grid.toRows)
private def box27654_7_gram7_right : Option (Grid 12) := box27654_7_gram7_rightRows.map Grid.ofRows
private theorem box27654_7_gram7_right_eq : splitChild? row27654Orientation.signs box27654_7_gram7_run0 0 0 1 7 (-119654310919030) true = box27654_7_gram7_right := by decide +kernel

private def box27654_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram7_left.bind (run row27654Orientation.signs 32 0x80b780b4b08480548053b072807284525341879084909870435085b7b287b0548493b0728072b54242515041879098704350974042b7b2878571547150719741872185212170))).map Grid.toRows)
private def box27654_7_gram8_run0 : Option (Grid 12) := box27654_7_gram8_run0Rows.map Grid.ofRows
private theorem box27654_7_gram8_run0_eq : (box27654_7_gram7_left.bind (run row27654Orientation.signs 32 0x80b780b4b08480548053b072807284525341879084909870435085b7b287b0548493b0728072b54242515041879098704350974042b7b2878571547150719741872185212170)) = box27654_7_gram8_run0 := by decide +kernel

private def box27654_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram8_run0.bind (run row27654Orientation.signs 3 0x80b780b4b084))).map Grid.toRows)
private def box27654_7_gram8_run32 : Option (Grid 12) := box27654_7_gram8_run32Rows.map Grid.ofRows
private theorem box27654_7_gram8_run32_eq : (box27654_7_gram8_run0.bind (run row27654Orientation.signs 3 0x80b780b4b084)) = box27654_7_gram8_run32 := by decide +kernel

private theorem box27654_7_gram8_run : box27654_7_gram7_left.bind (run row27654Orientation.signs 35 0x80b780b4b08480548053b072807284525341879084909870435085b7b287b0548493b0728072b54242515041879098704350974042b7b2878571547150719741872185212170) = box27654_7_gram8_run32 :=
  run_from_eq row27654Orientation.signs 32 3 0x80b780b4b08480548053b072807284525341879084909870435085b7b287b0548493b0728072b54242515041879098704350974042b7b2878571547150719741872185212170 box27654_7_gram8_run0_eq (box27654_7_gram8_run32_eq)

def box27654_7_gram8 : Tree 12 := .close 35 0x80b780b4b08480548053b072807284525341879084909870435085b7b287b0548493b0728072b54242515041879098704350974042b7b2878571547150719741872185212170
private theorem box27654_7_gram8_checked : box27654_7_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram8_run (by decide +kernel)

private def box27654_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram7_right.bind (run row27654Orientation.signs 7 0xb287872121b7b287b17554719741))).map Grid.toRows)
private def box27654_7_gram9_run0 : Option (Grid 12) := box27654_7_gram9_run0Rows.map Grid.ofRows
private theorem box27654_7_gram9_run0_eq : (box27654_7_gram7_right.bind (run row27654Orientation.signs 7 0xb287872121b7b287b17554719741)) = box27654_7_gram9_run0 := by decide +kernel

private theorem box27654_7_gram9_run : box27654_7_gram7_right.bind (run row27654Orientation.signs 7 0xb287872121b7b287b17554719741) = box27654_7_gram9_run0 :=
  box27654_7_gram9_run0_eq

private def box27654_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram9_run0 0 0 0 7 (81377540200520) false).map Grid.toRows)
private def box27654_7_gram9_left : Option (Grid 12) := box27654_7_gram9_leftRows.map Grid.ofRows
private theorem box27654_7_gram9_left_eq : splitChild? row27654Orientation.signs box27654_7_gram9_run0 0 0 0 7 (81377540200520) false = box27654_7_gram9_left := by decide +kernel

private def box27654_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram9_run0 0 0 0 7 (81377540200520) true).map Grid.toRows)
private def box27654_7_gram9_right : Option (Grid 12) := box27654_7_gram9_rightRows.map Grid.ofRows
private theorem box27654_7_gram9_right_eq : splitChild? row27654Orientation.signs box27654_7_gram9_run0 0 0 0 7 (81377540200520) true = box27654_7_gram9_right := by decide +kernel

private def box27654_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram9_left.bind (run row27654Orientation.signs 21 0x85418490845085b7807285418790849098709740b5408720b07280728471407150218790987021709740))).map Grid.toRows)
private def box27654_7_gram10_run0 : Option (Grid 12) := box27654_7_gram10_run0Rows.map Grid.ofRows
private theorem box27654_7_gram10_run0_eq : (box27654_7_gram9_left.bind (run row27654Orientation.signs 21 0x85418490845085b7807285418790849098709740b5408720b07280728471407150218790987021709740)) = box27654_7_gram10_run0 := by decide +kernel

private theorem box27654_7_gram10_run : box27654_7_gram9_left.bind (run row27654Orientation.signs 21 0x85418490845085b7807285418790849098709740b5408720b07280728471407150218790987021709740) = box27654_7_gram10_run0 :=
  box27654_7_gram10_run0_eq

def box27654_7_gram10 : Tree 12 := .close 21 0x85418490845085b7807285418790849098709740b5408720b07280728471407150218790987021709740
private theorem box27654_7_gram10_checked : box27654_7_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram10_run (by decide +kernel)

private def box27654_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram9_right.bind (run row27654Orientation.signs 3 0xb28787212170))).map Grid.toRows)
private def box27654_7_gram11_run0 : Option (Grid 12) := box27654_7_gram11_run0Rows.map Grid.ofRows
private theorem box27654_7_gram11_run0_eq : (box27654_7_gram9_right.bind (run row27654Orientation.signs 3 0xb28787212170)) = box27654_7_gram11_run0 := by decide +kernel

private theorem box27654_7_gram11_run : box27654_7_gram9_right.bind (run row27654Orientation.signs 3 0xb28787212170) = box27654_7_gram11_run0 :=
  box27654_7_gram11_run0_eq

private def box27654_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram11_run0 0 0 1 7 (-109803539974405) false).map Grid.toRows)
private def box27654_7_gram11_left : Option (Grid 12) := box27654_7_gram11_leftRows.map Grid.ofRows
private theorem box27654_7_gram11_left_eq : splitChild? row27654Orientation.signs box27654_7_gram11_run0 0 0 1 7 (-109803539974405) false = box27654_7_gram11_left := by decide +kernel

private def box27654_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram11_run0 0 0 1 7 (-109803539974405) true).map Grid.toRows)
private def box27654_7_gram11_right : Option (Grid 12) := box27654_7_gram11_rightRows.map Grid.ofRows
private theorem box27654_7_gram11_right_eq : splitChild? row27654Orientation.signs box27654_7_gram11_run0 0 0 1 7 (-109803539974405) true = box27654_7_gram11_right := by decide +kernel

private def box27654_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram11_left.bind (run row27654Orientation.signs 32 0x98539852958098509540854050a985b7a095a0948493925390538072a05284324371a451734153415041872187909870327043509740b540954042b7a175b0725471b0715071974121707310))).map Grid.toRows)
private def box27654_7_gram12_run0 : Option (Grid 12) := box27654_7_gram12_run0Rows.map Grid.ofRows
private theorem box27654_7_gram12_run0_eq : (box27654_7_gram11_left.bind (run row27654Orientation.signs 32 0x98539852958098509540854050a985b7a095a0948493925390538072a05284324371a451734153415041872187909870327043509740b540954042b7a175b0725471b0715071974121707310)) = box27654_7_gram12_run0 := by decide +kernel

private def box27654_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram12_run0.bind (run row27654Orientation.signs 6 0x985398529580985095408540))).map Grid.toRows)
private def box27654_7_gram12_run32 : Option (Grid 12) := box27654_7_gram12_run32Rows.map Grid.ofRows
private theorem box27654_7_gram12_run32_eq : (box27654_7_gram12_run0.bind (run row27654Orientation.signs 6 0x985398529580985095408540)) = box27654_7_gram12_run32 := by decide +kernel

private theorem box27654_7_gram12_run : box27654_7_gram11_left.bind (run row27654Orientation.signs 38 0x98539852958098509540854050a985b7a095a0948493925390538072a05284324371a451734153415041872187909870327043509740b540954042b7a175b0725471b0715071974121707310) = box27654_7_gram12_run32 :=
  run_from_eq row27654Orientation.signs 32 6 0x98539852958098509540854050a985b7a095a0948493925390538072a05284324371a451734153415041872187909870327043509740b540954042b7a175b0725471b0715071974121707310 box27654_7_gram12_run0_eq (box27654_7_gram12_run32_eq)

def box27654_7_gram12 : Tree 12 := .close 38 0x98539852958098509540854050a985b7a095a0948493925390538072a05284324371a451734153415041872187909870327043509740b540954042b7a175b0725471b0715071974121707310
private theorem box27654_7_gram12_checked : box27654_7_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram12_run (by decide +kernel)

private def box27654_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram11_right.bind (run row27654Orientation.signs 31 0x90545493958398539582985285415341958098708450435085b78593849380725341504187909870927043509740b54095405074b0725471b07150714071))).map Grid.toRows)
private def box27654_7_gram13_run0 : Option (Grid 12) := box27654_7_gram13_run0Rows.map Grid.ofRows
private theorem box27654_7_gram13_run0_eq : (box27654_7_gram11_right.bind (run row27654Orientation.signs 31 0x90545493958398539582985285415341958098708450435085b78593849380725341504187909870927043509740b54095405074b0725471b07150714071)) = box27654_7_gram13_run0 := by decide +kernel

private theorem box27654_7_gram13_run : box27654_7_gram11_right.bind (run row27654Orientation.signs 31 0x90545493958398539582985285415341958098708450435085b78593849380725341504187909870927043509740b54095405074b0725471b07150714071) = box27654_7_gram13_run0 :=
  box27654_7_gram13_run0_eq

def box27654_7_gram13 : Tree 12 := .close 31 0x90545493958398539582985285415341958098708450435085b78593849380725341504187909870927043509740b54095405074b0725471b07150714071
private theorem box27654_7_gram13_checked : box27654_7_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram13_run (by decide +kernel)

def box27654_7_gram11 : Tree 12 := .split 3 0xb28787212170 1 7 (-109803539974405) box27654_7_gram12 box27654_7_gram13
private theorem box27654_7_gram11_checked : box27654_7_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram11_run box27654_7_gram11_left_eq box27654_7_gram11_right_eq box27654_7_gram12_checked box27654_7_gram13_checked

def box27654_7_gram9 : Tree 12 := .split 7 0xb287872121b7b287b17554719741 0 7 (81377540200520) box27654_7_gram10 box27654_7_gram11
private theorem box27654_7_gram9_checked : box27654_7_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram9_run box27654_7_gram9_left_eq box27654_7_gram9_right_eq box27654_7_gram10_checked box27654_7_gram11_checked

def box27654_7_gram7 : Tree 12 := .split 1 0x8072 1 7 (-119654310919030) box27654_7_gram8 box27654_7_gram9
private theorem box27654_7_gram7_checked : box27654_7_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram7_run box27654_7_gram7_left_eq box27654_7_gram7_right_eq box27654_7_gram8_checked box27654_7_gram9_checked

private def box27654_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram6_right.bind (run row27654Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27654_7_gram14_run0 : Option (Grid 12) := box27654_7_gram14_run0Rows.map Grid.ofRows
private theorem box27654_7_gram14_run0_eq : (box27654_7_gram6_right.bind (run row27654Orientation.signs 1 0x7310)) = box27654_7_gram14_run0 := by decide +kernel

private theorem box27654_7_gram14_run : box27654_7_gram6_right.bind (run row27654Orientation.signs 1 0x7310) = box27654_7_gram14_run0 :=
  box27654_7_gram14_run0_eq

private def box27654_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram14_run0 0 0 1 7 (-119654310919030) false).map Grid.toRows)
private def box27654_7_gram14_left : Option (Grid 12) := box27654_7_gram14_leftRows.map Grid.ofRows
private theorem box27654_7_gram14_left_eq : splitChild? row27654Orientation.signs box27654_7_gram14_run0 0 0 1 7 (-119654310919030) false = box27654_7_gram14_left := by decide +kernel

private def box27654_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram14_run0 0 0 1 7 (-119654310919030) true).map Grid.toRows)
private def box27654_7_gram14_right : Option (Grid 12) := box27654_7_gram14_rightRows.map Grid.ofRows
private theorem box27654_7_gram14_right_eq : splitChild? row27654Orientation.signs box27654_7_gram14_run0 0 0 1 7 (-119654310919030) true = box27654_7_gram14_right := by decide +kernel

private def box27654_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram14_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_7_gram15_run0 : Option (Grid 12) := box27654_7_gram15_run0Rows.map Grid.ofRows
private theorem box27654_7_gram15_run0_eq : (box27654_7_gram14_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_7_gram15_run0 := by decide +kernel

private theorem box27654_7_gram15_run : box27654_7_gram14_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_7_gram15_run0 :=
  box27654_7_gram15_run0_eq

def box27654_7_gram15 : Tree 12 := .close 1 0x7210
private theorem box27654_7_gram15_checked : box27654_7_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram15_run (by decide +kernel)

private def box27654_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram14_right.bind (run row27654Orientation.signs 22 0xb175b532b287872121b7b175b352b532b287b352872121b7b2873270b1759753734153414350954054715071))).map Grid.toRows)
private def box27654_7_gram16_run0 : Option (Grid 12) := box27654_7_gram16_run0Rows.map Grid.ofRows
private theorem box27654_7_gram16_run0_eq : (box27654_7_gram14_right.bind (run row27654Orientation.signs 22 0xb175b532b287872121b7b175b352b532b287b352872121b7b2873270b1759753734153414350954054715071)) = box27654_7_gram16_run0 := by decide +kernel

private theorem box27654_7_gram16_run : box27654_7_gram14_right.bind (run row27654Orientation.signs 22 0xb175b532b287872121b7b175b352b532b287b352872121b7b2873270b1759753734153414350954054715071) = box27654_7_gram16_run0 :=
  box27654_7_gram16_run0_eq

private def box27654_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram16_run0 0 0 0 7 (103896163380803) false).map Grid.toRows)
private def box27654_7_gram16_left : Option (Grid 12) := box27654_7_gram16_leftRows.map Grid.ofRows
private theorem box27654_7_gram16_left_eq : splitChild? row27654Orientation.signs box27654_7_gram16_run0 0 0 0 7 (103896163380803) false = box27654_7_gram16_left := by decide +kernel

private def box27654_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram16_run0 0 0 0 7 (103896163380803) true).map Grid.toRows)
private def box27654_7_gram16_right : Option (Grid 12) := box27654_7_gram16_rightRows.map Grid.ofRows
private theorem box27654_7_gram16_right_eq : splitChild? row27654Orientation.signs box27654_7_gram16_run0 0 0 0 7 (103896163380803) true = box27654_7_gram16_right := by decide +kernel

private def box27654_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram16_left.bind (run row27654Orientation.signs 4 0x9870b07280729740))).map Grid.toRows)
private def box27654_7_gram17_run0 : Option (Grid 12) := box27654_7_gram17_run0Rows.map Grid.ofRows
private theorem box27654_7_gram17_run0_eq : (box27654_7_gram16_left.bind (run row27654Orientation.signs 4 0x9870b07280729740)) = box27654_7_gram17_run0 := by decide +kernel

private theorem box27654_7_gram17_run : box27654_7_gram16_left.bind (run row27654Orientation.signs 4 0x9870b07280729740) = box27654_7_gram17_run0 :=
  box27654_7_gram17_run0_eq

private def box27654_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram17_run0 0 0 1 7 (-109803539974405) false).map Grid.toRows)
private def box27654_7_gram17_left : Option (Grid 12) := box27654_7_gram17_leftRows.map Grid.ofRows
private theorem box27654_7_gram17_left_eq : splitChild? row27654Orientation.signs box27654_7_gram17_run0 0 0 1 7 (-109803539974405) false = box27654_7_gram17_left := by decide +kernel

private def box27654_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_7_gram17_run0 0 0 1 7 (-109803539974405) true).map Grid.toRows)
private def box27654_7_gram17_right : Option (Grid 12) := box27654_7_gram17_rightRows.map Grid.ofRows
private theorem box27654_7_gram17_right_eq : splitChild? row27654Orientation.signs box27654_7_gram17_run0 0 0 1 7 (-109803539974405) true = box27654_7_gram17_right := by decide +kernel

private def box27654_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram17_left.bind (run row27654Orientation.signs 14 0x8541845085b787938493547143715071b54173418721b17021707310))).map Grid.toRows)
private def box27654_7_gram18_run0 : Option (Grid 12) := box27654_7_gram18_run0Rows.map Grid.ofRows
private theorem box27654_7_gram18_run0_eq : (box27654_7_gram17_left.bind (run row27654Orientation.signs 14 0x8541845085b787938493547143715071b54173418721b17021707310)) = box27654_7_gram18_run0 := by decide +kernel

private theorem box27654_7_gram18_run : box27654_7_gram17_left.bind (run row27654Orientation.signs 14 0x8541845085b787938493547143715071b54173418721b17021707310) = box27654_7_gram18_run0 :=
  box27654_7_gram18_run0_eq

def box27654_7_gram18 : Tree 12 := .close 14 0x8541845085b787938493547143715071b54173418721b17021707310
private theorem box27654_7_gram18_checked : box27654_7_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box27654_7_gram18_run (by decide +kernel)

private def box27654_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram17_right.bind (run row27654Orientation.signs 32 0xb0a4b094a094b9839053b352b281a4514051b570b2703270b1707350a150b5409540b0a950a9a095a0b4b98390539852b352b0719270954085baa097b175905332709740b54095409053a8b2a45153415041954054714371b07150717341))).map Grid.toRows)
private def box27654_7_gram19_run0 : Option (Grid 12) := box27654_7_gram19_run0Rows.map Grid.ofRows
private theorem box27654_7_gram19_run0_eq : (box27654_7_gram17_right.bind (run row27654Orientation.signs 32 0xb0a4b094a094b9839053b352b281a4514051b570b2703270b1707350a150b5409540b0a950a9a095a0b4b98390539852b352b0719270954085baa097b175905332709740b54095409053a8b2a45153415041954054714371b07150717341)) = box27654_7_gram19_run0 := by decide +kernel

private def box27654_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram19_run0.bind (run row27654Orientation.signs 15 0xb0a4b094a094b9839053b352b281a4514051b570b2703270b1707350a150))).map Grid.toRows)
private def box27654_7_gram19_run32 : Option (Grid 12) := box27654_7_gram19_run32Rows.map Grid.ofRows
private theorem box27654_7_gram19_run32_eq : (box27654_7_gram19_run0.bind (run row27654Orientation.signs 15 0xb0a4b094a094b9839053b352b281a4514051b570b2703270b1707350a150)) = box27654_7_gram19_run32 := by decide +kernel

private theorem box27654_7_gram19_run : box27654_7_gram17_right.bind (run row27654Orientation.signs 47 0xb0a4b094a094b9839053b352b281a4514051b570b2703270b1707350a150b5409540b0a950a9a095a0b4b98390539852b352b0719270954085baa097b175905332709740b54095409053a8b2a45153415041954054714371b07150717341) = box27654_7_gram19_run32 :=
  run_from_eq row27654Orientation.signs 32 15 0xb0a4b094a094b9839053b352b281a4514051b570b2703270b1707350a150b5409540b0a950a9a095a0b4b98390539852b352b0719270954085baa097b175905332709740b54095409053a8b2a45153415041954054714371b07150717341 box27654_7_gram19_run0_eq (box27654_7_gram19_run32_eq)

def box27654_7_gram19 : Tree 12 := .close 47 0xb0a4b094a094b9839053b352b281a4514051b570b2703270b1707350a150b5409540b0a950a9a095a0b4b98390539852b352b0719270954085baa097b175905332709740b54095409053a8b2a45153415041954054714371b07150717341
private theorem box27654_7_gram19_checked : box27654_7_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram19_run (by decide +kernel)

def box27654_7_gram17 : Tree 12 := .split 4 0x9870b07280729740 1 7 (-109803539974405) box27654_7_gram18 box27654_7_gram19
private theorem box27654_7_gram17_checked : box27654_7_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram17_run box27654_7_gram17_left_eq box27654_7_gram17_right_eq box27654_7_gram18_checked box27654_7_gram19_checked

private def box27654_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram16_right.bind (run row27654Orientation.signs 32 0x8730872073b880b7b0848493807380728741b3219840b1758493b0729852b5328532b28184715341b32192709750954085bab287b17552739253a8b2b5328432b2814371507142318721b3213270b17021707310))).map Grid.toRows)
private def box27654_7_gram20_run0 : Option (Grid 12) := box27654_7_gram20_run0Rows.map Grid.ofRows
private theorem box27654_7_gram20_run0_eq : (box27654_7_gram16_right.bind (run row27654Orientation.signs 32 0x8730872073b880b7b0848493807380728741b3219840b1758493b0729852b5328532b28184715341b32192709750954085bab287b17552739253a8b2b5328432b2814371507142318721b3213270b17021707310)) = box27654_7_gram20_run0 := by decide +kernel

private def box27654_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_7_gram20_run0.bind (run row27654Orientation.signs 10 0x8730872073b880b7b0848493807380728741b321))).map Grid.toRows)
private def box27654_7_gram20_run32 : Option (Grid 12) := box27654_7_gram20_run32Rows.map Grid.ofRows
private theorem box27654_7_gram20_run32_eq : (box27654_7_gram20_run0.bind (run row27654Orientation.signs 10 0x8730872073b880b7b0848493807380728741b321)) = box27654_7_gram20_run32 := by decide +kernel

private theorem box27654_7_gram20_run : box27654_7_gram16_right.bind (run row27654Orientation.signs 42 0x8730872073b880b7b0848493807380728741b3219840b1758493b0729852b5328532b28184715341b32192709750954085bab287b17552739253a8b2b5328432b2814371507142318721b3213270b17021707310) = box27654_7_gram20_run32 :=
  run_from_eq row27654Orientation.signs 32 10 0x8730872073b880b7b0848493807380728741b3219840b1758493b0729852b5328532b28184715341b32192709750954085bab287b17552739253a8b2b5328432b2814371507142318721b3213270b17021707310 box27654_7_gram20_run0_eq (box27654_7_gram20_run32_eq)

def box27654_7_gram20 : Tree 12 := .close 42 0x8730872073b880b7b0848493807380728741b3219840b1758493b0729852b5328532b28184715341b32192709750954085bab287b17552739253a8b2b5328432b2814371507142318721b3213270b17021707310
private theorem box27654_7_gram20_checked : box27654_7_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box27654_7_gram20_run (by decide +kernel)

def box27654_7_gram16 : Tree 12 := .split 22 0xb175b532b287872121b7b175b352b532b287b352872121b7b2873270b1759753734153414350954054715071 0 7 (103896163380803) box27654_7_gram17 box27654_7_gram20
private theorem box27654_7_gram16_checked : box27654_7_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram16_run box27654_7_gram16_left_eq box27654_7_gram16_right_eq box27654_7_gram17_checked box27654_7_gram20_checked

def box27654_7_gram14 : Tree 12 := .split 1 0x7310 1 7 (-119654310919030) box27654_7_gram15 box27654_7_gram16
private theorem box27654_7_gram14_checked : box27654_7_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram14_run box27654_7_gram14_left_eq box27654_7_gram14_right_eq box27654_7_gram15_checked box27654_7_gram16_checked

def box27654_7_gram6 : Tree 12 := .split 2 0x95415471 0 7 (92636851790662) box27654_7_gram7 box27654_7_gram14
private theorem box27654_7_gram6_checked : box27654_7_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram6_run box27654_7_gram6_left_eq box27654_7_gram6_right_eq box27654_7_gram7_checked box27654_7_gram14_checked

def box27654_7_gram4 : Tree 12 := .split 0 0x0 1 7 (-139355852808280) box27654_7_gram5 box27654_7_gram6
private theorem box27654_7_gram4_checked : box27654_7_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_7_gram4_run box27654_7_gram4_left_eq box27654_7_gram4_right_eq box27654_7_gram5_checked box27654_7_gram6_checked

def box27654_7_gram2 : Tree 12 := .split 0 0x0 0 7 (70118228610379) box27654_7_gram3 box27654_7_gram4
theorem box27654_7_gram2_checked : box27654_7_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_7_gram2_run box27654_7_gram2_left_eq box27654_7_gram2_right_eq box27654_7_gram3_checked box27654_7_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

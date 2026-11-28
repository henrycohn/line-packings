module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

/-! # Gram checks for row 27658 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_5_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram106_right.bind (run row27658Orientation.signs 3 0x715485415471))).map Grid.toRows)
private def box27658_5_gram128_run0 : Option (Grid 12) := box27658_5_gram128_run0Rows.map Grid.ofRows
private theorem box27658_5_gram128_run0_eq : (box27658_5_gram106_right.bind (run row27658Orientation.signs 3 0x715485415471)) = box27658_5_gram128_run0 := by decide +kernel

private theorem box27658_5_gram128_run : box27658_5_gram106_right.bind (run row27658Orientation.signs 3 0x715485415471) = box27658_5_gram128_run0 :=
  box27658_5_gram128_run0_eq

private def box27658_5_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram128_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27658_5_gram128_left : Option (Grid 12) := box27658_5_gram128_leftRows.map Grid.ofRows
private theorem box27658_5_gram128_left_eq : splitChild? row27658Orientation.signs box27658_5_gram128_run0 0 0 0 7 (159249262494504) false = box27658_5_gram128_left := by decide +kernel

private def box27658_5_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram128_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27658_5_gram128_right : Option (Grid 12) := box27658_5_gram128_rightRows.map Grid.ofRows
private theorem box27658_5_gram128_right_eq : splitChild? row27658Orientation.signs box27658_5_gram128_run0 0 0 0 7 (159249262494504) true = box27658_5_gram128_right := by decide +kernel

private theorem box27658_5_gram129_run : box27658_5_gram128_left.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram128_left :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram128_left

private def box27658_5_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram128_left 0 0 1 7 (-52489247143849) false).map Grid.toRows)
private def box27658_5_gram129_left : Option (Grid 12) := box27658_5_gram129_leftRows.map Grid.ofRows
private theorem box27658_5_gram129_left_eq : splitChild? row27658Orientation.signs box27658_5_gram128_left 0 0 1 7 (-52489247143849) false = box27658_5_gram129_left := by decide +kernel

private def box27658_5_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram128_left 0 0 1 7 (-52489247143849) true).map Grid.toRows)
private def box27658_5_gram129_right : Option (Grid 12) := box27658_5_gram129_rightRows.map Grid.ofRows
private theorem box27658_5_gram129_right_eq : splitChild? row27658Orientation.signs box27658_5_gram128_left 0 0 1 7 (-52489247143849) true = box27658_5_gram129_right := by decide +kernel

private theorem box27658_5_gram130_run : box27658_5_gram129_left.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram129_left :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram129_left

private def box27658_5_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram129_left 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27658_5_gram130_left : Option (Grid 12) := box27658_5_gram130_leftRows.map Grid.ofRows
private theorem box27658_5_gram130_left_eq : splitChild? row27658Orientation.signs box27658_5_gram129_left 0 0 0 7 (135871644451701) false = box27658_5_gram130_left := by decide +kernel

private def box27658_5_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram129_left 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27658_5_gram130_right : Option (Grid 12) := box27658_5_gram130_rightRows.map Grid.ofRows
private theorem box27658_5_gram130_right_eq : splitChild? row27658Orientation.signs box27658_5_gram129_left 0 0 0 7 (135871644451701) true = box27658_5_gram130_right := by decide +kernel

private theorem box27658_5_gram131_run : box27658_5_gram130_left.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram130_left :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram130_left

private def box27658_5_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram130_left 0 0 1 7 (-64682289024957) false).map Grid.toRows)
private def box27658_5_gram131_left : Option (Grid 12) := box27658_5_gram131_leftRows.map Grid.ofRows
private theorem box27658_5_gram131_left_eq : splitChild? row27658Orientation.signs box27658_5_gram130_left 0 0 1 7 (-64682289024957) false = box27658_5_gram131_left := by decide +kernel

private def box27658_5_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram130_left 0 0 1 7 (-64682289024957) true).map Grid.toRows)
private def box27658_5_gram131_right : Option (Grid 12) := box27658_5_gram131_rightRows.map Grid.ofRows
private theorem box27658_5_gram131_right_eq : splitChild? row27658Orientation.signs box27658_5_gram130_left 0 0 1 7 (-64682289024957) true = box27658_5_gram131_right := by decide +kernel

private def box27658_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram131_left.bind (run row27658Orientation.signs 7 0xb384435095405471437180715071))).map Grid.toRows)
private def box27658_5_gram132_run0 : Option (Grid 12) := box27658_5_gram132_run0Rows.map Grid.ofRows
private theorem box27658_5_gram132_run0_eq : (box27658_5_gram131_left.bind (run row27658Orientation.signs 7 0xb384435095405471437180715071)) = box27658_5_gram132_run0 := by decide +kernel

private theorem box27658_5_gram132_run : box27658_5_gram131_left.bind (run row27658Orientation.signs 7 0xb384435095405471437180715071) = box27658_5_gram132_run0 :=
  box27658_5_gram132_run0_eq

private def box27658_5_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram132_run0 0 0 0 7 (124182835430299) false).map Grid.toRows)
private def box27658_5_gram132_left : Option (Grid 12) := box27658_5_gram132_leftRows.map Grid.ofRows
private theorem box27658_5_gram132_left_eq : splitChild? row27658Orientation.signs box27658_5_gram132_run0 0 0 0 7 (124182835430299) false = box27658_5_gram132_left := by decide +kernel

private def box27658_5_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram132_run0 0 0 0 7 (124182835430299) true).map Grid.toRows)
private def box27658_5_gram132_right : Option (Grid 12) := box27658_5_gram132_rightRows.map Grid.ofRows
private theorem box27658_5_gram132_right_eq : splitChild? row27658Orientation.signs box27658_5_gram132_run0 0 0 0 7 (124182835430299) true = box27658_5_gram132_right := by decide +kernel

private def box27658_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram132_left.bind (run row27658Orientation.signs 6 0x607240319753765343717310))).map Grid.toRows)
private def box27658_5_gram133_run0 : Option (Grid 12) := box27658_5_gram133_run0Rows.map Grid.ofRows
private theorem box27658_5_gram133_run0_eq : (box27658_5_gram132_left.bind (run row27658Orientation.signs 6 0x607240319753765343717310)) = box27658_5_gram133_run0 := by decide +kernel

private theorem box27658_5_gram133_run : box27658_5_gram132_left.bind (run row27658Orientation.signs 6 0x607240319753765343717310) = box27658_5_gram133_run0 :=
  box27658_5_gram133_run0_eq

private def box27658_5_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram133_run0 0 0 1 7 (-70778809965511) false).map Grid.toRows)
private def box27658_5_gram133_left : Option (Grid 12) := box27658_5_gram133_leftRows.map Grid.ofRows
private theorem box27658_5_gram133_left_eq : splitChild? row27658Orientation.signs box27658_5_gram133_run0 0 0 1 7 (-70778809965511) false = box27658_5_gram133_left := by decide +kernel

private def box27658_5_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram133_run0 0 0 1 7 (-70778809965511) true).map Grid.toRows)
private def box27658_5_gram133_right : Option (Grid 12) := box27658_5_gram133_rightRows.map Grid.ofRows
private theorem box27658_5_gram133_right_eq : splitChild? row27658Orientation.signs box27658_5_gram133_run0 0 0 1 7 (-70778809965511) true = box27658_5_gram133_right := by decide +kernel

private def box27658_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram133_left.bind (run row27658Orientation.signs 16 0x217490534270954042539053407153414031b083847143718071507132707310))).map Grid.toRows)
private def box27658_5_gram134_run0 : Option (Grid 12) := box27658_5_gram134_run0Rows.map Grid.ofRows
private theorem box27658_5_gram134_run0_eq : (box27658_5_gram133_left.bind (run row27658Orientation.signs 16 0x217490534270954042539053407153414031b083847143718071507132707310)) = box27658_5_gram134_run0 := by decide +kernel

private theorem box27658_5_gram134_run : box27658_5_gram133_left.bind (run row27658Orientation.signs 16 0x217490534270954042539053407153414031b083847143718071507132707310) = box27658_5_gram134_run0 :=
  box27658_5_gram134_run0_eq

private def box27658_5_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram134_run0 0 0 0 7 (118338430919598) false).map Grid.toRows)
private def box27658_5_gram134_left : Option (Grid 12) := box27658_5_gram134_leftRows.map Grid.ofRows
private theorem box27658_5_gram134_left_eq : splitChild? row27658Orientation.signs box27658_5_gram134_run0 0 0 0 7 (118338430919598) false = box27658_5_gram134_left := by decide +kernel

private def box27658_5_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram134_run0 0 0 0 7 (118338430919598) true).map Grid.toRows)
private def box27658_5_gram134_right : Option (Grid 12) := box27658_5_gram134_rightRows.map Grid.ofRows
private theorem box27658_5_gram134_right_eq : splitChild? row27658Orientation.signs box27658_5_gram134_run0 0 0 0 7 (118338430919598) true = box27658_5_gram134_right := by decide +kernel

private def box27658_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram134_left.bind (run row27658Orientation.signs 27 0x65bab587b5a6b796b6a5653285715321b670b7409740b540b08465738073607350739053763281328271527140715321327021707310))).map Grid.toRows)
private def box27658_5_gram135_run0 : Option (Grid 12) := box27658_5_gram135_run0Rows.map Grid.ofRows
private theorem box27658_5_gram135_run0_eq : (box27658_5_gram134_left.bind (run row27658Orientation.signs 27 0x65bab587b5a6b796b6a5653285715321b670b7409740b540b08465738073607350739053763281328271527140715321327021707310)) = box27658_5_gram135_run0 := by decide +kernel

private theorem box27658_5_gram135_run : box27658_5_gram134_left.bind (run row27658Orientation.signs 27 0x65bab587b5a6b796b6a5653285715321b670b7409740b540b08465738073607350739053763281328271527140715321327021707310) = box27658_5_gram135_run0 :=
  box27658_5_gram135_run0_eq

def box27658_5_gram135 : Tree 12 := .close 27 0x65bab587b5a6b796b6a5653285715321b670b7409740b540b08465738073607350739053763281328271527140715321327021707310
private theorem box27658_5_gram135_checked : box27658_5_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram134_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram135_run (by decide +kernel)

private def box27658_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram134_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a56175b62165ba6197b296b284b1849174b193b673925365326132b281827152715341b29092704270b1702170b7409740b540954021306197b384b08491745074807376324371807150714071327097407310))).map Grid.toRows)
private def box27658_5_gram136_run0 : Option (Grid 12) := box27658_5_gram136_run0Rows.map Grid.ofRows
private theorem box27658_5_gram136_run0_eq : (box27658_5_gram134_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a56175b62165ba6197b296b284b1849174b193b673925365326132b281827152715341b29092704270b1702170b7409740b540954021306197b384b08491745074807376324371807150714071327097407310)) = box27658_5_gram136_run0 := by decide +kernel

private def box27658_5_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram136_run0.bind (run row27658Orientation.signs 13 0x21b8b296b176b6a56175b62165ba6197b296b284b1849174b193))).map Grid.toRows)
private def box27658_5_gram136_run32 : Option (Grid 12) := box27658_5_gram136_run32Rows.map Grid.ofRows
private theorem box27658_5_gram136_run32_eq : (box27658_5_gram136_run0.bind (run row27658Orientation.signs 13 0x21b8b296b176b6a56175b62165ba6197b296b284b1849174b193)) = box27658_5_gram136_run32 := by decide +kernel

private theorem box27658_5_gram136_run : box27658_5_gram134_right.bind (run row27658Orientation.signs 45 0x21b8b296b176b6a56175b62165ba6197b296b284b1849174b193b673925365326132b281827152715341b29092704270b1702170b7409740b540954021306197b384b08491745074807376324371807150714071327097407310) = box27658_5_gram136_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x21b8b296b176b6a56175b62165ba6197b296b284b1849174b193b673925365326132b281827152715341b29092704270b1702170b7409740b540954021306197b384b08491745074807376324371807150714071327097407310 box27658_5_gram136_run0_eq (box27658_5_gram136_run32_eq)

def box27658_5_gram136 : Tree 12 := .close 45 0x21b8b296b176b6a56175b62165ba6197b296b284b1849174b193b673925365326132b281827152715341b29092704270b1702170b7409740b540954021306197b384b08491745074807376324371807150714071327097407310
private theorem box27658_5_gram136_checked : box27658_5_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram134_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram136_run (by decide +kernel)

def box27658_5_gram134 : Tree 12 := .split 16 0x217490534270954042539053407153414031b083847143718071507132707310 0 7 (118338430919598) box27658_5_gram135 box27658_5_gram136
private theorem box27658_5_gram134_checked : box27658_5_gram134.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram133_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram134_run box27658_5_gram134_left_eq box27658_5_gram134_right_eq box27658_5_gram135_checked box27658_5_gram136_checked

private def box27658_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram133_right.bind (run row27658Orientation.signs 32 0x652065ba52b8b587b5a6b796b2969265b68464539253605385716471862176219740954065ba86b9b683905361528271b62186219840954065ba86b9819390536152b621954065bab29691746152b6219840974065ba6197b296917492539053b642974095406497b296b38492539053b642653264715341b62143509740b540954064976197b296b2849174b673925390536132b28182715271427150715341b290b17021704350b740974095402130b0845074b083617380739253425390536152763265325471537143715071407132707310))).map Grid.toRows)
private def box27658_5_gram137_run0 : Option (Grid 12) := box27658_5_gram137_run0Rows.map Grid.ofRows
private theorem box27658_5_gram137_run0_eq : (box27658_5_gram133_right.bind (run row27658Orientation.signs 32 0x652065ba52b8b587b5a6b796b2969265b68464539253605385716471862176219740954065ba86b9b683905361528271b62186219840954065ba86b9819390536152b621954065bab29691746152b6219840974065ba6197b296917492539053b642974095406497b296b38492539053b642653264715341b62143509740b540954064976197b296b2849174b673925390536132b28182715271427150715341b290b17021704350b740974095402130b0845074b083617380739253425390536152763265325471537143715071407132707310)) = box27658_5_gram137_run0 := by decide +kernel

private def box27658_5_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram137_run0.bind (run row27658Orientation.signs 32 0x652065ba52b8b587b5a6b796b2969265b68464539253605385716471862176219740954065ba86b9b683905361528271b62186219840954065ba86b9819390536152b621954065bab29691746152b6219840974065ba6197b296917492539053b642974095406497b296b38492539053b642653264715341b62143509740b540954064976197b296b2849174b673925390536132))).map Grid.toRows)
private def box27658_5_gram137_run32 : Option (Grid 12) := box27658_5_gram137_run32Rows.map Grid.ofRows
private theorem box27658_5_gram137_run32_eq : (box27658_5_gram137_run0.bind (run row27658Orientation.signs 32 0x652065ba52b8b587b5a6b796b2969265b68464539253605385716471862176219740954065ba86b9b683905361528271b62186219840954065ba86b9819390536152b621954065bab29691746152b6219840974065ba6197b296917492539053b642974095406497b296b38492539053b642653264715341b62143509740b540954064976197b296b2849174b673925390536132)) = box27658_5_gram137_run32 := by decide +kernel

private def box27658_5_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram137_run32.bind (run row27658Orientation.signs 32 0x652065ba52b8b587b5a6b796b2969265b68464539253605385716471862176219740954065ba86b9b683905361528271b62186219840954065ba86b9819390536152b621954065bab29691746152b62198409740))).map Grid.toRows)
private def box27658_5_gram137_run64 : Option (Grid 12) := box27658_5_gram137_run64Rows.map Grid.ofRows
private theorem box27658_5_gram137_run64_eq : (box27658_5_gram137_run32.bind (run row27658Orientation.signs 32 0x652065ba52b8b587b5a6b796b2969265b68464539253605385716471862176219740954065ba86b9b683905361528271b62186219840954065ba86b9819390536152b621954065bab29691746152b62198409740)) = box27658_5_gram137_run64 := by decide +kernel

private def box27658_5_gram137_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram137_run64.bind (run row27658Orientation.signs 10 0x652065ba52b8b587b5a6b796b2969265b6846453))).map Grid.toRows)
private def box27658_5_gram137_run96 : Option (Grid 12) := box27658_5_gram137_run96Rows.map Grid.ofRows
private theorem box27658_5_gram137_run96_eq : (box27658_5_gram137_run64.bind (run row27658Orientation.signs 10 0x652065ba52b8b587b5a6b796b2969265b6846453)) = box27658_5_gram137_run96 := by decide +kernel

private theorem box27658_5_gram137_run : box27658_5_gram133_right.bind (run row27658Orientation.signs 106 0x652065ba52b8b587b5a6b796b2969265b68464539253605385716471862176219740954065ba86b9b683905361528271b62186219840954065ba86b9819390536152b621954065bab29691746152b6219840974065ba6197b296917492539053b642974095406497b296b38492539053b642653264715341b62143509740b540954064976197b296b2849174b673925390536132b28182715271427150715341b290b17021704350b740974095402130b0845074b083617380739253425390536152763265325471537143715071407132707310) = box27658_5_gram137_run96 :=
  run_from_eq row27658Orientation.signs 32 74 0x652065ba52b8b587b5a6b796b2969265b68464539253605385716471862176219740954065ba86b9b683905361528271b62186219840954065ba86b9819390536152b621954065bab29691746152b6219840974065ba6197b296917492539053b642974095406497b296b38492539053b642653264715341b62143509740b540954064976197b296b2849174b673925390536132b28182715271427150715341b290b17021704350b740974095402130b0845074b083617380739253425390536152763265325471537143715071407132707310 box27658_5_gram137_run0_eq (run_from_eq row27658Orientation.signs 32 42 0x652065ba52b8b587b5a6b796b2969265b68464539253605385716471862176219740954065ba86b9b683905361528271b62186219840954065ba86b9819390536152b621954065bab29691746152b6219840974065ba6197b296917492539053b642974095406497b296b38492539053b642653264715341b62143509740b540954064976197b296b2849174b673925390536132 box27658_5_gram137_run32_eq (run_from_eq row27658Orientation.signs 32 10 0x652065ba52b8b587b5a6b796b2969265b68464539253605385716471862176219740954065ba86b9b683905361528271b62186219840954065ba86b9819390536152b621954065bab29691746152b62198409740 box27658_5_gram137_run64_eq (box27658_5_gram137_run96_eq)))

def box27658_5_gram137 : Tree 12 := .close 106 0x652065ba52b8b587b5a6b796b2969265b68464539253605385716471862176219740954065ba86b9b683905361528271b62186219840954065ba86b9819390536152b621954065bab29691746152b6219840974065ba6197b296917492539053b642974095406497b296b38492539053b642653264715341b62143509740b540954064976197b296b2849174b673925390536132b28182715271427150715341b290b17021704350b740974095402130b0845074b083617380739253425390536152763265325471537143715071407132707310
private theorem box27658_5_gram137_checked : box27658_5_gram137.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram133_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram137_run (by decide +kernel)

def box27658_5_gram133 : Tree 12 := .split 6 0x607240319753765343717310 1 7 (-70778809965511) box27658_5_gram134 box27658_5_gram137
private theorem box27658_5_gram133_checked : box27658_5_gram133.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram132_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram133_run box27658_5_gram133_left_eq box27658_5_gram133_right_eq box27658_5_gram134_checked box27658_5_gram137_checked

private def box27658_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram132_right.bind (run row27658Orientation.signs 7 0x5341403143509540b08380715071))).map Grid.toRows)
private def box27658_5_gram138_run0 : Option (Grid 12) := box27658_5_gram138_run0Rows.map Grid.ofRows
private theorem box27658_5_gram138_run0_eq : (box27658_5_gram132_right.bind (run row27658Orientation.signs 7 0x5341403143509540b08380715071)) = box27658_5_gram138_run0 := by decide +kernel

private theorem box27658_5_gram138_run : box27658_5_gram132_right.bind (run row27658Orientation.signs 7 0x5341403143509540b08380715071) = box27658_5_gram138_run0 :=
  box27658_5_gram138_run0_eq

private def box27658_5_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram138_run0 0 0 1 7 (-70778809965511) false).map Grid.toRows)
private def box27658_5_gram138_left : Option (Grid 12) := box27658_5_gram138_leftRows.map Grid.ofRows
private theorem box27658_5_gram138_left_eq : splitChild? row27658Orientation.signs box27658_5_gram138_run0 0 0 1 7 (-70778809965511) false = box27658_5_gram138_left := by decide +kernel

private def box27658_5_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram138_run0 0 0 1 7 (-70778809965511) true).map Grid.toRows)
private def box27658_5_gram138_right : Option (Grid 12) := box27658_5_gram138_rightRows.map Grid.ofRows
private theorem box27658_5_gram138_right_eq : splitChild? row27658Orientation.signs box27658_5_gram138_run0 0 0 1 7 (-70778809965511) true = box27658_5_gram138_right := by decide +kernel

private def box27658_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram138_left.bind (run row27658Orientation.signs 25 0xb5909540b184b193905395409140b084917490535341403197409540b3849053867276328471547143718071507132707310))).map Grid.toRows)
private def box27658_5_gram139_run0 : Option (Grid 12) := box27658_5_gram139_run0Rows.map Grid.ofRows
private theorem box27658_5_gram139_run0_eq : (box27658_5_gram138_left.bind (run row27658Orientation.signs 25 0xb5909540b184b193905395409140b084917490535341403197409540b3849053867276328471547143718071507132707310)) = box27658_5_gram139_run0 := by decide +kernel

private theorem box27658_5_gram139_run : box27658_5_gram138_left.bind (run row27658Orientation.signs 25 0xb5909540b184b193905395409140b084917490535341403197409540b3849053867276328471547143718071507132707310) = box27658_5_gram139_run0 :=
  box27658_5_gram139_run0_eq

private def box27658_5_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram139_run0 0 0 0 7 (130027239941000) false).map Grid.toRows)
private def box27658_5_gram139_left : Option (Grid 12) := box27658_5_gram139_leftRows.map Grid.ofRows
private theorem box27658_5_gram139_left_eq : splitChild? row27658Orientation.signs box27658_5_gram139_run0 0 0 0 7 (130027239941000) false = box27658_5_gram139_left := by decide +kernel

private def box27658_5_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram139_run0 0 0 0 7 (130027239941000) true).map Grid.toRows)
private def box27658_5_gram139_right : Option (Grid 12) := box27658_5_gram139_rightRows.map Grid.ofRows
private theorem box27658_5_gram139_right_eq : splitChild? row27658Orientation.signs box27658_5_gram139_run0 0 0 0 7 (130027239941000) true = box27658_5_gram139_right := by decide +kernel

private theorem box27658_5_gram140_run : box27658_5_gram139_left.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram139_left :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram139_left

private def box27658_5_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram139_left 0 0 1 7 (-73827070435788) false).map Grid.toRows)
private def box27658_5_gram140_left : Option (Grid 12) := box27658_5_gram140_leftRows.map Grid.ofRows
private theorem box27658_5_gram140_left_eq : splitChild? row27658Orientation.signs box27658_5_gram139_left 0 0 1 7 (-73827070435788) false = box27658_5_gram140_left := by decide +kernel

private def box27658_5_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram139_left 0 0 1 7 (-73827070435788) true).map Grid.toRows)
private def box27658_5_gram140_right : Option (Grid 12) := box27658_5_gram140_rightRows.map Grid.ofRows
private theorem box27658_5_gram140_right_eq : splitChild? row27658Orientation.signs box27658_5_gram139_left 0 0 1 7 (-73827070435788) true = box27658_5_gram140_right := by decide +kernel

private def box27658_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram140_left.bind (run row27658Orientation.signs 25 0x217521745263427065bab593b6735273b781534142314031b7409540b384b184b08476328471547143715071327021707310))).map Grid.toRows)
private def box27658_5_gram141_run0 : Option (Grid 12) := box27658_5_gram141_run0Rows.map Grid.ofRows
private theorem box27658_5_gram141_run0_eq : (box27658_5_gram140_left.bind (run row27658Orientation.signs 25 0x217521745263427065bab593b6735273b781534142314031b7409540b384b184b08476328471547143715071327021707310)) = box27658_5_gram141_run0 := by decide +kernel

private theorem box27658_5_gram141_run : box27658_5_gram140_left.bind (run row27658Orientation.signs 25 0x217521745263427065bab593b6735273b781534142314031b7409540b384b184b08476328471547143715071327021707310) = box27658_5_gram141_run0 :=
  box27658_5_gram141_run0_eq

def box27658_5_gram141 : Tree 12 := .close 25 0x217521745263427065bab593b6735273b781534142314031b7409540b384b184b08476328471547143715071327021707310
private theorem box27658_5_gram141_checked : box27658_5_gram141.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram140_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram141_run (by decide +kernel)

private def box27658_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram140_right.bind (run row27658Orientation.signs 32 0xb186b176b6a586756175653265ba86b9b6a5b593b67352736532b781867153419840b740954065bab695b384b184617380739053763265328571847154714371507132707310))).map Grid.toRows)
private def box27658_5_gram142_run0 : Option (Grid 12) := box27658_5_gram142_run0Rows.map Grid.ofRows
private theorem box27658_5_gram142_run0_eq : (box27658_5_gram140_right.bind (run row27658Orientation.signs 32 0xb186b176b6a586756175653265ba86b9b6a5b593b67352736532b781867153419840b740954065bab695b384b184617380739053763265328571847154714371507132707310)) = box27658_5_gram142_run0 := by decide +kernel

private def box27658_5_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram142_run0.bind (run row27658Orientation.signs 3 0xb186b176b6a5))).map Grid.toRows)
private def box27658_5_gram142_run32 : Option (Grid 12) := box27658_5_gram142_run32Rows.map Grid.ofRows
private theorem box27658_5_gram142_run32_eq : (box27658_5_gram142_run0.bind (run row27658Orientation.signs 3 0xb186b176b6a5)) = box27658_5_gram142_run32 := by decide +kernel

private theorem box27658_5_gram142_run : box27658_5_gram140_right.bind (run row27658Orientation.signs 35 0xb186b176b6a586756175653265ba86b9b6a5b593b67352736532b781867153419840b740954065bab695b384b184617380739053763265328571847154714371507132707310) = box27658_5_gram142_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0xb186b176b6a586756175653265ba86b9b6a5b593b67352736532b781867153419840b740954065bab695b384b184617380739053763265328571847154714371507132707310 box27658_5_gram142_run0_eq (box27658_5_gram142_run32_eq)

def box27658_5_gram142 : Tree 12 := .close 35 0xb186b176b6a586756175653265ba86b9b6a5b593b67352736532b781867153419840b740954065bab695b384b184617380739053763265328571847154714371507132707310
private theorem box27658_5_gram142_checked : box27658_5_gram142.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram140_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram142_run (by decide +kernel)

def box27658_5_gram140 : Tree 12 := .split 0 0x0 1 7 (-73827070435788) box27658_5_gram141 box27658_5_gram142
private theorem box27658_5_gram140_checked : box27658_5_gram140.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram139_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram140_run box27658_5_gram140_left_eq box27658_5_gram140_right_eq box27658_5_gram141_checked box27658_5_gram142_checked

private def box27658_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram139_right.bind (run row27658Orientation.signs 25 0x81b6b176b6a561758632653286715341b5908270954065bab084b6735273617390537632b7814371807150713270b7407310))).map Grid.toRows)
private def box27658_5_gram143_run0 : Option (Grid 12) := box27658_5_gram143_run0Rows.map Grid.ofRows
private theorem box27658_5_gram143_run0_eq : (box27658_5_gram139_right.bind (run row27658Orientation.signs 25 0x81b6b176b6a561758632653286715341b5908270954065bab084b6735273617390537632b7814371807150713270b7407310)) = box27658_5_gram143_run0 := by decide +kernel

private theorem box27658_5_gram143_run : box27658_5_gram139_right.bind (run row27658Orientation.signs 25 0x81b6b176b6a561758632653286715341b5908270954065bab084b6735273617390537632b7814371807150713270b7407310) = box27658_5_gram143_run0 :=
  box27658_5_gram143_run0_eq

def box27658_5_gram143 : Tree 12 := .close 25 0x81b6b176b6a561758632653286715341b5908270954065bab084b6735273617390537632b7814371807150713270b7407310
private theorem box27658_5_gram143_checked : box27658_5_gram143.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram139_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram143_run (by decide +kernel)

def box27658_5_gram139 : Tree 12 := .split 25 0xb5909540b184b193905395409140b084917490535341403197409540b3849053867276328471547143718071507132707310 0 7 (130027239941000) box27658_5_gram140 box27658_5_gram143
private theorem box27658_5_gram139_checked : box27658_5_gram139.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram138_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram139_run box27658_5_gram139_left_eq box27658_5_gram139_right_eq box27658_5_gram140_checked box27658_5_gram143_checked

private def box27658_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram138_right.bind (run row27658Orientation.signs 14 0x91749740b38490534350954091409053534140314350547143715071))).map Grid.toRows)
private def box27658_5_gram144_run0 : Option (Grid 12) := box27658_5_gram144_run0Rows.map Grid.ofRows
private theorem box27658_5_gram144_run0_eq : (box27658_5_gram138_right.bind (run row27658Orientation.signs 14 0x91749740b38490534350954091409053534140314350547143715071)) = box27658_5_gram144_run0 := by decide +kernel

private theorem box27658_5_gram144_run : box27658_5_gram138_right.bind (run row27658Orientation.signs 14 0x91749740b38490534350954091409053534140314350547143715071) = box27658_5_gram144_run0 :=
  box27658_5_gram144_run0_eq

private def box27658_5_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram144_run0 0 0 0 7 (130027239941000) false).map Grid.toRows)
private def box27658_5_gram144_left : Option (Grid 12) := box27658_5_gram144_leftRows.map Grid.ofRows
private theorem box27658_5_gram144_left_eq : splitChild? row27658Orientation.signs box27658_5_gram144_run0 0 0 0 7 (130027239941000) false = box27658_5_gram144_left := by decide +kernel

private def box27658_5_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram144_run0 0 0 0 7 (130027239941000) true).map Grid.toRows)
private def box27658_5_gram144_right : Option (Grid 12) := box27658_5_gram144_rightRows.map Grid.ofRows
private theorem box27658_5_gram144_right_eq : splitChild? row27658Orientation.signs box27658_5_gram144_run0 0 0 0 7 (130027239941000) true = box27658_5_gram144_right := by decide +kernel

private def box27658_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram144_left.bind (run row27658Orientation.signs 32 0x81b2b162615265bab296b6a5b284b640b54065bab0845074b673925365326132b781b2818271527142714071534142314031b29064702170b740b54095402130b184b084b19391736173807360739253607276324371327097407310))).map Grid.toRows)
private def box27658_5_gram145_run0 : Option (Grid 12) := box27658_5_gram145_run0Rows.map Grid.ofRows
private theorem box27658_5_gram145_run0_eq : (box27658_5_gram144_left.bind (run row27658Orientation.signs 32 0x81b2b162615265bab296b6a5b284b640b54065bab0845074b673925365326132b781b2818271527142714071534142314031b29064702170b740b54095402130b184b084b19391736173807360739253607276324371327097407310)) = box27658_5_gram145_run0 := by decide +kernel

private def box27658_5_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram145_run0.bind (run row27658Orientation.signs 14 0x81b2b162615265bab296b6a5b284b640b54065bab0845074b6739253))).map Grid.toRows)
private def box27658_5_gram145_run32 : Option (Grid 12) := box27658_5_gram145_run32Rows.map Grid.ofRows
private theorem box27658_5_gram145_run32_eq : (box27658_5_gram145_run0.bind (run row27658Orientation.signs 14 0x81b2b162615265bab296b6a5b284b640b54065bab0845074b6739253)) = box27658_5_gram145_run32 := by decide +kernel

private theorem box27658_5_gram145_run : box27658_5_gram144_left.bind (run row27658Orientation.signs 46 0x81b2b162615265bab296b6a5b284b640b54065bab0845074b673925365326132b781b2818271527142714071534142314031b29064702170b740b54095402130b184b084b19391736173807360739253607276324371327097407310) = box27658_5_gram145_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x81b2b162615265bab296b6a5b284b640b54065bab0845074b673925365326132b781b2818271527142714071534142314031b29064702170b740b54095402130b184b084b19391736173807360739253607276324371327097407310 box27658_5_gram145_run0_eq (box27658_5_gram145_run32_eq)

def box27658_5_gram145 : Tree 12 := .close 46 0x81b2b162615265bab296b6a5b284b640b54065bab0845074b673925365326132b781b2818271527142714071534142314031b29064702170b740b54095402130b184b084b19391736173807360739253607276324371327097407310
private theorem box27658_5_gram145_checked : box27658_5_gram145.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram144_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram145_run (by decide +kernel)

private def box27658_5_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram144_right.bind (run row27658Orientation.signs 25 0x65bab5909540b6739053b781b74095409140b184b084b193905353414031b384917486727632437180715071327097407310))).map Grid.toRows)
private def box27658_5_gram146_run0 : Option (Grid 12) := box27658_5_gram146_run0Rows.map Grid.ofRows
private theorem box27658_5_gram146_run0_eq : (box27658_5_gram144_right.bind (run row27658Orientation.signs 25 0x65bab5909540b6739053b781b74095409140b184b084b193905353414031b384917486727632437180715071327097407310)) = box27658_5_gram146_run0 := by decide +kernel

private theorem box27658_5_gram146_run : box27658_5_gram144_right.bind (run row27658Orientation.signs 25 0x65bab5909540b6739053b781b74095409140b184b084b193905353414031b384917486727632437180715071327097407310) = box27658_5_gram146_run0 :=
  box27658_5_gram146_run0_eq

private def box27658_5_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram146_run0 0 0 1 7 (-67730549495234) false).map Grid.toRows)
private def box27658_5_gram146_left : Option (Grid 12) := box27658_5_gram146_leftRows.map Grid.ofRows
private theorem box27658_5_gram146_left_eq : splitChild? row27658Orientation.signs box27658_5_gram146_run0 0 0 1 7 (-67730549495234) false = box27658_5_gram146_left := by decide +kernel

private def box27658_5_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram146_run0 0 0 1 7 (-67730549495234) true).map Grid.toRows)
private def box27658_5_gram146_right : Option (Grid 12) := box27658_5_gram146_rightRows.map Grid.ofRows
private theorem box27658_5_gram146_right_eq : splitChild? row27658Orientation.signs box27658_5_gram146_run0 0 0 1 7 (-67730549495234) true = box27658_5_gram146_right := by decide +kernel

private def box27658_5_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram146_left.bind (run row27658Orientation.signs 32 0xb076b6a5b765b593b683b083b763765363526052b7818671954065ba86b961b9b5a6b376b176b6a598759174b67390536532b78153414031b59098409740954065bab384b184b0846174b67361739053763285718471547143718071507132707310))).map Grid.toRows)
private def box27658_5_gram147_run0 : Option (Grid 12) := box27658_5_gram147_run0Rows.map Grid.ofRows
private theorem box27658_5_gram147_run0_eq : (box27658_5_gram146_left.bind (run row27658Orientation.signs 32 0xb076b6a5b765b593b683b083b763765363526052b7818671954065ba86b961b9b5a6b376b176b6a598759174b67390536532b78153414031b59098409740954065bab384b184b0846174b67361739053763285718471547143718071507132707310)) = box27658_5_gram147_run0 := by decide +kernel

private def box27658_5_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram147_run0.bind (run row27658Orientation.signs 17 0xb076b6a5b765b593b683b083b763765363526052b7818671954065ba86b961b9b5a6))).map Grid.toRows)
private def box27658_5_gram147_run32 : Option (Grid 12) := box27658_5_gram147_run32Rows.map Grid.ofRows
private theorem box27658_5_gram147_run32_eq : (box27658_5_gram147_run0.bind (run row27658Orientation.signs 17 0xb076b6a5b765b593b683b083b763765363526052b7818671954065ba86b961b9b5a6)) = box27658_5_gram147_run32 := by decide +kernel

private theorem box27658_5_gram147_run : box27658_5_gram146_left.bind (run row27658Orientation.signs 49 0xb076b6a5b765b593b683b083b763765363526052b7818671954065ba86b961b9b5a6b376b176b6a598759174b67390536532b78153414031b59098409740954065bab384b184b0846174b67361739053763285718471547143718071507132707310) = box27658_5_gram147_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0xb076b6a5b765b593b683b083b763765363526052b7818671954065ba86b961b9b5a6b376b176b6a598759174b67390536532b78153414031b59098409740954065bab384b184b0846174b67361739053763285718471547143718071507132707310 box27658_5_gram147_run0_eq (box27658_5_gram147_run32_eq)

def box27658_5_gram147 : Tree 12 := .close 49 0xb076b6a5b765b593b683b083b763765363526052b7818671954065ba86b961b9b5a6b376b176b6a598759174b67390536532b78153414031b59098409740954065bab384b184b0846174b67361739053763285718471547143718071507132707310
private theorem box27658_5_gram147_checked : box27658_5_gram147.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram146_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram147_run (by decide +kernel)

private def box27658_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram146_right.bind (run row27658Orientation.signs 23 0x81b6b186b176b6a586756175b593867165ba86b9b5a6b376b6a59875b6736173985376326532b781857132707310))).map Grid.toRows)
private def box27658_5_gram148_run0 : Option (Grid 12) := box27658_5_gram148_run0Rows.map Grid.ofRows
private theorem box27658_5_gram148_run0_eq : (box27658_5_gram146_right.bind (run row27658Orientation.signs 23 0x81b6b186b176b6a586756175b593867165ba86b9b5a6b376b6a59875b6736173985376326532b781857132707310)) = box27658_5_gram148_run0 := by decide +kernel

private theorem box27658_5_gram148_run : box27658_5_gram146_right.bind (run row27658Orientation.signs 23 0x81b6b186b176b6a586756175b593867165ba86b9b5a6b376b6a59875b6736173985376326532b781857132707310) = box27658_5_gram148_run0 :=
  box27658_5_gram148_run0_eq

def box27658_5_gram148 : Tree 12 := .close 23 0x81b6b186b176b6a586756175b593867165ba86b9b5a6b376b6a59875b6736173985376326532b781857132707310
private theorem box27658_5_gram148_checked : box27658_5_gram148.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram146_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram148_run (by decide +kernel)

def box27658_5_gram146 : Tree 12 := .split 25 0x65bab5909540b6739053b781b74095409140b184b084b193905353414031b384917486727632437180715071327097407310 1 7 (-67730549495234) box27658_5_gram147 box27658_5_gram148
private theorem box27658_5_gram146_checked : box27658_5_gram146.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram144_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram146_run box27658_5_gram146_left_eq box27658_5_gram146_right_eq box27658_5_gram147_checked box27658_5_gram148_checked

def box27658_5_gram144 : Tree 12 := .split 14 0x91749740b38490534350954091409053534140314350547143715071 0 7 (130027239941000) box27658_5_gram145 box27658_5_gram146
private theorem box27658_5_gram144_checked : box27658_5_gram144.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram138_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram144_run box27658_5_gram144_left_eq box27658_5_gram144_right_eq box27658_5_gram145_checked box27658_5_gram146_checked

def box27658_5_gram138 : Tree 12 := .split 7 0x5341403143509540b08380715071 1 7 (-70778809965511) box27658_5_gram139 box27658_5_gram144
private theorem box27658_5_gram138_checked : box27658_5_gram138.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram132_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram138_run box27658_5_gram138_left_eq box27658_5_gram138_right_eq box27658_5_gram139_checked box27658_5_gram144_checked

def box27658_5_gram132 : Tree 12 := .split 7 0xb384435095405471437180715071 0 7 (124182835430299) box27658_5_gram133 box27658_5_gram138
private theorem box27658_5_gram132_checked : box27658_5_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram131_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram132_run box27658_5_gram132_left_eq box27658_5_gram132_right_eq box27658_5_gram133_checked box27658_5_gram138_checked

private def box27658_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram131_right.bind (run row27658Orientation.signs 4 0x7154547171545471))).map Grid.toRows)
private def box27658_5_gram149_run0 : Option (Grid 12) := box27658_5_gram149_run0Rows.map Grid.ofRows
private theorem box27658_5_gram149_run0_eq : (box27658_5_gram131_right.bind (run row27658Orientation.signs 4 0x7154547171545471)) = box27658_5_gram149_run0 := by decide +kernel

private theorem box27658_5_gram149_run : box27658_5_gram131_right.bind (run row27658Orientation.signs 4 0x7154547171545471) = box27658_5_gram149_run0 :=
  box27658_5_gram149_run0_eq

def box27658_5_gram149 : Tree 12 := .close 4 0x7154547171545471
private theorem box27658_5_gram149_checked : box27658_5_gram149.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram131_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram149_run (by decide +kernel)

def box27658_5_gram131 : Tree 12 := .split 0 0x0 1 7 (-64682289024957) box27658_5_gram132 box27658_5_gram149
private theorem box27658_5_gram131_checked : box27658_5_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram130_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram131_run box27658_5_gram131_left_eq box27658_5_gram131_right_eq box27658_5_gram132_checked box27658_5_gram149_checked

private def box27658_5_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram130_right.bind (run row27658Orientation.signs 4 0xb0837653b3848071))).map Grid.toRows)
private def box27658_5_gram150_run0 : Option (Grid 12) := box27658_5_gram150_run0Rows.map Grid.ofRows
private theorem box27658_5_gram150_run0_eq : (box27658_5_gram130_right.bind (run row27658Orientation.signs 4 0xb0837653b3848071)) = box27658_5_gram150_run0 := by decide +kernel

private theorem box27658_5_gram150_run : box27658_5_gram130_right.bind (run row27658Orientation.signs 4 0xb0837653b3848071) = box27658_5_gram150_run0 :=
  box27658_5_gram150_run0_eq

private def box27658_5_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram150_run0 0 0 1 7 (-64682289024957) false).map Grid.toRows)
private def box27658_5_gram150_left : Option (Grid 12) := box27658_5_gram150_leftRows.map Grid.ofRows
private theorem box27658_5_gram150_left_eq : splitChild? row27658Orientation.signs box27658_5_gram150_run0 0 0 1 7 (-64682289024957) false = box27658_5_gram150_left := by decide +kernel

private def box27658_5_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram150_run0 0 0 1 7 (-64682289024957) true).map Grid.toRows)
private def box27658_5_gram150_right : Option (Grid 12) := box27658_5_gram150_rightRows.map Grid.ofRows
private theorem box27658_5_gram150_right_eq : splitChild? row27658Orientation.signs box27658_5_gram150_run0 0 0 1 7 (-64682289024957) true = box27658_5_gram150_right := by decide +kernel

private def box27658_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram150_left.bind (run row27658Orientation.signs 25 0xb59098409540b184b084b1939053915095409140b38490535341403143509540867276325471437180715071407132707310))).map Grid.toRows)
private def box27658_5_gram151_run0 : Option (Grid 12) := box27658_5_gram151_run0Rows.map Grid.ofRows
private theorem box27658_5_gram151_run0_eq : (box27658_5_gram150_left.bind (run row27658Orientation.signs 25 0xb59098409540b184b084b1939053915095409140b38490535341403143509540867276325471437180715071407132707310)) = box27658_5_gram151_run0 := by decide +kernel

private theorem box27658_5_gram151_run : box27658_5_gram150_left.bind (run row27658Orientation.signs 25 0xb59098409540b184b084b1939053915095409140b38490535341403143509540867276325471437180715071407132707310) = box27658_5_gram151_run0 :=
  box27658_5_gram151_run0_eq

private def box27658_5_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram151_run0 0 0 0 7 (147560453473102) false).map Grid.toRows)
private def box27658_5_gram151_left : Option (Grid 12) := box27658_5_gram151_leftRows.map Grid.ofRows
private theorem box27658_5_gram151_left_eq : splitChild? row27658Orientation.signs box27658_5_gram151_run0 0 0 0 7 (147560453473102) false = box27658_5_gram151_left := by decide +kernel

private def box27658_5_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram151_run0 0 0 0 7 (147560453473102) true).map Grid.toRows)
private def box27658_5_gram151_right : Option (Grid 12) := box27658_5_gram151_rightRows.map Grid.ofRows
private theorem box27658_5_gram151_right_eq : splitChild? row27658Orientation.signs box27658_5_gram151_run0 0 0 0 7 (147560453473102) true = box27658_5_gram151_right := by decide +kernel

private def box27658_5_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram151_left.bind (run row27658Orientation.signs 14 0xb6a565bab69565bab69565bab695b3847632653243713270b7407310))).map Grid.toRows)
private def box27658_5_gram152_run0 : Option (Grid 12) := box27658_5_gram152_run0Rows.map Grid.ofRows
private theorem box27658_5_gram152_run0_eq : (box27658_5_gram151_left.bind (run row27658Orientation.signs 14 0xb6a565bab69565bab69565bab695b3847632653243713270b7407310)) = box27658_5_gram152_run0 := by decide +kernel

private theorem box27658_5_gram152_run : box27658_5_gram151_left.bind (run row27658Orientation.signs 14 0xb6a565bab69565bab69565bab695b3847632653243713270b7407310) = box27658_5_gram152_run0 :=
  box27658_5_gram152_run0_eq

private def box27658_5_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram152_run0 0 0 1 7 (-70778809965511) false).map Grid.toRows)
private def box27658_5_gram152_left : Option (Grid 12) := box27658_5_gram152_leftRows.map Grid.ofRows
private theorem box27658_5_gram152_left_eq : splitChild? row27658Orientation.signs box27658_5_gram152_run0 0 0 1 7 (-70778809965511) false = box27658_5_gram152_left := by decide +kernel

private def box27658_5_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram152_run0 0 0 1 7 (-70778809965511) true).map Grid.toRows)
private def box27658_5_gram152_right : Option (Grid 12) := box27658_5_gram152_rightRows.map Grid.ofRows
private theorem box27658_5_gram152_right_eq : splitChild? row27658Orientation.signs box27658_5_gram152_run0 0 0 1 7 (-70778809965511) true = box27658_5_gram152_right := by decide +kernel

private def box27658_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram152_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_5_gram153_run0 : Option (Grid 12) := box27658_5_gram153_run0Rows.map Grid.ofRows
private theorem box27658_5_gram153_run0_eq : (box27658_5_gram152_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_5_gram153_run0 := by decide +kernel

private theorem box27658_5_gram153_run : box27658_5_gram152_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_5_gram153_run0 :=
  box27658_5_gram153_run0_eq

def box27658_5_gram153 : Tree 12 := .close 1 0x7210
private theorem box27658_5_gram153_checked : box27658_5_gram153.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram152_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram153_run (by decide +kernel)

private def box27658_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram152_right.bind (run row27658Orientation.signs 21 0xb186b176b6a586756175653286715341b590954065ba86b9b673617398539053b7818571547143715071))).map Grid.toRows)
private def box27658_5_gram154_run0 : Option (Grid 12) := box27658_5_gram154_run0Rows.map Grid.ofRows
private theorem box27658_5_gram154_run0_eq : (box27658_5_gram152_right.bind (run row27658Orientation.signs 21 0xb186b176b6a586756175653286715341b590954065ba86b9b673617398539053b7818571547143715071)) = box27658_5_gram154_run0 := by decide +kernel

private theorem box27658_5_gram154_run : box27658_5_gram152_right.bind (run row27658Orientation.signs 21 0xb186b176b6a586756175653286715341b590954065ba86b9b673617398539053b7818571547143715071) = box27658_5_gram154_run0 :=
  box27658_5_gram154_run0_eq

def box27658_5_gram154 : Tree 12 := .close 21 0xb186b176b6a586756175653286715341b590954065ba86b9b673617398539053b7818571547143715071
private theorem box27658_5_gram154_checked : box27658_5_gram154.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram152_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram154_run (by decide +kernel)

def box27658_5_gram152 : Tree 12 := .split 14 0xb6a565bab69565bab69565bab695b3847632653243713270b7407310 1 7 (-70778809965511) box27658_5_gram153 box27658_5_gram154
private theorem box27658_5_gram152_checked : box27658_5_gram152.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram151_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram152_run box27658_5_gram152_left_eq box27658_5_gram152_right_eq box27658_5_gram153_checked box27658_5_gram154_checked

private def box27658_5_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram151_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_5_gram155_run0 : Option (Grid 12) := box27658_5_gram155_run0Rows.map Grid.ofRows
private theorem box27658_5_gram155_run0_eq : (box27658_5_gram151_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_5_gram155_run0 := by decide +kernel

private theorem box27658_5_gram155_run : box27658_5_gram151_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_5_gram155_run0 :=
  box27658_5_gram155_run0_eq

def box27658_5_gram155 : Tree 12 := .close 1 0x7210
private theorem box27658_5_gram155_checked : box27658_5_gram155.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram151_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram155_run (by decide +kernel)

def box27658_5_gram151 : Tree 12 := .split 25 0xb59098409540b184b084b1939053915095409140b38490535341403143509540867276325471437180715071407132707310 0 7 (147560453473102) box27658_5_gram152 box27658_5_gram155
private theorem box27658_5_gram151_checked : box27658_5_gram151.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram150_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram151_run box27658_5_gram151_left_eq box27658_5_gram151_right_eq box27658_5_gram152_checked box27658_5_gram155_checked

private def box27658_5_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram150_right.bind (run row27658Orientation.signs 4 0x7154547171545471))).map Grid.toRows)
private def box27658_5_gram156_run0 : Option (Grid 12) := box27658_5_gram156_run0Rows.map Grid.ofRows
private theorem box27658_5_gram156_run0_eq : (box27658_5_gram150_right.bind (run row27658Orientation.signs 4 0x7154547171545471)) = box27658_5_gram156_run0 := by decide +kernel

private theorem box27658_5_gram156_run : box27658_5_gram150_right.bind (run row27658Orientation.signs 4 0x7154547171545471) = box27658_5_gram156_run0 :=
  box27658_5_gram156_run0_eq

def box27658_5_gram156 : Tree 12 := .close 4 0x7154547171545471
private theorem box27658_5_gram156_checked : box27658_5_gram156.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram150_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram156_run (by decide +kernel)

def box27658_5_gram150 : Tree 12 := .split 4 0xb0837653b3848071 1 7 (-64682289024957) box27658_5_gram151 box27658_5_gram156
private theorem box27658_5_gram150_checked : box27658_5_gram150.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram130_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram150_run box27658_5_gram150_left_eq box27658_5_gram150_right_eq box27658_5_gram151_checked box27658_5_gram156_checked

def box27658_5_gram130 : Tree 12 := .split 0 0x0 0 7 (135871644451701) box27658_5_gram131 box27658_5_gram150
private theorem box27658_5_gram130_checked : box27658_5_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram129_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram130_run box27658_5_gram130_left_eq box27658_5_gram130_right_eq box27658_5_gram131_checked box27658_5_gram150_checked

private def box27658_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram129_right.bind (run row27658Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27658_5_gram157_run0 : Option (Grid 12) := box27658_5_gram157_run0Rows.map Grid.ofRows
private theorem box27658_5_gram157_run0_eq : (box27658_5_gram129_right.bind (run row27658Orientation.signs 1 0x7541)) = box27658_5_gram157_run0 := by decide +kernel

private theorem box27658_5_gram157_run : box27658_5_gram129_right.bind (run row27658Orientation.signs 1 0x7541) = box27658_5_gram157_run0 :=
  box27658_5_gram157_run0_eq

def box27658_5_gram157 : Tree 12 := .close 1 0x7541
private theorem box27658_5_gram157_checked : box27658_5_gram157.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram129_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram157_run (by decide +kernel)

def box27658_5_gram129 : Tree 12 := .split 0 0x0 1 7 (-52489247143849) box27658_5_gram130 box27658_5_gram157
private theorem box27658_5_gram129_checked : box27658_5_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram128_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram129_run box27658_5_gram129_left_eq box27658_5_gram129_right_eq box27658_5_gram130_checked box27658_5_gram157_checked

private def box27658_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram128_right.bind (run row27658Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27658_5_gram158_run0 : Option (Grid 12) := box27658_5_gram158_run0Rows.map Grid.ofRows
private theorem box27658_5_gram158_run0_eq : (box27658_5_gram128_right.bind (run row27658Orientation.signs 1 0x5470)) = box27658_5_gram158_run0 := by decide +kernel

private theorem box27658_5_gram158_run : box27658_5_gram128_right.bind (run row27658Orientation.signs 1 0x5470) = box27658_5_gram158_run0 :=
  box27658_5_gram158_run0_eq

def box27658_5_gram158 : Tree 12 := .close 1 0x5470
private theorem box27658_5_gram158_checked : box27658_5_gram158.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram128_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram158_run (by decide +kernel)

def box27658_5_gram128 : Tree 12 := .split 3 0x715485415471 0 7 (159249262494504) box27658_5_gram129 box27658_5_gram158
theorem box27658_5_gram128_checked : box27658_5_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram106_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram128_run box27658_5_gram128_left_eq box27658_5_gram128_right_eq box27658_5_gram129_checked box27658_5_gram158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

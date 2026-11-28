module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

/-! # Gram checks for row 27658 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_3_gram25_run : box27658_3_gram24_left.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram24_left :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram24_left

private def box27658_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram24_left 0 0 1 7 (-115953165081649) false).map Grid.toRows)
private def box27658_3_gram25_left : Option (Grid 12) := box27658_3_gram25_leftRows.map Grid.ofRows
private theorem box27658_3_gram25_left_eq : splitChild? row27658Orientation.signs box27658_3_gram24_left 0 0 1 7 (-115953165081649) false = box27658_3_gram25_left := by decide +kernel

private def box27658_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram24_left 0 0 1 7 (-115953165081649) true).map Grid.toRows)
private def box27658_3_gram25_right : Option (Grid 12) := box27658_3_gram25_rightRows.map Grid.ofRows
private theorem box27658_3_gram25_right_eq : splitChild? row27658Orientation.signs box27658_3_gram24_left 0 0 1 7 (-115953165081649) true = box27658_3_gram25_right := by decide +kernel

private def box27658_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram25_left.bind (run row27658Orientation.signs 8 0x8541b384547143718071507143707310))).map Grid.toRows)
private def box27658_3_gram26_run0 : Option (Grid 12) := box27658_3_gram26_run0Rows.map Grid.ofRows
private theorem box27658_3_gram26_run0_eq : (box27658_3_gram25_left.bind (run row27658Orientation.signs 8 0x8541b384547143718071507143707310)) = box27658_3_gram26_run0 := by decide +kernel

private theorem box27658_3_gram26_run : box27658_3_gram25_left.bind (run row27658Orientation.signs 8 0x8541b384547143718071507143707310) = box27658_3_gram26_run0 :=
  box27658_3_gram26_run0_eq

private def box27658_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram26_run0 0 0 0 7 (75714940659642) false).map Grid.toRows)
private def box27658_3_gram26_left : Option (Grid 12) := box27658_3_gram26_leftRows.map Grid.ofRows
private theorem box27658_3_gram26_left_eq : splitChild? row27658Orientation.signs box27658_3_gram26_run0 0 0 0 7 (75714940659642) false = box27658_3_gram26_left := by decide +kernel

private def box27658_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram26_run0 0 0 0 7 (75714940659642) true).map Grid.toRows)
private def box27658_3_gram26_right : Option (Grid 12) := box27658_3_gram26_rightRows.map Grid.ofRows
private theorem box27658_3_gram26_right_eq : splitChild? row27658Orientation.signs box27658_3_gram26_run0 0 0 0 7 (75714940659642) true = box27658_3_gram26_right := by decide +kernel

private def box27658_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram26_left.bind (run row27658Orientation.signs 25 0x9740403143709073507340314370974040515341403150214370b5402130b084b08391738073867276324031437032707310))).map Grid.toRows)
private def box27658_3_gram27_run0 : Option (Grid 12) := box27658_3_gram27_run0Rows.map Grid.ofRows
private theorem box27658_3_gram27_run0_eq : (box27658_3_gram26_left.bind (run row27658Orientation.signs 25 0x9740403143709073507340314370974040515341403150214370b5402130b084b08391738073867276324031437032707310)) = box27658_3_gram27_run0 := by decide +kernel

private theorem box27658_3_gram27_run : box27658_3_gram26_left.bind (run row27658Orientation.signs 25 0x9740403143709073507340314370974040515341403150214370b5402130b084b08391738073867276324031437032707310) = box27658_3_gram27_run0 :=
  box27658_3_gram27_run0_eq

private def box27658_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram27_run0 0 0 1 7 (-122007529770972) false).map Grid.toRows)
private def box27658_3_gram27_left : Option (Grid 12) := box27658_3_gram27_leftRows.map Grid.ofRows
private theorem box27658_3_gram27_left_eq : splitChild? row27658Orientation.signs box27658_3_gram27_run0 0 0 1 7 (-122007529770972) false = box27658_3_gram27_left := by decide +kernel

private def box27658_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram27_run0 0 0 1 7 (-122007529770972) true).map Grid.toRows)
private def box27658_3_gram27_right : Option (Grid 12) := box27658_3_gram27_rightRows.map Grid.ofRows
private theorem box27658_3_gram27_right_eq : splitChild? row27658Orientation.signs box27658_3_gram27_run0 0 0 1 7 (-122007529770972) true = box27658_3_gram27_right := by decide +kernel

private def box27658_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram27_left.bind (run row27658Orientation.signs 32 0x6397b296b6a576329270974065ba639790739740b540b184b084b193657391524051534140319540a175b3849073807376325471437180715071927032707310))).map Grid.toRows)
private def box27658_3_gram28_run0 : Option (Grid 12) := box27658_3_gram28_run0Rows.map Grid.ofRows
private theorem box27658_3_gram28_run0_eq : (box27658_3_gram27_left.bind (run row27658Orientation.signs 32 0x6397b296b6a576329270974065ba639790739740b540b184b084b193657391524051534140319540a175b3849073807376325471437180715071927032707310)) = box27658_3_gram28_run0 := by decide +kernel

private theorem box27658_3_gram28_run : box27658_3_gram27_left.bind (run row27658Orientation.signs 32 0x6397b296b6a576329270974065ba639790739740b540b184b084b193657391524051534140319540a175b3849073807376325471437180715071927032707310) = box27658_3_gram28_run0 :=
  box27658_3_gram28_run0_eq

private def box27658_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram28_run0 0 0 0 7 (69826273109342) false).map Grid.toRows)
private def box27658_3_gram28_left : Option (Grid 12) := box27658_3_gram28_leftRows.map Grid.ofRows
private theorem box27658_3_gram28_left_eq : splitChild? row27658Orientation.signs box27658_3_gram28_run0 0 0 0 7 (69826273109342) false = box27658_3_gram28_left := by decide +kernel

private def box27658_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram28_run0 0 0 0 7 (69826273109342) true).map Grid.toRows)
private def box27658_3_gram28_right : Option (Grid 12) := box27658_3_gram28_rightRows.map Grid.ofRows
private theorem box27658_3_gram28_right_eq : splitChild? row27658Orientation.signs box27658_3_gram28_run0 0 0 0 7 (69826273109342) true = box27658_3_gram28_right := by decide +kernel

private def box27658_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram28_left.bind (run row27658Orientation.signs 32 0x65bab5a6b6a5b593b683b3526532b281b2615341b62186218270b54095406397b296b6a5b08490738073b152763265326132b28143718271527150714071b29092703270217097407310))).map Grid.toRows)
private def box27658_3_gram29_run0 : Option (Grid 12) := box27658_3_gram29_run0Rows.map Grid.ofRows
private theorem box27658_3_gram29_run0_eq : (box27658_3_gram28_left.bind (run row27658Orientation.signs 32 0x65bab5a6b6a5b593b683b3526532b281b2615341b62186218270b54095406397b296b6a5b08490738073b152763265326132b28143718271527150714071b29092703270217097407310)) = box27658_3_gram29_run0 := by decide +kernel

private def box27658_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram29_run0.bind (run row27658Orientation.signs 5 0x65bab5a6b6a5b593b683))).map Grid.toRows)
private def box27658_3_gram29_run32 : Option (Grid 12) := box27658_3_gram29_run32Rows.map Grid.ofRows
private theorem box27658_3_gram29_run32_eq : (box27658_3_gram29_run0.bind (run row27658Orientation.signs 5 0x65bab5a6b6a5b593b683)) = box27658_3_gram29_run32 := by decide +kernel

private theorem box27658_3_gram29_run : box27658_3_gram28_left.bind (run row27658Orientation.signs 37 0x65bab5a6b6a5b593b683b3526532b281b2615341b62186218270b54095406397b296b6a5b08490738073b152763265326132b28143718271527150714071b29092703270217097407310) = box27658_3_gram29_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x65bab5a6b6a5b593b683b3526532b281b2615341b62186218270b54095406397b296b6a5b08490738073b152763265326132b28143718271527150714071b29092703270217097407310 box27658_3_gram29_run0_eq (box27658_3_gram29_run32_eq)

def box27658_3_gram29 : Tree 12 := .close 37 0x65bab5a6b6a5b593b683b3526532b281b2615341b62186218270b54095406397b296b6a5b08490738073b152763265326132b28143718271527150714071b29092703270217097407310
private theorem box27658_3_gram29_checked : box27658_3_gram29.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram29_run (by decide +kernel)

private def box27658_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram28_right.bind (run row27658Orientation.signs 24 0x65a36573a35276325341a321a3b96397a9b6b6a5a265a165b38465735273617376324371a35153414370327097407310))).map Grid.toRows)
private def box27658_3_gram30_run0 : Option (Grid 12) := box27658_3_gram30_run0Rows.map Grid.ofRows
private theorem box27658_3_gram30_run0_eq : (box27658_3_gram28_right.bind (run row27658Orientation.signs 24 0x65a36573a35276325341a321a3b96397a9b6b6a5a265a165b38465735273617376324371a35153414370327097407310)) = box27658_3_gram30_run0 := by decide +kernel

private theorem box27658_3_gram30_run : box27658_3_gram28_right.bind (run row27658Orientation.signs 24 0x65a36573a35276325341a321a3b96397a9b6b6a5a265a165b38465735273617376324371a35153414370327097407310) = box27658_3_gram30_run0 :=
  box27658_3_gram30_run0_eq

def box27658_3_gram30 : Tree 12 := .close 24 0x65a36573a35276325341a321a3b96397a9b6b6a5a265a165b38465735273617376324371a35153414370327097407310
private theorem box27658_3_gram30_checked : box27658_3_gram30.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram30_run (by decide +kernel)

def box27658_3_gram28 : Tree 12 := .split 32 0x6397b296b6a576329270974065ba639790739740b540b184b084b193657391524051534140319540a175b3849073807376325471437180715071927032707310 0 7 (69826273109342) box27658_3_gram29 box27658_3_gram30
private theorem box27658_3_gram28_checked : box27658_3_gram28.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram28_run box27658_3_gram28_left_eq box27658_3_gram28_right_eq box27658_3_gram29_checked box27658_3_gram30_checked

private def box27658_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram27_right.bind (run row27658Orientation.signs 32 0xb254b253b5a2b2a1b281a296b2a5a952b152a1529270a9509540a296b2a59073a0529270a95097409540a2969073b2815341b2909270a95097409540b584b184b084b19390739152425140519270917097409540b3849073a05285715471437182715271507140714051502121707310))).map Grid.toRows)
private def box27658_3_gram31_run0 : Option (Grid 12) := box27658_3_gram31_run0Rows.map Grid.ofRows
private theorem box27658_3_gram31_run0_eq : (box27658_3_gram27_right.bind (run row27658Orientation.signs 32 0xb254b253b5a2b2a1b281a296b2a5a952b152a1529270a9509540a296b2a59073a0529270a95097409540a2969073b2815341b2909270a95097409540b584b184b084b19390739152425140519270917097409540b3849073a05285715471437182715271507140714051502121707310)) = box27658_3_gram31_run0 := by decide +kernel

private def box27658_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram31_run0.bind (run row27658Orientation.signs 24 0xb254b253b5a2b2a1b281a296b2a5a952b152a1529270a9509540a296b2a59073a0529270a95097409540a2969073b281))).map Grid.toRows)
private def box27658_3_gram31_run32 : Option (Grid 12) := box27658_3_gram31_run32Rows.map Grid.ofRows
private theorem box27658_3_gram31_run32_eq : (box27658_3_gram31_run0.bind (run row27658Orientation.signs 24 0xb254b253b5a2b2a1b281a296b2a5a952b152a1529270a9509540a296b2a59073a0529270a95097409540a2969073b281)) = box27658_3_gram31_run32 := by decide +kernel

private theorem box27658_3_gram31_run : box27658_3_gram27_right.bind (run row27658Orientation.signs 56 0xb254b253b5a2b2a1b281a296b2a5a952b152a1529270a9509540a296b2a59073a0529270a95097409540a2969073b2815341b2909270a95097409540b584b184b084b19390739152425140519270917097409540b3849073a05285715471437182715271507140714051502121707310) = box27658_3_gram31_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0xb254b253b5a2b2a1b281a296b2a5a952b152a1529270a9509540a296b2a59073a0529270a95097409540a2969073b2815341b2909270a95097409540b584b184b084b19390739152425140519270917097409540b3849073a05285715471437182715271507140714051502121707310 box27658_3_gram31_run0_eq (box27658_3_gram31_run32_eq)

def box27658_3_gram31 : Tree 12 := .close 56 0xb254b253b5a2b2a1b281a296b2a5a952b152a1529270a9509540a296b2a59073a0529270a95097409540a2969073b2815341b2909270a95097409540b584b184b084b19390739152425140519270917097409540b3849073a05285715471437182715271507140714051502121707310
private theorem box27658_3_gram31_checked : box27658_3_gram31.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram31_run (by decide +kernel)

def box27658_3_gram27 : Tree 12 := .split 25 0x9740403143709073507340314370974040515341403150214370b5402130b084b08391738073867276324031437032707310 1 7 (-122007529770972) box27658_3_gram28 box27658_3_gram31
private theorem box27658_3_gram27_checked : box27658_3_gram27.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram27_run box27658_3_gram27_left_eq box27658_3_gram27_right_eq box27658_3_gram28_checked box27658_3_gram31_checked

private def box27658_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram26_right.bind (run row27658Orientation.signs 32 0x65ba90739740b540b184b084b193917390739152a05261324051504140316170974095402130b384b08361739073807360735073763243718071507140314370327097407310))).map Grid.toRows)
private def box27658_3_gram32_run0 : Option (Grid 12) := box27658_3_gram32_run0Rows.map Grid.ofRows
private theorem box27658_3_gram32_run0_eq : (box27658_3_gram26_right.bind (run row27658Orientation.signs 32 0x65ba90739740b540b184b084b193917390739152a05261324051504140316170974095402130b384b08361739073807360735073763243718071507140314370327097407310)) = box27658_3_gram32_run0 := by decide +kernel

private def box27658_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram32_run0.bind (run row27658Orientation.signs 3 0x65ba90739740))).map Grid.toRows)
private def box27658_3_gram32_run32 : Option (Grid 12) := box27658_3_gram32_run32Rows.map Grid.ofRows
private theorem box27658_3_gram32_run32_eq : (box27658_3_gram32_run0.bind (run row27658Orientation.signs 3 0x65ba90739740)) = box27658_3_gram32_run32 := by decide +kernel

private theorem box27658_3_gram32_run : box27658_3_gram26_right.bind (run row27658Orientation.signs 35 0x65ba90739740b540b184b084b193917390739152a05261324051504140316170974095402130b384b08361739073807360735073763243718071507140314370327097407310) = box27658_3_gram32_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x65ba90739740b540b184b084b193917390739152a05261324051504140316170974095402130b384b08361739073807360735073763243718071507140314370327097407310 box27658_3_gram32_run0_eq (box27658_3_gram32_run32_eq)

private def box27658_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram32_run32 0 0 1 7 (-122007529770972) false).map Grid.toRows)
private def box27658_3_gram32_left : Option (Grid 12) := box27658_3_gram32_leftRows.map Grid.ofRows
private theorem box27658_3_gram32_left_eq : splitChild? row27658Orientation.signs box27658_3_gram32_run32 0 0 1 7 (-122007529770972) false = box27658_3_gram32_left := by decide +kernel

private def box27658_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram32_run32 0 0 1 7 (-122007529770972) true).map Grid.toRows)
private def box27658_3_gram32_right : Option (Grid 12) := box27658_3_gram32_rightRows.map Grid.ofRows
private theorem box27658_3_gram32_right_eq : splitChild? row27658Orientation.signs box27658_3_gram32_run32 0 0 1 7 (-122007529770972) true = box27658_3_gram32_right := by decide +kernel

private def box27658_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram32_left.bind (run row27658Orientation.signs 21 0x65a36573a3527632a261a3515341a3b96397a9b6b6a5a165b38465735273763243715341437032707310))).map Grid.toRows)
private def box27658_3_gram33_run0 : Option (Grid 12) := box27658_3_gram33_run0Rows.map Grid.ofRows
private theorem box27658_3_gram33_run0_eq : (box27658_3_gram32_left.bind (run row27658Orientation.signs 21 0x65a36573a3527632a261a3515341a3b96397a9b6b6a5a165b38465735273763243715341437032707310)) = box27658_3_gram33_run0 := by decide +kernel

private theorem box27658_3_gram33_run : box27658_3_gram32_left.bind (run row27658Orientation.signs 21 0x65a36573a3527632a261a3515341a3b96397a9b6b6a5a165b38465735273763243715341437032707310) = box27658_3_gram33_run0 :=
  box27658_3_gram33_run0_eq

def box27658_3_gram33 : Tree 12 := .close 21 0x65a36573a3527632a261a3515341a3b96397a9b6b6a5a165b38465735273763243715341437032707310
private theorem box27658_3_gram33_checked : box27658_3_gram33.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram33_run (by decide +kernel)

private def box27658_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram32_right.bind (run row27658Orientation.signs 32 0xb2a1b2818271b1a7a796a296b7a5b2a5b1a5a975a175a763a753a3527632a321a3b96397a9b6a296b6a5a1652174b5936532a351b29092704270a9509740954065baa9b6b6a5a165b59365735273425140515341504140319540b384547143715071))).map Grid.toRows)
private def box27658_3_gram34_run0 : Option (Grid 12) := box27658_3_gram34_run0Rows.map Grid.ofRows
private theorem box27658_3_gram34_run0_eq : (box27658_3_gram32_right.bind (run row27658Orientation.signs 32 0xb2a1b2818271b1a7a796a296b7a5b2a5b1a5a975a175a763a753a3527632a321a3b96397a9b6a296b6a5a1652174b5936532a351b29092704270a9509740954065baa9b6b6a5a165b59365735273425140515341504140319540b384547143715071)) = box27658_3_gram34_run0 := by decide +kernel

private def box27658_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram34_run0.bind (run row27658Orientation.signs 17 0xb2a1b2818271b1a7a796a296b7a5b2a5b1a5a975a175a763a753a3527632a321a3b9))).map Grid.toRows)
private def box27658_3_gram34_run32 : Option (Grid 12) := box27658_3_gram34_run32Rows.map Grid.ofRows
private theorem box27658_3_gram34_run32_eq : (box27658_3_gram34_run0.bind (run row27658Orientation.signs 17 0xb2a1b2818271b1a7a796a296b7a5b2a5b1a5a975a175a763a753a3527632a321a3b9)) = box27658_3_gram34_run32 := by decide +kernel

private theorem box27658_3_gram34_run : box27658_3_gram32_right.bind (run row27658Orientation.signs 49 0xb2a1b2818271b1a7a796a296b7a5b2a5b1a5a975a175a763a753a3527632a321a3b96397a9b6a296b6a5a1652174b5936532a351b29092704270a9509740954065baa9b6b6a5a165b59365735273425140515341504140319540b384547143715071) = box27658_3_gram34_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0xb2a1b2818271b1a7a796a296b7a5b2a5b1a5a975a175a763a753a3527632a321a3b96397a9b6a296b6a5a1652174b5936532a351b29092704270a9509740954065baa9b6b6a5a165b59365735273425140515341504140319540b384547143715071 box27658_3_gram34_run0_eq (box27658_3_gram34_run32_eq)

def box27658_3_gram34 : Tree 12 := .close 49 0xb2a1b2818271b1a7a796a296b7a5b2a5b1a5a975a175a763a753a3527632a321a3b96397a9b6a296b6a5a1652174b5936532a351b29092704270a9509740954065baa9b6b6a5a165b59365735273425140515341504140319540b384547143715071
private theorem box27658_3_gram34_checked : box27658_3_gram34.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram34_run (by decide +kernel)

def box27658_3_gram32 : Tree 12 := .split 35 0x65ba90739740b540b184b084b193917390739152a05261324051504140316170974095402130b384b08361739073807360735073763243718071507140314370327097407310 1 7 (-122007529770972) box27658_3_gram33 box27658_3_gram34
private theorem box27658_3_gram32_checked : box27658_3_gram32.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram32_run box27658_3_gram32_left_eq box27658_3_gram32_right_eq box27658_3_gram33_checked box27658_3_gram34_checked

def box27658_3_gram26 : Tree 12 := .split 8 0x8541b384547143718071507143707310 0 7 (75714940659642) box27658_3_gram27 box27658_3_gram32
private theorem box27658_3_gram26_checked : box27658_3_gram26.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram26_run box27658_3_gram26_left_eq box27658_3_gram26_right_eq box27658_3_gram27_checked box27658_3_gram32_checked

private def box27658_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram25_right.bind (run row27658Orientation.signs 2 0x91745471))).map Grid.toRows)
private def box27658_3_gram35_run0 : Option (Grid 12) := box27658_3_gram35_run0Rows.map Grid.ofRows
private theorem box27658_3_gram35_run0_eq : (box27658_3_gram25_right.bind (run row27658Orientation.signs 2 0x91745471)) = box27658_3_gram35_run0 := by decide +kernel

private theorem box27658_3_gram35_run : box27658_3_gram25_right.bind (run row27658Orientation.signs 2 0x91745471) = box27658_3_gram35_run0 :=
  box27658_3_gram35_run0_eq

private def box27658_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram35_run0 0 0 0 7 (75714940659642) false).map Grid.toRows)
private def box27658_3_gram35_left : Option (Grid 12) := box27658_3_gram35_leftRows.map Grid.ofRows
private theorem box27658_3_gram35_left_eq : splitChild? row27658Orientation.signs box27658_3_gram35_run0 0 0 0 7 (75714940659642) false = box27658_3_gram35_left := by decide +kernel

private def box27658_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram35_run0 0 0 0 7 (75714940659642) true).map Grid.toRows)
private def box27658_3_gram35_right : Option (Grid 12) := box27658_3_gram35_rightRows.map Grid.ofRows
private theorem box27658_3_gram35_right_eq : splitChild? row27658Orientation.signs box27658_3_gram35_run0 0 0 0 7 (75714940659642) true = box27658_3_gram35_right := by decide +kernel

private def box27658_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram35_left.bind (run row27658Orientation.signs 32 0x65ba6152b62165bab296b281b621b296b184b281b6909270b170b74061976097b0a5819398709170b540b0a5b540b0a5b540b0a590739740b540b0a590739740b540b0848470763261324051612032106097a0527632527150715021b29092708270217097402130b0845074b0838073769240719270327097407310))).map Grid.toRows)
private def box27658_3_gram36_run0 : Option (Grid 12) := box27658_3_gram36_run0Rows.map Grid.ofRows
private theorem box27658_3_gram36_run0_eq : (box27658_3_gram35_left.bind (run row27658Orientation.signs 32 0x65ba6152b62165bab296b281b621b296b184b281b6909270b170b74061976097b0a5819398709170b540b0a5b540b0a5b540b0a590739740b540b0a590739740b540b0848470763261324051612032106097a0527632527150715021b29092708270217097402130b0845074b0838073769240719270327097407310)) = box27658_3_gram36_run0 := by decide +kernel

private def box27658_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram36_run0.bind (run row27658Orientation.signs 30 0x65ba6152b62165bab296b281b621b296b184b281b6909270b170b74061976097b0a5819398709170b540b0a5b540b0a5b540b0a590739740b540b0a5))).map Grid.toRows)
private def box27658_3_gram36_run32 : Option (Grid 12) := box27658_3_gram36_run32Rows.map Grid.ofRows
private theorem box27658_3_gram36_run32_eq : (box27658_3_gram36_run0.bind (run row27658Orientation.signs 30 0x65ba6152b62165bab296b281b621b296b184b281b6909270b170b74061976097b0a5819398709170b540b0a5b540b0a5b540b0a590739740b540b0a5)) = box27658_3_gram36_run32 := by decide +kernel

private theorem box27658_3_gram36_run : box27658_3_gram35_left.bind (run row27658Orientation.signs 62 0x65ba6152b62165bab296b281b621b296b184b281b6909270b170b74061976097b0a5819398709170b540b0a5b540b0a5b540b0a590739740b540b0a590739740b540b0848470763261324051612032106097a0527632527150715021b29092708270217097402130b0845074b0838073769240719270327097407310) = box27658_3_gram36_run32 :=
  run_from_eq row27658Orientation.signs 32 30 0x65ba6152b62165bab296b281b621b296b184b281b6909270b170b74061976097b0a5819398709170b540b0a5b540b0a5b540b0a590739740b540b0a590739740b540b0848470763261324051612032106097a0527632527150715021b29092708270217097402130b0845074b0838073769240719270327097407310 box27658_3_gram36_run0_eq (box27658_3_gram36_run32_eq)

private def box27658_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram36_run32 0 0 1 7 (-109898800392326) false).map Grid.toRows)
private def box27658_3_gram36_left : Option (Grid 12) := box27658_3_gram36_leftRows.map Grid.ofRows
private theorem box27658_3_gram36_left_eq : splitChild? row27658Orientation.signs box27658_3_gram36_run32 0 0 1 7 (-109898800392326) false = box27658_3_gram36_left := by decide +kernel

private def box27658_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram36_run32 0 0 1 7 (-109898800392326) true).map Grid.toRows)
private def box27658_3_gram36_right : Option (Grid 12) := box27658_3_gram36_rightRows.map Grid.ofRows
private theorem box27658_3_gram36_right_eq : splitChild? row27658Orientation.signs box27658_3_gram36_run32 0 0 1 7 (-109898800392326) true = box27658_3_gram36_right := by decide +kernel

private def box27658_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram36_left.bind (run row27658Orientation.signs 25 0xa162a1526132a2b1b281b261a26182703210b1a6b6a5a165b1848193807361526532527180715341b6214370917021707310))).map Grid.toRows)
private def box27658_3_gram37_run0 : Option (Grid 12) := box27658_3_gram37_run0Rows.map Grid.ofRows
private theorem box27658_3_gram37_run0_eq : (box27658_3_gram36_left.bind (run row27658Orientation.signs 25 0xa162a1526132a2b1b281b261a26182703210b1a6b6a5a165b1848193807361526532527180715341b6214370917021707310)) = box27658_3_gram37_run0 := by decide +kernel

private theorem box27658_3_gram37_run : box27658_3_gram36_left.bind (run row27658Orientation.signs 25 0xa162a1526132a2b1b281b261a26182703210b1a6b6a5a165b1848193807361526532527180715341b6214370917021707310) = box27658_3_gram37_run0 :=
  box27658_3_gram37_run0_eq

def box27658_3_gram37 : Tree 12 := .close 25 0xa162a1526132a2b1b281b261a26182703210b1a6b6a5a165b1848193807361526532527180715341b6214370917021707310
private theorem box27658_3_gram37_checked : box27658_3_gram37.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram37_run (by decide +kernel)

private def box27658_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram36_right.bind (run row27658Orientation.signs 17 0x21b8b1a6b6a5b2a5a265a16581938273615265325271b62153213270917021707310))).map Grid.toRows)
private def box27658_3_gram38_run0 : Option (Grid 12) := box27658_3_gram38_run0Rows.map Grid.ofRows
private theorem box27658_3_gram38_run0_eq : (box27658_3_gram36_right.bind (run row27658Orientation.signs 17 0x21b8b1a6b6a5b2a5a265a16581938273615265325271b62153213270917021707310)) = box27658_3_gram38_run0 := by decide +kernel

private theorem box27658_3_gram38_run : box27658_3_gram36_right.bind (run row27658Orientation.signs 17 0x21b8b1a6b6a5b2a5a265a16581938273615265325271b62153213270917021707310) = box27658_3_gram38_run0 :=
  box27658_3_gram38_run0_eq

def box27658_3_gram38 : Tree 12 := .close 17 0x21b8b1a6b6a5b2a5a265a16581938273615265325271b62153213270917021707310
private theorem box27658_3_gram38_checked : box27658_3_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram38_run (by decide +kernel)

def box27658_3_gram36 : Tree 12 := .split 62 0x65ba6152b62165bab296b281b621b296b184b281b6909270b170b74061976097b0a5819398709170b540b0a5b540b0a5b540b0a590739740b540b0a590739740b540b0848470763261324051612032106097a0527632527150715021b29092708270217097402130b0845074b0838073769240719270327097407310 1 7 (-109898800392326) box27658_3_gram37 box27658_3_gram38
private theorem box27658_3_gram36_checked : box27658_3_gram36.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram35_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram36_run box27658_3_gram36_left_eq box27658_3_gram36_right_eq box27658_3_gram37_checked box27658_3_gram38_checked

private def box27658_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram35_right.bind (run row27658Orientation.signs 4 0xb384807143707310))).map Grid.toRows)
private def box27658_3_gram39_run0 : Option (Grid 12) := box27658_3_gram39_run0Rows.map Grid.ofRows
private theorem box27658_3_gram39_run0_eq : (box27658_3_gram35_right.bind (run row27658Orientation.signs 4 0xb384807143707310)) = box27658_3_gram39_run0 := by decide +kernel

private theorem box27658_3_gram39_run : box27658_3_gram35_right.bind (run row27658Orientation.signs 4 0xb384807143707310) = box27658_3_gram39_run0 :=
  box27658_3_gram39_run0_eq

private def box27658_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram39_run0 0 0 1 7 (-109898800392326) false).map Grid.toRows)
private def box27658_3_gram39_left : Option (Grid 12) := box27658_3_gram39_leftRows.map Grid.ofRows
private theorem box27658_3_gram39_left_eq : splitChild? row27658Orientation.signs box27658_3_gram39_run0 0 0 1 7 (-109898800392326) false = box27658_3_gram39_left := by decide +kernel

private def box27658_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram39_run0 0 0 1 7 (-109898800392326) true).map Grid.toRows)
private def box27658_3_gram39_right : Option (Grid 12) := box27658_3_gram39_rightRows.map Grid.ofRows
private theorem box27658_3_gram39_right_eq : splitChild? row27658Orientation.signs box27658_3_gram39_run0 0 0 1 7 (-109898800392326) true = box27658_3_gram39_right := by decide +kernel

private def box27658_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram39_left.bind (run row27658Orientation.signs 32 0x65bab184b593b193905395409175b08491744051974095409053a052507153415041403195402130b384b0836172763284715471437180715071407132707310))).map Grid.toRows)
private def box27658_3_gram40_run0 : Option (Grid 12) := box27658_3_gram40_run0Rows.map Grid.ofRows
private theorem box27658_3_gram40_run0_eq : (box27658_3_gram39_left.bind (run row27658Orientation.signs 32 0x65bab184b593b193905395409175b08491744051974095409053a052507153415041403195402130b384b0836172763284715471437180715071407132707310)) = box27658_3_gram40_run0 := by decide +kernel

private theorem box27658_3_gram40_run : box27658_3_gram39_left.bind (run row27658Orientation.signs 32 0x65bab184b593b193905395409175b08491744051974095409053a052507153415041403195402130b384b0836172763284715471437180715071407132707310) = box27658_3_gram40_run0 :=
  box27658_3_gram40_run0_eq

private def box27658_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram40_run0 0 0 0 7 (81603608209942) false).map Grid.toRows)
private def box27658_3_gram40_left : Option (Grid 12) := box27658_3_gram40_leftRows.map Grid.ofRows
private theorem box27658_3_gram40_left_eq : splitChild? row27658Orientation.signs box27658_3_gram40_run0 0 0 0 7 (81603608209942) false = box27658_3_gram40_left := by decide +kernel

private def box27658_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram40_run0 0 0 0 7 (81603608209942) true).map Grid.toRows)
private def box27658_3_gram40_right : Option (Grid 12) := box27658_3_gram40_rightRows.map Grid.ofRows
private theorem box27658_3_gram40_right_eq : splitChild? row27658Orientation.signs box27658_3_gram40_run0 0 0 0 7 (81603608209942) true = box27658_3_gram40_right := by decide +kernel

private def box27658_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram40_left.bind (run row27658Orientation.signs 32 0xb5a6b6a5b593b683b35286326532b2615341b6218621827095406397b296b6a5b284827380738672763265326132b2814371827152714271507140714251b29092703270217097407310))).map Grid.toRows)
private def box27658_3_gram41_run0 : Option (Grid 12) := box27658_3_gram41_run0Rows.map Grid.ofRows
private theorem box27658_3_gram41_run0_eq : (box27658_3_gram40_left.bind (run row27658Orientation.signs 32 0xb5a6b6a5b593b683b35286326532b2615341b6218621827095406397b296b6a5b284827380738672763265326132b2814371827152714271507140714251b29092703270217097407310)) = box27658_3_gram41_run0 := by decide +kernel

private def box27658_3_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram41_run0.bind (run row27658Orientation.signs 5 0xb5a6b6a5b593b683b352))).map Grid.toRows)
private def box27658_3_gram41_run32 : Option (Grid 12) := box27658_3_gram41_run32Rows.map Grid.ofRows
private theorem box27658_3_gram41_run32_eq : (box27658_3_gram41_run0.bind (run row27658Orientation.signs 5 0xb5a6b6a5b593b683b352)) = box27658_3_gram41_run32 := by decide +kernel

private theorem box27658_3_gram41_run : box27658_3_gram40_left.bind (run row27658Orientation.signs 37 0xb5a6b6a5b593b683b35286326532b2615341b6218621827095406397b296b6a5b284827380738672763265326132b2814371827152714271507140714251b29092703270217097407310) = box27658_3_gram41_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb5a6b6a5b593b683b35286326532b2615341b6218621827095406397b296b6a5b284827380738672763265326132b2814371827152714271507140714251b29092703270217097407310 box27658_3_gram41_run0_eq (box27658_3_gram41_run32_eq)

def box27658_3_gram41 : Tree 12 := .close 37 0xb5a6b6a5b593b683b35286326532b2615341b6218621827095406397b296b6a5b284827380738672763265326132b2814371827152714271507140714251b29092703270217097407310
private theorem box27658_3_gram41_checked : box27658_3_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram41_run (by decide +kernel)

private def box27658_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram40_right.bind (run row27658Orientation.signs 32 0x716565a3a352a3b961b9a9b6a296b6a59174b59365326132a3515341a950954065ba6397a165b384b5936573527361739053763243715071534143709270327097407310))).map Grid.toRows)
private def box27658_3_gram42_run0 : Option (Grid 12) := box27658_3_gram42_run0Rows.map Grid.ofRows
private theorem box27658_3_gram42_run0_eq : (box27658_3_gram40_right.bind (run row27658Orientation.signs 32 0x716565a3a352a3b961b9a9b6a296b6a59174b59365326132a3515341a950954065ba6397a165b384b5936573527361739053763243715071534143709270327097407310)) = box27658_3_gram42_run0 := by decide +kernel

private def box27658_3_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram42_run0.bind (run row27658Orientation.signs 2 0x716565a3))).map Grid.toRows)
private def box27658_3_gram42_run32 : Option (Grid 12) := box27658_3_gram42_run32Rows.map Grid.ofRows
private theorem box27658_3_gram42_run32_eq : (box27658_3_gram42_run0.bind (run row27658Orientation.signs 2 0x716565a3)) = box27658_3_gram42_run32 := by decide +kernel

private theorem box27658_3_gram42_run : box27658_3_gram40_right.bind (run row27658Orientation.signs 34 0x716565a3a352a3b961b9a9b6a296b6a59174b59365326132a3515341a950954065ba6397a165b384b5936573527361739053763243715071534143709270327097407310) = box27658_3_gram42_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x716565a3a352a3b961b9a9b6a296b6a59174b59365326132a3515341a950954065ba6397a165b384b5936573527361739053763243715071534143709270327097407310 box27658_3_gram42_run0_eq (box27658_3_gram42_run32_eq)

def box27658_3_gram42 : Tree 12 := .close 34 0x716565a3a352a3b961b9a9b6a296b6a59174b59365326132a3515341a950954065ba6397a165b384b5936573527361739053763243715071534143709270327097407310
private theorem box27658_3_gram42_checked : box27658_3_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram42_run (by decide +kernel)

def box27658_3_gram40 : Tree 12 := .split 32 0x65bab184b593b193905395409175b08491744051974095409053a052507153415041403195402130b384b0836172763284715471437180715071407132707310 0 7 (81603608209942) box27658_3_gram41 box27658_3_gram42
private theorem box27658_3_gram40_checked : box27658_3_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram40_run box27658_3_gram40_left_eq box27658_3_gram40_right_eq box27658_3_gram41_checked box27658_3_gram42_checked

private def box27658_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram39_right.bind (run row27658Orientation.signs 32 0x21b6b1a6b6a5a165b5939562b3526152b62165bab2a5b284b281b6216197a296b2a5b1849174b19391526532b2819270b170a9509740b54095409140a296b384b0849053405153419270a950435095409053a052613282715271507142515341b290927021709740954021306120b0845074b0838073607376328471547143715071407132707310))).map Grid.toRows)
private def box27658_3_gram43_run0 : Option (Grid 12) := box27658_3_gram43_run0Rows.map Grid.ofRows
private theorem box27658_3_gram43_run0_eq : (box27658_3_gram39_right.bind (run row27658Orientation.signs 32 0x21b6b1a6b6a5a165b5939562b3526152b62165bab2a5b284b281b6216197a296b2a5b1849174b19391526532b2819270b170a9509740b54095409140a296b384b0849053405153419270a950435095409053a052613282715271507142515341b290927021709740954021306120b0845074b0838073607376328471547143715071407132707310)) = box27658_3_gram43_run0 := by decide +kernel

private def box27658_3_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram43_run0.bind (run row27658Orientation.signs 32 0x21b6b1a6b6a5a165b5939562b3526152b62165bab2a5b284b281b6216197a296b2a5b1849174b19391526532b2819270b170a9509740b54095409140a296b384b084905340515341))).map Grid.toRows)
private def box27658_3_gram43_run32 : Option (Grid 12) := box27658_3_gram43_run32Rows.map Grid.ofRows
private theorem box27658_3_gram43_run32_eq : (box27658_3_gram43_run0.bind (run row27658Orientation.signs 32 0x21b6b1a6b6a5a165b5939562b3526152b62165bab2a5b284b281b6216197a296b2a5b1849174b19391526532b2819270b170a9509740b54095409140a296b384b084905340515341)) = box27658_3_gram43_run32 := by decide +kernel

private def box27658_3_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram43_run32.bind (run row27658Orientation.signs 4 0x21b6b1a6b6a5a165))).map Grid.toRows)
private def box27658_3_gram43_run64 : Option (Grid 12) := box27658_3_gram43_run64Rows.map Grid.ofRows
private theorem box27658_3_gram43_run64_eq : (box27658_3_gram43_run32.bind (run row27658Orientation.signs 4 0x21b6b1a6b6a5a165)) = box27658_3_gram43_run64 := by decide +kernel

private theorem box27658_3_gram43_run : box27658_3_gram39_right.bind (run row27658Orientation.signs 68 0x21b6b1a6b6a5a165b5939562b3526152b62165bab2a5b284b281b6216197a296b2a5b1849174b19391526532b2819270b170a9509740b54095409140a296b384b0849053405153419270a950435095409053a052613282715271507142515341b290927021709740954021306120b0845074b0838073607376328471547143715071407132707310) = box27658_3_gram43_run64 :=
  run_from_eq row27658Orientation.signs 32 36 0x21b6b1a6b6a5a165b5939562b3526152b62165bab2a5b284b281b6216197a296b2a5b1849174b19391526532b2819270b170a9509740b54095409140a296b384b0849053405153419270a950435095409053a052613282715271507142515341b290927021709740954021306120b0845074b0838073607376328471547143715071407132707310 box27658_3_gram43_run0_eq (run_from_eq row27658Orientation.signs 32 4 0x21b6b1a6b6a5a165b5939562b3526152b62165bab2a5b284b281b6216197a296b2a5b1849174b19391526532b2819270b170a9509740b54095409140a296b384b084905340515341 box27658_3_gram43_run32_eq (box27658_3_gram43_run64_eq))

def box27658_3_gram43 : Tree 12 := .close 68 0x21b6b1a6b6a5a165b5939562b3526152b62165bab2a5b284b281b6216197a296b2a5b1849174b19391526532b2819270b170a9509740b54095409140a296b384b0849053405153419270a950435095409053a052613282715271507142515341b290927021709740954021306120b0845074b0838073607376328471547143715071407132707310
private theorem box27658_3_gram43_checked : box27658_3_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram43_run (by decide +kernel)

def box27658_3_gram39 : Tree 12 := .split 4 0xb384807143707310 1 7 (-109898800392326) box27658_3_gram40 box27658_3_gram43
private theorem box27658_3_gram39_checked : box27658_3_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram35_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram39_run box27658_3_gram39_left_eq box27658_3_gram39_right_eq box27658_3_gram40_checked box27658_3_gram43_checked

def box27658_3_gram35 : Tree 12 := .split 2 0x91745471 0 7 (75714940659642) box27658_3_gram36 box27658_3_gram39
private theorem box27658_3_gram35_checked : box27658_3_gram35.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram35_run box27658_3_gram35_left_eq box27658_3_gram35_right_eq box27658_3_gram36_checked box27658_3_gram39_checked

def box27658_3_gram25 : Tree 12 := .split 0 0x0 1 7 (-115953165081649) box27658_3_gram26 box27658_3_gram35
theorem box27658_3_gram25_checked : box27658_3_gram25.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram25_run box27658_3_gram25_left_eq box27658_3_gram25_right_eq box27658_3_gram26_checked box27658_3_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

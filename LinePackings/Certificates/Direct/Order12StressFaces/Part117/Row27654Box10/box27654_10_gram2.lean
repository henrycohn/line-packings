module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box10.Bounds

/-! # Gram checks for row 27654 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_10_gram2_run : box27654_10_gram1_left.bind (run row27654Orientation.signs 0 0x0) = box27654_10_gram1_left :=
  run_from_zero row27654Orientation.signs 0 box27654_10_gram1_left

private def box27654_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram1_left 0 0 0 7 (74336069449233) false).map Grid.toRows)
private def box27654_10_gram2_left : Option (Grid 12) := box27654_10_gram2_leftRows.map Grid.ofRows
private theorem box27654_10_gram2_left_eq : splitChild? row27654Orientation.signs box27654_10_gram1_left 0 0 0 7 (74336069449233) false = box27654_10_gram2_left := by decide +kernel

private def box27654_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram1_left 0 0 0 7 (74336069449233) true).map Grid.toRows)
private def box27654_10_gram2_right : Option (Grid 12) := box27654_10_gram2_rightRows.map Grid.ofRows
private theorem box27654_10_gram2_right_eq : splitChild? row27654Orientation.signs box27654_10_gram1_left 0 0 0 7 (74336069449233) true = box27654_10_gram2_right := by decide +kernel

private def box27654_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram2_left.bind (run row27654Orientation.signs 15 0x807440818490987084708720807287908490987097409741918080728720))).map Grid.toRows)
private def box27654_10_gram3_run0 : Option (Grid 12) := box27654_10_gram3_run0Rows.map Grid.ofRows
private theorem box27654_10_gram3_run0_eq : (box27654_10_gram2_left.bind (run row27654Orientation.signs 15 0x807440818490987084708720807287908490987097409741918080728720)) = box27654_10_gram3_run0 := by decide +kernel

private theorem box27654_10_gram3_run : box27654_10_gram2_left.bind (run row27654Orientation.signs 15 0x807440818490987084708720807287908490987097409741918080728720) = box27654_10_gram3_run0 :=
  box27654_10_gram3_run0_eq

def box27654_10_gram3 : Tree 12 := .close 15 0x807440818490987084708720807287908490987097409741918080728720
private theorem box27654_10_gram3_checked : box27654_10_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram3_run (by decide +kernel)

private def box27654_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram2_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_10_gram4_run0 : Option (Grid 12) := box27654_10_gram4_run0Rows.map Grid.ofRows
private theorem box27654_10_gram4_run0_eq : (box27654_10_gram2_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_10_gram4_run0 := by decide +kernel

private theorem box27654_10_gram4_run : box27654_10_gram2_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_10_gram4_run0 :=
  box27654_10_gram4_run0_eq

private def box27654_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram4_run0 0 0 1 7 (-135750441265597) false).map Grid.toRows)
private def box27654_10_gram4_left : Option (Grid 12) := box27654_10_gram4_leftRows.map Grid.ofRows
private theorem box27654_10_gram4_left_eq : splitChild? row27654Orientation.signs box27654_10_gram4_run0 0 0 1 7 (-135750441265597) false = box27654_10_gram4_left := by decide +kernel

private def box27654_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram4_run0 0 0 1 7 (-135750441265597) true).map Grid.toRows)
private def box27654_10_gram4_right : Option (Grid 12) := box27654_10_gram4_rightRows.map Grid.ofRows
private theorem box27654_10_gram4_right_eq : splitChild? row27654Orientation.signs box27654_10_gram4_run0 0 0 1 7 (-135750441265597) true = box27654_10_gram4_right := by decide +kernel

private def box27654_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_10_gram5_run0 : Option (Grid 12) := box27654_10_gram5_run0Rows.map Grid.ofRows
private theorem box27654_10_gram5_run0_eq : (box27654_10_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_10_gram5_run0 := by decide +kernel

private theorem box27654_10_gram5_run : box27654_10_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_10_gram5_run0 :=
  box27654_10_gram5_run0_eq

def box27654_10_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_10_gram5_checked : box27654_10_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram5_run (by decide +kernel)

private def box27654_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_10_gram6_run0 : Option (Grid 12) := box27654_10_gram6_run0Rows.map Grid.ofRows
private theorem box27654_10_gram6_run0_eq : (box27654_10_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_10_gram6_run0 := by decide +kernel

private theorem box27654_10_gram6_run : box27654_10_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_10_gram6_run0 :=
  box27654_10_gram6_run0_eq

private def box27654_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram6_run0 0 0 0 7 (95720255504726) false).map Grid.toRows)
private def box27654_10_gram6_left : Option (Grid 12) := box27654_10_gram6_leftRows.map Grid.ofRows
private theorem box27654_10_gram6_left_eq : splitChild? row27654Orientation.signs box27654_10_gram6_run0 0 0 0 7 (95720255504726) false = box27654_10_gram6_left := by decide +kernel

private def box27654_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram6_run0 0 0 0 7 (95720255504726) true).map Grid.toRows)
private def box27654_10_gram6_right : Option (Grid 12) := box27654_10_gram6_rightRows.map Grid.ofRows
private theorem box27654_10_gram6_right_eq : splitChild? row27654Orientation.signs box27654_10_gram6_run0 0 0 0 7 (95720255504726) true = box27654_10_gram6_right := by decide +kernel

private def box27654_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram6_left.bind (run row27654Orientation.signs 2 0x91808072))).map Grid.toRows)
private def box27654_10_gram7_run0 : Option (Grid 12) := box27654_10_gram7_run0Rows.map Grid.ofRows
private theorem box27654_10_gram7_run0_eq : (box27654_10_gram6_left.bind (run row27654Orientation.signs 2 0x91808072)) = box27654_10_gram7_run0 := by decide +kernel

private theorem box27654_10_gram7_run : box27654_10_gram6_left.bind (run row27654Orientation.signs 2 0x91808072) = box27654_10_gram7_run0 :=
  box27654_10_gram7_run0_eq

private def box27654_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram7_run0 0 0 1 7 (-117192987532039) false).map Grid.toRows)
private def box27654_10_gram7_left : Option (Grid 12) := box27654_10_gram7_leftRows.map Grid.ofRows
private theorem box27654_10_gram7_left_eq : splitChild? row27654Orientation.signs box27654_10_gram7_run0 0 0 1 7 (-117192987532039) false = box27654_10_gram7_left := by decide +kernel

private def box27654_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram7_run0 0 0 1 7 (-117192987532039) true).map Grid.toRows)
private def box27654_10_gram7_right : Option (Grid 12) := box27654_10_gram7_rightRows.map Grid.ofRows
private theorem box27654_10_gram7_right_eq : splitChild? row27654Orientation.signs box27654_10_gram7_run0 0 0 1 7 (-117192987532039) true = box27654_10_gram7_right := by decide +kernel

private def box27654_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram7_left.bind (run row27654Orientation.signs 32 0xb0a4a094b0848493a4b18471a4514051985084504350a15085ba50a9a095b175a0b4a8b2b172b5428571b271b071b175a094b542a45142515041954084b742b7b287a17554715071872185212170))).map Grid.toRows)
private def box27654_10_gram8_run0 : Option (Grid 12) := box27654_10_gram8_run0Rows.map Grid.ofRows
private theorem box27654_10_gram8_run0_eq : (box27654_10_gram7_left.bind (run row27654Orientation.signs 32 0xb0a4a094b0848493a4b18471a4514051985084504350a15085ba50a9a095b175a0b4a8b2b172b5428571b271b071b175a094b542a45142515041954084b742b7b287a17554715071872185212170)) = box27654_10_gram8_run0 := by decide +kernel

private def box27654_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram8_run0.bind (run row27654Orientation.signs 7 0xb0a4a094b0848493a4b18471a451))).map Grid.toRows)
private def box27654_10_gram8_run32 : Option (Grid 12) := box27654_10_gram8_run32Rows.map Grid.ofRows
private theorem box27654_10_gram8_run32_eq : (box27654_10_gram8_run0.bind (run row27654Orientation.signs 7 0xb0a4a094b0848493a4b18471a451)) = box27654_10_gram8_run32 := by decide +kernel

private theorem box27654_10_gram8_run : box27654_10_gram7_left.bind (run row27654Orientation.signs 39 0xb0a4a094b0848493a4b18471a4514051985084504350a15085ba50a9a095b175a0b4a8b2b172b5428571b271b071b175a094b542a45142515041954084b742b7b287a17554715071872185212170) = box27654_10_gram8_run32 :=
  run_from_eq row27654Orientation.signs 32 7 0xb0a4a094b0848493a4b18471a4514051985084504350a15085ba50a9a095b175a0b4a8b2b172b5428571b271b071b175a094b542a45142515041954084b742b7b287a17554715071872185212170 box27654_10_gram8_run0_eq (box27654_10_gram8_run32_eq)

def box27654_10_gram8 : Tree 12 := .close 39 0xb0a4a094b0848493a4b18471a4514051985084504350a15085ba50a9a095b175a0b4a8b2b172b5428571b271b071b175a094b542a45142515041954084b742b7b287a17554715071872185212170
private theorem box27654_10_gram8_checked : box27654_10_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram8_run (by decide +kernel)

private def box27654_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram7_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_10_gram9_run0 : Option (Grid 12) := box27654_10_gram9_run0Rows.map Grid.ofRows
private theorem box27654_10_gram9_run0_eq : (box27654_10_gram7_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_10_gram9_run0 := by decide +kernel

private theorem box27654_10_gram9_run : box27654_10_gram7_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_10_gram9_run0 :=
  box27654_10_gram9_run0_eq

private def box27654_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram9_run0 0 0 0 7 (85028162476979) false).map Grid.toRows)
private def box27654_10_gram9_left : Option (Grid 12) := box27654_10_gram9_leftRows.map Grid.ofRows
private theorem box27654_10_gram9_left_eq : splitChild? row27654Orientation.signs box27654_10_gram9_run0 0 0 0 7 (85028162476979) false = box27654_10_gram9_left := by decide +kernel

private def box27654_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram9_run0 0 0 0 7 (85028162476979) true).map Grid.toRows)
private def box27654_10_gram9_right : Option (Grid 12) := box27654_10_gram9_rightRows.map Grid.ofRows
private theorem box27654_10_gram9_right_eq : splitChild? row27654Orientation.signs box27654_10_gram9_run0 0 0 0 7 (85028162476979) true = box27654_10_gram9_right := by decide +kernel

private def box27654_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram9_left.bind (run row27654Orientation.signs 24 0x80b7b0848072b0718790849098708720b17584938072879098709740b540b072974191804350b2878072872150212170))).map Grid.toRows)
private def box27654_10_gram10_run0 : Option (Grid 12) := box27654_10_gram10_run0Rows.map Grid.ofRows
private theorem box27654_10_gram10_run0_eq : (box27654_10_gram9_left.bind (run row27654Orientation.signs 24 0x80b7b0848072b0718790849098708720b17584938072879098709740b540b072974191804350b2878072872150212170)) = box27654_10_gram10_run0 := by decide +kernel

private theorem box27654_10_gram10_run : box27654_10_gram9_left.bind (run row27654Orientation.signs 24 0x80b7b0848072b0718790849098708720b17584938072879098709740b540b072974191804350b2878072872150212170) = box27654_10_gram10_run0 :=
  box27654_10_gram10_run0_eq

def box27654_10_gram10 : Tree 12 := .close 24 0x80b7b0848072b0718790849098708720b17584938072879098709740b540b072974191804350b2878072872150212170
private theorem box27654_10_gram10_checked : box27654_10_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram10_run (by decide +kernel)

private def box27654_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram9_right.bind (run row27654Orientation.signs 27 0x85b7872121b7b175b540b072b071b287872121b7b175b540b071b17592533270b540b0727341534143509540b2875071872121707310))).map Grid.toRows)
private def box27654_10_gram11_run0 : Option (Grid 12) := box27654_10_gram11_run0Rows.map Grid.ofRows
private theorem box27654_10_gram11_run0_eq : (box27654_10_gram9_right.bind (run row27654Orientation.signs 27 0x85b7872121b7b175b540b072b071b287872121b7b175b540b071b17592533270b540b0727341534143509540b2875071872121707310)) = box27654_10_gram11_run0 := by decide +kernel

private theorem box27654_10_gram11_run : box27654_10_gram9_right.bind (run row27654Orientation.signs 27 0x85b7872121b7b175b540b072b071b287872121b7b175b540b071b17592533270b540b0727341534143509540b2875071872121707310) = box27654_10_gram11_run0 :=
  box27654_10_gram11_run0_eq

private def box27654_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram11_run0 0 0 1 7 (-107914260665260) false).map Grid.toRows)
private def box27654_10_gram11_left : Option (Grid 12) := box27654_10_gram11_leftRows.map Grid.ofRows
private theorem box27654_10_gram11_left_eq : splitChild? row27654Orientation.signs box27654_10_gram11_run0 0 0 1 7 (-107914260665260) false = box27654_10_gram11_left := by decide +kernel

private def box27654_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram11_run0 0 0 1 7 (-107914260665260) true).map Grid.toRows)
private def box27654_10_gram11_right : Option (Grid 12) := box27654_10_gram11_rightRows.map Grid.ofRows
private theorem box27654_10_gram11_right_eq : splitChild? row27654Orientation.signs box27654_10_gram11_run0 0 0 1 7 (-107914260665260) true = box27654_10_gram11_right := by decide +kernel

private def box27654_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram11_left.bind (run row27654Orientation.signs 32 0xb09880b7b9a5b0a590a5a095a0b480b4a094b084b983b0728072847187418490b9709870a097b287b375b974849390538452843285714371a4514251734153415041327043509740b540954085b742b7a1755471b071507197418721852121707310))).map Grid.toRows)
private def box27654_10_gram12_run0 : Option (Grid 12) := box27654_10_gram12_run0Rows.map Grid.ofRows
private theorem box27654_10_gram12_run0_eq : (box27654_10_gram11_left.bind (run row27654Orientation.signs 32 0xb09880b7b9a5b0a590a5a095a0b480b4a094b084b983b0728072847187418490b9709870a097b287b375b974849390538452843285714371a4514251734153415041327043509740b540954085b742b7a1755471b071507197418721852121707310)) = box27654_10_gram12_run0 := by decide +kernel

private def box27654_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram12_run0.bind (run row27654Orientation.signs 17 0xb09880b7b9a5b0a590a5a095a0b480b4a094b084b983b0728072847187418490b970))).map Grid.toRows)
private def box27654_10_gram12_run32 : Option (Grid 12) := box27654_10_gram12_run32Rows.map Grid.ofRows
private theorem box27654_10_gram12_run32_eq : (box27654_10_gram12_run0.bind (run row27654Orientation.signs 17 0xb09880b7b9a5b0a590a5a095a0b480b4a094b084b983b0728072847187418490b970)) = box27654_10_gram12_run32 := by decide +kernel

private theorem box27654_10_gram12_run : box27654_10_gram11_left.bind (run row27654Orientation.signs 49 0xb09880b7b9a5b0a590a5a095a0b480b4a094b084b983b0728072847187418490b9709870a097b287b375b974849390538452843285714371a4514251734153415041327043509740b540954085b742b7a1755471b071507197418721852121707310) = box27654_10_gram12_run32 :=
  run_from_eq row27654Orientation.signs 32 17 0xb09880b7b9a5b0a590a5a095a0b480b4a094b084b983b0728072847187418490b9709870a097b287b375b974849390538452843285714371a4514251734153415041327043509740b540954085b742b7a1755471b071507197418721852121707310 box27654_10_gram12_run0_eq (box27654_10_gram12_run32_eq)

def box27654_10_gram12 : Tree 12 := .close 49 0xb09880b7b9a5b0a590a5a095a0b480b4a094b084b983b0728072847187418490b9709870a097b287b375b974849390538452843285714371a4514251734153415041327043509740b540954085b742b7a1755471b071507197418721852121707310
private theorem box27654_10_gram12_checked : box27654_10_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram12_run (by decide +kernel)

private def box27654_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram11_right.bind (run row27654Orientation.signs 25 0x85b7b28780728790987080728721879021b7b287b1758072879098709740849397539852734153414350b540954054715071))).map Grid.toRows)
private def box27654_10_gram13_run0 : Option (Grid 12) := box27654_10_gram13_run0Rows.map Grid.ofRows
private theorem box27654_10_gram13_run0_eq : (box27654_10_gram11_right.bind (run row27654Orientation.signs 25 0x85b7b28780728790987080728721879021b7b287b1758072879098709740849397539852734153414350b540954054715071)) = box27654_10_gram13_run0 := by decide +kernel

private theorem box27654_10_gram13_run : box27654_10_gram11_right.bind (run row27654Orientation.signs 25 0x85b7b28780728790987080728721879021b7b287b1758072879098709740849397539852734153414350b540954054715071) = box27654_10_gram13_run0 :=
  box27654_10_gram13_run0_eq

private def box27654_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram13_run0 0 0 0 7 (90374208990852) false).map Grid.toRows)
private def box27654_10_gram13_left : Option (Grid 12) := box27654_10_gram13_leftRows.map Grid.ofRows
private theorem box27654_10_gram13_left_eq : splitChild? row27654Orientation.signs box27654_10_gram13_run0 0 0 0 7 (90374208990852) false = box27654_10_gram13_left := by decide +kernel

private def box27654_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram13_run0 0 0 0 7 (90374208990852) true).map Grid.toRows)
private def box27654_10_gram13_right : Option (Grid 12) := box27654_10_gram13_rightRows.map Grid.ofRows
private theorem box27654_10_gram13_right_eq : splitChild? row27654Orientation.signs box27654_10_gram13_run0 0 0 0 7 (90374208990852) true = box27654_10_gram13_right := by decide +kernel

private def box27654_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram13_left.bind (run row27654Orientation.signs 9 0x80b780b4b084879384938073b07243717310))).map Grid.toRows)
private def box27654_10_gram14_run0 : Option (Grid 12) := box27654_10_gram14_run0Rows.map Grid.ofRows
private theorem box27654_10_gram14_run0_eq : (box27654_10_gram13_left.bind (run row27654Orientation.signs 9 0x80b780b4b084879384938073b07243717310)) = box27654_10_gram14_run0 := by decide +kernel

private theorem box27654_10_gram14_run : box27654_10_gram13_left.bind (run row27654Orientation.signs 9 0x80b780b4b084879384938073b07243717310) = box27654_10_gram14_run0 :=
  box27654_10_gram14_run0_eq

def box27654_10_gram14 : Tree 12 := .close 9 0x80b780b4b084879384938073b07243717310
private theorem box27654_10_gram14_checked : box27654_10_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram14_run (by decide +kernel)

private def box27654_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram13_right.bind (run row27654Orientation.signs 32 0x9054958390835083985380728741849095809870847095408130872085b780b780b4b0849053b072807284718741534184b084909870b5409540b28784758593b072807284324371b07150718721879098703270217097407310))).map Grid.toRows)
private def box27654_10_gram15_run0 : Option (Grid 12) := box27654_10_gram15_run0Rows.map Grid.ofRows
private theorem box27654_10_gram15_run0_eq : (box27654_10_gram13_right.bind (run row27654Orientation.signs 32 0x9054958390835083985380728741849095809870847095408130872085b780b780b4b0849053b072807284718741534184b084909870b5409540b28784758593b072807284324371b07150718721879098703270217097407310)) = box27654_10_gram15_run0 := by decide +kernel

private def box27654_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram15_run0.bind (run row27654Orientation.signs 13 0x9054958390835083985380728741849095809870847095408130))).map Grid.toRows)
private def box27654_10_gram15_run32 : Option (Grid 12) := box27654_10_gram15_run32Rows.map Grid.ofRows
private theorem box27654_10_gram15_run32_eq : (box27654_10_gram15_run0.bind (run row27654Orientation.signs 13 0x9054958390835083985380728741849095809870847095408130)) = box27654_10_gram15_run32 := by decide +kernel

private theorem box27654_10_gram15_run : box27654_10_gram13_right.bind (run row27654Orientation.signs 45 0x9054958390835083985380728741849095809870847095408130872085b780b780b4b0849053b072807284718741534184b084909870b5409540b28784758593b072807284324371b07150718721879098703270217097407310) = box27654_10_gram15_run32 :=
  run_from_eq row27654Orientation.signs 32 13 0x9054958390835083985380728741849095809870847095408130872085b780b780b4b0849053b072807284718741534184b084909870b5409540b28784758593b072807284324371b07150718721879098703270217097407310 box27654_10_gram15_run0_eq (box27654_10_gram15_run32_eq)

def box27654_10_gram15 : Tree 12 := .close 45 0x9054958390835083985380728741849095809870847095408130872085b780b780b4b0849053b072807284718741534184b084909870b5409540b28784758593b072807284324371b07150718721879098703270217097407310
private theorem box27654_10_gram15_checked : box27654_10_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram15_run (by decide +kernel)

def box27654_10_gram13 : Tree 12 := .split 25 0x85b7b28780728790987080728721879021b7b287b1758072879098709740849397539852734153414350b540954054715071 0 7 (90374208990852) box27654_10_gram14 box27654_10_gram15
private theorem box27654_10_gram13_checked : box27654_10_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram13_run box27654_10_gram13_left_eq box27654_10_gram13_right_eq box27654_10_gram14_checked box27654_10_gram15_checked

def box27654_10_gram11 : Tree 12 := .split 27 0x85b7872121b7b175b540b072b071b287872121b7b175b540b071b17592533270b540b0727341534143509540b2875071872121707310 1 7 (-107914260665260) box27654_10_gram12 box27654_10_gram13
private theorem box27654_10_gram11_checked : box27654_10_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram11_run box27654_10_gram11_left_eq box27654_10_gram11_right_eq box27654_10_gram12_checked box27654_10_gram13_checked

def box27654_10_gram9 : Tree 12 := .split 1 0x5471 0 7 (85028162476979) box27654_10_gram10 box27654_10_gram11
private theorem box27654_10_gram9_checked : box27654_10_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram9_run box27654_10_gram9_left_eq box27654_10_gram9_right_eq box27654_10_gram10_checked box27654_10_gram11_checked

def box27654_10_gram7 : Tree 12 := .split 2 0x91808072 1 7 (-117192987532039) box27654_10_gram8 box27654_10_gram9
private theorem box27654_10_gram7_checked : box27654_10_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram7_run box27654_10_gram7_left_eq box27654_10_gram7_right_eq box27654_10_gram8_checked box27654_10_gram9_checked

private theorem box27654_10_gram16_run : box27654_10_gram6_right.bind (run row27654Orientation.signs 0 0x0) = box27654_10_gram6_right :=
  run_from_zero row27654Orientation.signs 0 box27654_10_gram6_right

private def box27654_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram6_right 0 0 1 7 (-117192987532039) false).map Grid.toRows)
private def box27654_10_gram16_left : Option (Grid 12) := box27654_10_gram16_leftRows.map Grid.ofRows
private theorem box27654_10_gram16_left_eq : splitChild? row27654Orientation.signs box27654_10_gram6_right 0 0 1 7 (-117192987532039) false = box27654_10_gram16_left := by decide +kernel

private def box27654_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram6_right 0 0 1 7 (-117192987532039) true).map Grid.toRows)
private def box27654_10_gram16_right : Option (Grid 12) := box27654_10_gram16_rightRows.map Grid.ofRows
private theorem box27654_10_gram16_right_eq : splitChild? row27654Orientation.signs box27654_10_gram6_right 0 0 1 7 (-117192987532039) true = box27654_10_gram16_right := by decide +kernel

private def box27654_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram16_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_10_gram17_run0 : Option (Grid 12) := box27654_10_gram17_run0Rows.map Grid.ofRows
private theorem box27654_10_gram17_run0_eq : (box27654_10_gram16_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_10_gram17_run0 := by decide +kernel

private theorem box27654_10_gram17_run : box27654_10_gram16_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_10_gram17_run0 :=
  box27654_10_gram17_run0_eq

def box27654_10_gram17 : Tree 12 := .close 1 0x7210
private theorem box27654_10_gram17_checked : box27654_10_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram17_run (by decide +kernel)

private def box27654_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram16_right.bind (run row27654Orientation.signs 5 0x53414350954054715071))).map Grid.toRows)
private def box27654_10_gram18_run0 : Option (Grid 12) := box27654_10_gram18_run0Rows.map Grid.ofRows
private theorem box27654_10_gram18_run0_eq : (box27654_10_gram16_right.bind (run row27654Orientation.signs 5 0x53414350954054715071)) = box27654_10_gram18_run0 := by decide +kernel

private theorem box27654_10_gram18_run : box27654_10_gram16_right.bind (run row27654Orientation.signs 5 0x53414350954054715071) = box27654_10_gram18_run0 :=
  box27654_10_gram18_run0_eq

private def box27654_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram18_run0 0 0 0 7 (106412348532473) false).map Grid.toRows)
private def box27654_10_gram18_left : Option (Grid 12) := box27654_10_gram18_leftRows.map Grid.ofRows
private theorem box27654_10_gram18_left_eq : splitChild? row27654Orientation.signs box27654_10_gram18_run0 0 0 0 7 (106412348532473) false = box27654_10_gram18_left := by decide +kernel

private def box27654_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram18_run0 0 0 0 7 (106412348532473) true).map Grid.toRows)
private def box27654_10_gram18_right : Option (Grid 12) := box27654_10_gram18_rightRows.map Grid.ofRows
private theorem box27654_10_gram18_right_eq : splitChild? row27654Orientation.signs box27654_10_gram18_run0 0 0 0 7 (106412348532473) true = box27654_10_gram18_right := by decide +kernel

private def box27654_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram18_left.bind (run row27654Orientation.signs 12 0xb540b175b071b540b175b07242b7b2879253872121707310))).map Grid.toRows)
private def box27654_10_gram19_run0 : Option (Grid 12) := box27654_10_gram19_run0Rows.map Grid.ofRows
private theorem box27654_10_gram19_run0_eq : (box27654_10_gram18_left.bind (run row27654Orientation.signs 12 0xb540b175b071b540b175b07242b7b2879253872121707310)) = box27654_10_gram19_run0 := by decide +kernel

private theorem box27654_10_gram19_run : box27654_10_gram18_left.bind (run row27654Orientation.signs 12 0xb540b175b071b540b175b07242b7b2879253872121707310) = box27654_10_gram19_run0 :=
  box27654_10_gram19_run0_eq

private def box27654_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram19_run0 0 0 1 7 (-107914260665260) false).map Grid.toRows)
private def box27654_10_gram19_left : Option (Grid 12) := box27654_10_gram19_leftRows.map Grid.ofRows
private theorem box27654_10_gram19_left_eq : splitChild? row27654Orientation.signs box27654_10_gram19_run0 0 0 1 7 (-107914260665260) false = box27654_10_gram19_left := by decide +kernel

private def box27654_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram19_run0 0 0 1 7 (-107914260665260) true).map Grid.toRows)
private def box27654_10_gram19_right : Option (Grid 12) := box27654_10_gram19_rightRows.map Grid.ofRows
private theorem box27654_10_gram19_right_eq : splitChild? row27654Orientation.signs box27654_10_gram19_run0 0 0 1 7 (-107914260665260) true = box27654_10_gram19_right := by decide +kernel

private def box27654_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram19_left.bind (run row27654Orientation.signs 17 0x10baa095b084849380739852a052843243715271b071507187218521327021707310))).map Grid.toRows)
private def box27654_10_gram20_run0 : Option (Grid 12) := box27654_10_gram20_run0Rows.map Grid.ofRows
private theorem box27654_10_gram20_run0_eq : (box27654_10_gram19_left.bind (run row27654Orientation.signs 17 0x10baa095b084849380739852a052843243715271b071507187218521327021707310)) = box27654_10_gram20_run0 := by decide +kernel

private theorem box27654_10_gram20_run : box27654_10_gram19_left.bind (run row27654Orientation.signs 17 0x10baa095b084849380739852a052843243715271b071507187218521327021707310) = box27654_10_gram20_run0 :=
  box27654_10_gram20_run0_eq

def box27654_10_gram20 : Tree 12 := .close 17 0x10baa095b084849380739852a052843243715271b071507187218521327021707310
private theorem box27654_10_gram20_checked : box27654_10_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram20_run (by decide +kernel)

private def box27654_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram19_right.bind (run row27654Orientation.signs 32 0x50a9a095a0b4b08490538053a45184909580984085b780b7a175a7b480728741a490a0b4b08490538072847184528541a49584758541954085ba84759053a8b2b2718541b54085bab1758493a8b29852b271b07192709740b5409540b17597539253905385328432b071a451534142313270b5409540b17554714371b07150717341))).map Grid.toRows)
private def box27654_10_gram21_run0 : Option (Grid 12) := box27654_10_gram21_run0Rows.map Grid.ofRows
private theorem box27654_10_gram21_run0_eq : (box27654_10_gram19_right.bind (run row27654Orientation.signs 32 0x50a9a095a0b4b08490538053a45184909580984085b780b7a175a7b480728741a490a0b4b08490538072847184528541a49584758541954085ba84759053a8b2b2718541b54085bab1758493a8b29852b271b07192709740b5409540b17597539253905385328432b071a451534142313270b5409540b17554714371b07150717341)) = box27654_10_gram21_run0 := by decide +kernel

private def box27654_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram21_run0.bind (run row27654Orientation.signs 32 0x50a9a095a0b4b08490538053a45184909580984085b780b7a175a7b480728741a490a0b4b08490538072847184528541a49584758541954085ba84759053a8b2b271))).map Grid.toRows)
private def box27654_10_gram21_run32 : Option (Grid 12) := box27654_10_gram21_run32Rows.map Grid.ofRows
private theorem box27654_10_gram21_run32_eq : (box27654_10_gram21_run0.bind (run row27654Orientation.signs 32 0x50a9a095a0b4b08490538053a45184909580984085b780b7a175a7b480728741a490a0b4b08490538072847184528541a49584758541954085ba84759053a8b2b271)) = box27654_10_gram21_run32 := by decide +kernel

private def box27654_10_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram21_run32.bind (run row27654Orientation.signs 1 0x50a9))).map Grid.toRows)
private def box27654_10_gram21_run64 : Option (Grid 12) := box27654_10_gram21_run64Rows.map Grid.ofRows
private theorem box27654_10_gram21_run64_eq : (box27654_10_gram21_run32.bind (run row27654Orientation.signs 1 0x50a9)) = box27654_10_gram21_run64 := by decide +kernel

private theorem box27654_10_gram21_run : box27654_10_gram19_right.bind (run row27654Orientation.signs 65 0x50a9a095a0b4b08490538053a45184909580984085b780b7a175a7b480728741a490a0b4b08490538072847184528541a49584758541954085ba84759053a8b2b2718541b54085bab1758493a8b29852b271b07192709740b5409540b17597539253905385328432b071a451534142313270b5409540b17554714371b07150717341) = box27654_10_gram21_run64 :=
  run_from_eq row27654Orientation.signs 32 33 0x50a9a095a0b4b08490538053a45184909580984085b780b7a175a7b480728741a490a0b4b08490538072847184528541a49584758541954085ba84759053a8b2b2718541b54085bab1758493a8b29852b271b07192709740b5409540b17597539253905385328432b071a451534142313270b5409540b17554714371b07150717341 box27654_10_gram21_run0_eq (run_from_eq row27654Orientation.signs 32 1 0x50a9a095a0b4b08490538053a45184909580984085b780b7a175a7b480728741a490a0b4b08490538072847184528541a49584758541954085ba84759053a8b2b271 box27654_10_gram21_run32_eq (box27654_10_gram21_run64_eq))

def box27654_10_gram21 : Tree 12 := .close 65 0x50a9a095a0b4b08490538053a45184909580984085b780b7a175a7b480728741a490a0b4b08490538072847184528541a49584758541954085ba84759053a8b2b2718541b54085bab1758493a8b29852b271b07192709740b5409540b17597539253905385328432b071a451534142313270b5409540b17554714371b07150717341
private theorem box27654_10_gram21_checked : box27654_10_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram21_run (by decide +kernel)

def box27654_10_gram19 : Tree 12 := .split 12 0xb540b175b071b540b175b07242b7b2879253872121707310 1 7 (-107914260665260) box27654_10_gram20 box27654_10_gram21
private theorem box27654_10_gram19_checked : box27654_10_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram19_run box27654_10_gram19_left_eq box27654_10_gram19_right_eq box27654_10_gram20_checked box27654_10_gram21_checked

private def box27654_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram18_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_10_gram22_run0 : Option (Grid 12) := box27654_10_gram22_run0Rows.map Grid.ofRows
private theorem box27654_10_gram22_run0_eq : (box27654_10_gram18_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_10_gram22_run0 := by decide +kernel

private theorem box27654_10_gram22_run : box27654_10_gram18_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_10_gram22_run0 :=
  box27654_10_gram22_run0_eq

def box27654_10_gram22 : Tree 12 := .close 1 0x7210
private theorem box27654_10_gram22_checked : box27654_10_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram22_run (by decide +kernel)

def box27654_10_gram18 : Tree 12 := .split 5 0x53414350954054715071 0 7 (106412348532473) box27654_10_gram19 box27654_10_gram22
private theorem box27654_10_gram18_checked : box27654_10_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram18_run box27654_10_gram18_left_eq box27654_10_gram18_right_eq box27654_10_gram19_checked box27654_10_gram22_checked

def box27654_10_gram16 : Tree 12 := .split 0 0x0 1 7 (-117192987532039) box27654_10_gram17 box27654_10_gram18
private theorem box27654_10_gram16_checked : box27654_10_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram16_run box27654_10_gram16_left_eq box27654_10_gram16_right_eq box27654_10_gram17_checked box27654_10_gram18_checked

def box27654_10_gram6 : Tree 12 := .split 2 0x95415471 0 7 (95720255504726) box27654_10_gram7 box27654_10_gram16
private theorem box27654_10_gram6_checked : box27654_10_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram6_run box27654_10_gram6_left_eq box27654_10_gram6_right_eq box27654_10_gram7_checked box27654_10_gram16_checked

def box27654_10_gram4 : Tree 12 := .split 1 0xb074 1 7 (-135750441265597) box27654_10_gram5 box27654_10_gram6
private theorem box27654_10_gram4_checked : box27654_10_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram4_run box27654_10_gram4_left_eq box27654_10_gram4_right_eq box27654_10_gram5_checked box27654_10_gram6_checked

def box27654_10_gram2 : Tree 12 := .split 0 0x0 0 7 (74336069449233) box27654_10_gram3 box27654_10_gram4
theorem box27654_10_gram2_checked : box27654_10_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram2_run box27654_10_gram2_left_eq box27654_10_gram2_right_eq box27654_10_gram3_checked box27654_10_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

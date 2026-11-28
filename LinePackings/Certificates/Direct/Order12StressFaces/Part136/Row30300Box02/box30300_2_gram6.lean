module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.Bounds

/-! # Gram checks for row 30300 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_2_gram6_run : box30300_2_gram2_right.bind (run row30300Orientation.signs 0 0x0) = box30300_2_gram2_right :=
  run_from_zero row30300Orientation.signs 0 box30300_2_gram2_right

private def box30300_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram2_right 0 0 5 6 (60403547907083) false).map Grid.toRows)
private def box30300_2_gram6_left : Option (Grid 12) := box30300_2_gram6_leftRows.map Grid.ofRows
private theorem box30300_2_gram6_left_eq : splitChild? row30300Orientation.signs box30300_2_gram2_right 0 0 5 6 (60403547907083) false = box30300_2_gram6_left := by decide +kernel

private def box30300_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram2_right 0 0 5 6 (60403547907083) true).map Grid.toRows)
private def box30300_2_gram6_right : Option (Grid 12) := box30300_2_gram6_rightRows.map Grid.ofRows
private theorem box30300_2_gram6_right_eq : splitChild? row30300Orientation.signs box30300_2_gram2_right 0 0 5 6 (60403547907083) true = box30300_2_gram6_right := by decide +kernel

private theorem box30300_2_gram7_run : box30300_2_gram6_left.bind (run row30300Orientation.signs 0 0x0) = box30300_2_gram6_left :=
  run_from_zero row30300Orientation.signs 0 box30300_2_gram6_left

private def box30300_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram6_left 0 0 4 5 (86682027774670) false).map Grid.toRows)
private def box30300_2_gram7_left : Option (Grid 12) := box30300_2_gram7_leftRows.map Grid.ofRows
private theorem box30300_2_gram7_left_eq : splitChild? row30300Orientation.signs box30300_2_gram6_left 0 0 4 5 (86682027774670) false = box30300_2_gram7_left := by decide +kernel

private def box30300_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram6_left 0 0 4 5 (86682027774670) true).map Grid.toRows)
private def box30300_2_gram7_right : Option (Grid 12) := box30300_2_gram7_rightRows.map Grid.ofRows
private theorem box30300_2_gram7_right_eq : splitChild? row30300Orientation.signs box30300_2_gram6_left 0 0 4 5 (86682027774670) true = box30300_2_gram7_right := by decide +kernel

private def box30300_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram7_left.bind (run row30300Orientation.signs 6 0xa6529651b1942194a2549154))).map Grid.toRows)
private def box30300_2_gram8_run0 : Option (Grid 12) := box30300_2_gram8_run0Rows.map Grid.ofRows
private theorem box30300_2_gram8_run0_eq : (box30300_2_gram7_left.bind (run row30300Orientation.signs 6 0xa6529651b1942194a2549154)) = box30300_2_gram8_run0 := by decide +kernel

private theorem box30300_2_gram8_run : box30300_2_gram7_left.bind (run row30300Orientation.signs 6 0xa6529651b1942194a2549154) = box30300_2_gram8_run0 :=
  box30300_2_gram8_run0_eq

private def box30300_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram8_run0 0 0 5 6 (38078538915484) false).map Grid.toRows)
private def box30300_2_gram8_left : Option (Grid 12) := box30300_2_gram8_leftRows.map Grid.ofRows
private theorem box30300_2_gram8_left_eq : splitChild? row30300Orientation.signs box30300_2_gram8_run0 0 0 5 6 (38078538915484) false = box30300_2_gram8_left := by decide +kernel

private def box30300_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram8_run0 0 0 5 6 (38078538915484) true).map Grid.toRows)
private def box30300_2_gram8_right : Option (Grid 12) := box30300_2_gram8_rightRows.map Grid.ofRows
private theorem box30300_2_gram8_right_eq : splitChild? row30300Orientation.signs box30300_2_gram8_run0 0 0 5 6 (38078538915484) true = box30300_2_gram8_right := by decide +kernel

private def box30300_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram8_left.bind (run row30300Orientation.signs 26 0xba73ba61b361a3613120b198b3a7a16581a461a42154ba61a361b19831a64286a4658265a165816561a498648564a6549654a652))).map Grid.toRows)
private def box30300_2_gram9_run0 : Option (Grid 12) := box30300_2_gram9_run0Rows.map Grid.ofRows
private theorem box30300_2_gram9_run0_eq : (box30300_2_gram8_left.bind (run row30300Orientation.signs 26 0xba73ba61b361a3613120b198b3a7a16581a461a42154ba61a361b19831a64286a4658265a165816561a498648564a6549654a652)) = box30300_2_gram9_run0 := by decide +kernel

private theorem box30300_2_gram9_run : box30300_2_gram8_left.bind (run row30300Orientation.signs 26 0xba73ba61b361a3613120b198b3a7a16581a461a42154ba61a361b19831a64286a4658265a165816561a498648564a6549654a652) = box30300_2_gram9_run0 :=
  box30300_2_gram9_run0_eq

def box30300_2_gram9 : Tree 12 := .close 26 0xba73ba61b361a3613120b198b3a7a16581a461a42154ba61a361b19831a64286a4658265a165816561a498648564a6549654a652
private theorem box30300_2_gram9_checked : box30300_2_gram9.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram9_run (by decide +kernel)

private def box30300_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram8_right.bind (run row30300Orientation.signs 20 0xa653536263a1321053a8a3b7ba61b361a3613120b19831a6a16581652165619498648564a6549654))).map Grid.toRows)
private def box30300_2_gram10_run0 : Option (Grid 12) := box30300_2_gram10_run0Rows.map Grid.ofRows
private theorem box30300_2_gram10_run0_eq : (box30300_2_gram8_right.bind (run row30300Orientation.signs 20 0xa653536263a1321053a8a3b7ba61b361a3613120b19831a6a16581652165619498648564a6549654)) = box30300_2_gram10_run0 := by decide +kernel

private theorem box30300_2_gram10_run : box30300_2_gram8_right.bind (run row30300Orientation.signs 20 0xa653536263a1321053a8a3b7ba61b361a3613120b19831a6a16581652165619498648564a6549654) = box30300_2_gram10_run0 :=
  box30300_2_gram10_run0_eq

def box30300_2_gram10 : Tree 12 := .close 20 0xa653536263a1321053a8a3b7ba61b361a3613120b19831a6a16581652165619498648564a6549654
private theorem box30300_2_gram10_checked : box30300_2_gram10.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram10_run (by decide +kernel)

def box30300_2_gram8 : Tree 12 := .split 6 0xa6529651b1942194a2549154 5 6 (38078538915484) box30300_2_gram9 box30300_2_gram10
private theorem box30300_2_gram8_checked : box30300_2_gram8.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram8_run box30300_2_gram8_left_eq box30300_2_gram8_right_eq box30300_2_gram9_checked box30300_2_gram10_checked

private def box30300_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram7_right.bind (run row30300Orientation.signs 7 0x619496549651a941b19421949154))).map Grid.toRows)
private def box30300_2_gram11_run0 : Option (Grid 12) := box30300_2_gram11_run0Rows.map Grid.ofRows
private theorem box30300_2_gram11_run0_eq : (box30300_2_gram7_right.bind (run row30300Orientation.signs 7 0x619496549651a941b19421949154)) = box30300_2_gram11_run0 := by decide +kernel

private theorem box30300_2_gram11_run : box30300_2_gram7_right.bind (run row30300Orientation.signs 7 0x619496549651a941b19421949154) = box30300_2_gram11_run0 :=
  box30300_2_gram11_run0_eq

private def box30300_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram11_run0 0 0 5 6 (38078538915484) false).map Grid.toRows)
private def box30300_2_gram11_left : Option (Grid 12) := box30300_2_gram11_leftRows.map Grid.ofRows
private theorem box30300_2_gram11_left_eq : splitChild? row30300Orientation.signs box30300_2_gram11_run0 0 0 5 6 (38078538915484) false = box30300_2_gram11_left := by decide +kernel

private def box30300_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram11_run0 0 0 5 6 (38078538915484) true).map Grid.toRows)
private def box30300_2_gram11_right : Option (Grid 12) := box30300_2_gram11_rightRows.map Grid.ofRows
private theorem box30300_2_gram11_right_eq : splitChild? row30300Orientation.signs box30300_2_gram11_run0 0 0 5 6 (38078538915484) true = box30300_2_gram11_right := by decide +kernel

private def box30300_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram11_left.bind (run row30300Orientation.signs 10 0xb1985361a964a654a68581653165856453625320))).map Grid.toRows)
private def box30300_2_gram12_run0 : Option (Grid 12) := box30300_2_gram12_run0Rows.map Grid.ofRows
private theorem box30300_2_gram12_run0_eq : (box30300_2_gram11_left.bind (run row30300Orientation.signs 10 0xb1985361a964a654a68581653165856453625320)) = box30300_2_gram12_run0 := by decide +kernel

private theorem box30300_2_gram12_run : box30300_2_gram11_left.bind (run row30300Orientation.signs 10 0xb1985361a964a654a68581653165856453625320) = box30300_2_gram12_run0 :=
  box30300_2_gram12_run0_eq

private def box30300_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram12_run0 0 0 4 5 (98503444083134) false).map Grid.toRows)
private def box30300_2_gram12_left : Option (Grid 12) := box30300_2_gram12_leftRows.map Grid.ofRows
private theorem box30300_2_gram12_left_eq : splitChild? row30300Orientation.signs box30300_2_gram12_run0 0 0 4 5 (98503444083134) false = box30300_2_gram12_left := by decide +kernel

private def box30300_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram12_run0 0 0 4 5 (98503444083134) true).map Grid.toRows)
private def box30300_2_gram12_right : Option (Grid 12) := box30300_2_gram12_rightRows.map Grid.ofRows
private theorem box30300_2_gram12_right_eq : splitChild? row30300Orientation.signs box30300_2_gram12_run0 0 0 4 5 (98503444083134) true = box30300_2_gram12_right := by decide +kernel

private def box30300_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram12_left.bind (run row30300Orientation.signs 14 0xb3a7a365ba61b3613120b198a165819461949864a654965491542154))).map Grid.toRows)
private def box30300_2_gram13_run0 : Option (Grid 12) := box30300_2_gram13_run0Rows.map Grid.ofRows
private theorem box30300_2_gram13_run0_eq : (box30300_2_gram12_left.bind (run row30300Orientation.signs 14 0xb3a7a365ba61b3613120b198a165819461949864a654965491542154)) = box30300_2_gram13_run0 := by decide +kernel

private theorem box30300_2_gram13_run : box30300_2_gram12_left.bind (run row30300Orientation.signs 14 0xb3a7a365ba61b3613120b198a165819461949864a654965491542154) = box30300_2_gram13_run0 :=
  box30300_2_gram13_run0_eq

def box30300_2_gram13 : Tree 12 := .close 14 0xb3a7a365ba61b3613120b198a165819461949864a654965491542154
private theorem box30300_2_gram13_checked : box30300_2_gram13.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram13_run (by decide +kernel)

private def box30300_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram12_right.bind (run row30300Orientation.signs 25 0xb3a7b365ba73ba61b361a361312053a8b598b198b3a7a195a685a365316581946194a96498648564a954965491542154b561))).map Grid.toRows)
private def box30300_2_gram14_run0 : Option (Grid 12) := box30300_2_gram14_run0Rows.map Grid.ofRows
private theorem box30300_2_gram14_run0_eq : (box30300_2_gram12_right.bind (run row30300Orientation.signs 25 0xb3a7b365ba73ba61b361a361312053a8b598b198b3a7a195a685a365316581946194a96498648564a954965491542154b561)) = box30300_2_gram14_run0 := by decide +kernel

private theorem box30300_2_gram14_run : box30300_2_gram12_right.bind (run row30300Orientation.signs 25 0xb3a7b365ba73ba61b361a361312053a8b598b198b3a7a195a685a365316581946194a96498648564a954965491542154b561) = box30300_2_gram14_run0 :=
  box30300_2_gram14_run0_eq

def box30300_2_gram14 : Tree 12 := .close 25 0xb3a7b365ba73ba61b361a361312053a8b598b198b3a7a195a685a365316581946194a96498648564a954965491542154b561
private theorem box30300_2_gram14_checked : box30300_2_gram14.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram14_run (by decide +kernel)

def box30300_2_gram12 : Tree 12 := .split 10 0xb1985361a964a654a68581653165856453625320 4 5 (98503444083134) box30300_2_gram13 box30300_2_gram14
private theorem box30300_2_gram12_checked : box30300_2_gram12.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram12_run box30300_2_gram12_left_eq box30300_2_gram12_right_eq box30300_2_gram13_checked box30300_2_gram14_checked

private def box30300_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram11_right.bind (run row30300Orientation.signs 7 0xa3615386a685619485649654b561))).map Grid.toRows)
private def box30300_2_gram15_run0 : Option (Grid 12) := box30300_2_gram15_run0Rows.map Grid.ofRows
private theorem box30300_2_gram15_run0_eq : (box30300_2_gram11_right.bind (run row30300Orientation.signs 7 0xa3615386a685619485649654b561)) = box30300_2_gram15_run0 := by decide +kernel

private theorem box30300_2_gram15_run : box30300_2_gram11_right.bind (run row30300Orientation.signs 7 0xa3615386a685619485649654b561) = box30300_2_gram15_run0 :=
  box30300_2_gram15_run0_eq

private def box30300_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram15_run0 0 0 4 5 (98503444083134) false).map Grid.toRows)
private def box30300_2_gram15_left : Option (Grid 12) := box30300_2_gram15_leftRows.map Grid.ofRows
private theorem box30300_2_gram15_left_eq : splitChild? row30300Orientation.signs box30300_2_gram15_run0 0 0 4 5 (98503444083134) false = box30300_2_gram15_left := by decide +kernel

private def box30300_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram15_run0 0 0 4 5 (98503444083134) true).map Grid.toRows)
private def box30300_2_gram15_right : Option (Grid 12) := box30300_2_gram15_rightRows.map Grid.ofRows
private theorem box30300_2_gram15_right_eq : splitChild? row30300Orientation.signs box30300_2_gram15_run0 0 0 4 5 (98503444083134) true = box30300_2_gram15_right := by decide +kernel

private def box30300_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram15_left.bind (run row30300Orientation.signs 17 0xb3a7ba73ba61b361a3613120b198a195a68581652165619498648564a95496549154))).map Grid.toRows)
private def box30300_2_gram16_run0 : Option (Grid 12) := box30300_2_gram16_run0Rows.map Grid.ofRows
private theorem box30300_2_gram16_run0_eq : (box30300_2_gram15_left.bind (run row30300Orientation.signs 17 0xb3a7ba73ba61b361a3613120b198a195a68581652165619498648564a95496549154)) = box30300_2_gram16_run0 := by decide +kernel

private theorem box30300_2_gram16_run : box30300_2_gram15_left.bind (run row30300Orientation.signs 17 0xb3a7ba73ba61b361a3613120b198a195a68581652165619498648564a95496549154) = box30300_2_gram16_run0 :=
  box30300_2_gram16_run0_eq

def box30300_2_gram16 : Tree 12 := .close 17 0xb3a7ba73ba61b361a3613120b198a195a68581652165619498648564a95496549154
private theorem box30300_2_gram16_checked : box30300_2_gram16.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram16_run (by decide +kernel)

private def box30300_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram15_right.bind (run row30300Orientation.signs 19 0xa3b7b365a365ba615361312053a8b598b198a195a68581652165819461949864856496549154))).map Grid.toRows)
private def box30300_2_gram17_run0 : Option (Grid 12) := box30300_2_gram17_run0Rows.map Grid.ofRows
private theorem box30300_2_gram17_run0_eq : (box30300_2_gram15_right.bind (run row30300Orientation.signs 19 0xa3b7b365a365ba615361312053a8b598b198a195a68581652165819461949864856496549154)) = box30300_2_gram17_run0 := by decide +kernel

private theorem box30300_2_gram17_run : box30300_2_gram15_right.bind (run row30300Orientation.signs 19 0xa3b7b365a365ba615361312053a8b598b198a195a68581652165819461949864856496549154) = box30300_2_gram17_run0 :=
  box30300_2_gram17_run0_eq

def box30300_2_gram17 : Tree 12 := .close 19 0xa3b7b365a365ba615361312053a8b598b198a195a68581652165819461949864856496549154
private theorem box30300_2_gram17_checked : box30300_2_gram17.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram17_run (by decide +kernel)

def box30300_2_gram15 : Tree 12 := .split 7 0xa3615386a685619485649654b561 4 5 (98503444083134) box30300_2_gram16 box30300_2_gram17
private theorem box30300_2_gram15_checked : box30300_2_gram15.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram15_run box30300_2_gram15_left_eq box30300_2_gram15_right_eq box30300_2_gram16_checked box30300_2_gram17_checked

def box30300_2_gram11 : Tree 12 := .split 7 0x619496549651a941b19421949154 5 6 (38078538915484) box30300_2_gram12 box30300_2_gram15
private theorem box30300_2_gram11_checked : box30300_2_gram11.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram11_run box30300_2_gram11_left_eq box30300_2_gram11_right_eq box30300_2_gram12_checked box30300_2_gram15_checked

def box30300_2_gram7 : Tree 12 := .split 0 0x0 4 5 (86682027774670) box30300_2_gram8 box30300_2_gram11
private theorem box30300_2_gram7_checked : box30300_2_gram7.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram7_run box30300_2_gram7_left_eq box30300_2_gram7_right_eq box30300_2_gram8_checked box30300_2_gram11_checked

private theorem box30300_2_gram18_run : box30300_2_gram6_right.bind (run row30300Orientation.signs 0 0x0) = box30300_2_gram6_right :=
  run_from_zero row30300Orientation.signs 0 box30300_2_gram6_right

private def box30300_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram6_right 0 0 4 5 (86682027774670) false).map Grid.toRows)
private def box30300_2_gram18_left : Option (Grid 12) := box30300_2_gram18_leftRows.map Grid.ofRows
private theorem box30300_2_gram18_left_eq : splitChild? row30300Orientation.signs box30300_2_gram6_right 0 0 4 5 (86682027774670) false = box30300_2_gram18_left := by decide +kernel

private def box30300_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram6_right 0 0 4 5 (86682027774670) true).map Grid.toRows)
private def box30300_2_gram18_right : Option (Grid 12) := box30300_2_gram18_rightRows.map Grid.ofRows
private theorem box30300_2_gram18_right_eq : splitChild? row30300Orientation.signs box30300_2_gram6_right 0 0 4 5 (86682027774670) true = box30300_2_gram18_right := by decide +kernel

private def box30300_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram18_left.bind (run row30300Orientation.signs 3 0xa94121949154))).map Grid.toRows)
private def box30300_2_gram19_run0 : Option (Grid 12) := box30300_2_gram19_run0Rows.map Grid.ofRows
private theorem box30300_2_gram19_run0_eq : (box30300_2_gram18_left.bind (run row30300Orientation.signs 3 0xa94121949154)) = box30300_2_gram19_run0 := by decide +kernel

private theorem box30300_2_gram19_run : box30300_2_gram18_left.bind (run row30300Orientation.signs 3 0xa94121949154) = box30300_2_gram19_run0 :=
  box30300_2_gram19_run0_eq

private def box30300_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram19_run0 0 0 5 6 (82728556898682) false).map Grid.toRows)
private def box30300_2_gram19_left : Option (Grid 12) := box30300_2_gram19_leftRows.map Grid.ofRows
private theorem box30300_2_gram19_left_eq : splitChild? row30300Orientation.signs box30300_2_gram19_run0 0 0 5 6 (82728556898682) false = box30300_2_gram19_left := by decide +kernel

private def box30300_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram19_run0 0 0 5 6 (82728556898682) true).map Grid.toRows)
private def box30300_2_gram19_right : Option (Grid 12) := box30300_2_gram19_rightRows.map Grid.ofRows
private theorem box30300_2_gram19_right_eq : splitChild? row30300Orientation.signs box30300_2_gram19_run0 0 0 5 6 (82728556898682) true = box30300_2_gram19_right := by decide +kernel

private def box30300_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram19_left.bind (run row30300Orientation.signs 12 0x53623210b3a7316553a8a36196513120a685216585646154))).map Grid.toRows)
private def box30300_2_gram20_run0 : Option (Grid 12) := box30300_2_gram20_run0Rows.map Grid.ofRows
private theorem box30300_2_gram20_run0_eq : (box30300_2_gram19_left.bind (run row30300Orientation.signs 12 0x53623210b3a7316553a8a36196513120a685216585646154)) = box30300_2_gram20_run0 := by decide +kernel

private theorem box30300_2_gram20_run : box30300_2_gram19_left.bind (run row30300Orientation.signs 12 0x53623210b3a7316553a8a36196513120a685216585646154) = box30300_2_gram20_run0 :=
  box30300_2_gram20_run0_eq

private def box30300_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram20_run0 0 0 4 5 (74860611466206) false).map Grid.toRows)
private def box30300_2_gram20_left : Option (Grid 12) := box30300_2_gram20_leftRows.map Grid.ofRows
private theorem box30300_2_gram20_left_eq : splitChild? row30300Orientation.signs box30300_2_gram20_run0 0 0 4 5 (74860611466206) false = box30300_2_gram20_left := by decide +kernel

private def box30300_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram20_run0 0 0 4 5 (74860611466206) true).map Grid.toRows)
private def box30300_2_gram20_right : Option (Grid 12) := box30300_2_gram20_rightRows.map Grid.ofRows
private theorem box30300_2_gram20_right_eq : splitChild? row30300Orientation.signs box30300_2_gram20_run0 0 0 4 5 (74860611466206) true = box30300_2_gram20_right := by decide +kernel

private def box30300_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram20_left.bind (run row30300Orientation.signs 16 0xb3a7ba73ba61b3613120b19831a6a36581652165619498648564a65496549154))).map Grid.toRows)
private def box30300_2_gram21_run0 : Option (Grid 12) := box30300_2_gram21_run0Rows.map Grid.ofRows
private theorem box30300_2_gram21_run0_eq : (box30300_2_gram20_left.bind (run row30300Orientation.signs 16 0xb3a7ba73ba61b3613120b19831a6a36581652165619498648564a65496549154)) = box30300_2_gram21_run0 := by decide +kernel

private theorem box30300_2_gram21_run : box30300_2_gram20_left.bind (run row30300Orientation.signs 16 0xb3a7ba73ba61b3613120b19831a6a36581652165619498648564a65496549154) = box30300_2_gram21_run0 :=
  box30300_2_gram21_run0_eq

def box30300_2_gram21 : Tree 12 := .close 16 0xb3a7ba73ba61b3613120b19831a6a36581652165619498648564a65496549154
private theorem box30300_2_gram21_checked : box30300_2_gram21.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram21_run (by decide +kernel)

private def box30300_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram20_right.bind (run row30300Orientation.signs 13 0xa3b7ba61b361a3613120b198216561949864a654965491548154))).map Grid.toRows)
private def box30300_2_gram22_run0 : Option (Grid 12) := box30300_2_gram22_run0Rows.map Grid.ofRows
private theorem box30300_2_gram22_run0_eq : (box30300_2_gram20_right.bind (run row30300Orientation.signs 13 0xa3b7ba61b361a3613120b198216561949864a654965491548154)) = box30300_2_gram22_run0 := by decide +kernel

private theorem box30300_2_gram22_run : box30300_2_gram20_right.bind (run row30300Orientation.signs 13 0xa3b7ba61b361a3613120b198216561949864a654965491548154) = box30300_2_gram22_run0 :=
  box30300_2_gram22_run0_eq

def box30300_2_gram22 : Tree 12 := .close 13 0xa3b7ba61b361a3613120b198216561949864a654965491548154
private theorem box30300_2_gram22_checked : box30300_2_gram22.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram22_run (by decide +kernel)

def box30300_2_gram20 : Tree 12 := .split 12 0x53623210b3a7316553a8a36196513120a685216585646154 4 5 (74860611466206) box30300_2_gram21 box30300_2_gram22
private theorem box30300_2_gram20_checked : box30300_2_gram20.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram20_run box30300_2_gram20_left_eq box30300_2_gram20_right_eq box30300_2_gram21_checked box30300_2_gram22_checked

private def box30300_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram19_right.bind (run row30300Orientation.signs 2 0xb465b165))).map Grid.toRows)
private def box30300_2_gram23_run0 : Option (Grid 12) := box30300_2_gram23_run0Rows.map Grid.ofRows
private theorem box30300_2_gram23_run0_eq : (box30300_2_gram19_right.bind (run row30300Orientation.signs 2 0xb465b165)) = box30300_2_gram23_run0 := by decide +kernel

private theorem box30300_2_gram23_run : box30300_2_gram19_right.bind (run row30300Orientation.signs 2 0xb465b165) = box30300_2_gram23_run0 :=
  box30300_2_gram23_run0_eq

private def box30300_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram23_run0 0 0 4 5 (74860611466206) false).map Grid.toRows)
private def box30300_2_gram23_left : Option (Grid 12) := box30300_2_gram23_leftRows.map Grid.ofRows
private theorem box30300_2_gram23_left_eq : splitChild? row30300Orientation.signs box30300_2_gram23_run0 0 0 4 5 (74860611466206) false = box30300_2_gram23_left := by decide +kernel

private def box30300_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram23_run0 0 0 4 5 (74860611466206) true).map Grid.toRows)
private def box30300_2_gram23_right : Option (Grid 12) := box30300_2_gram23_rightRows.map Grid.ofRows
private theorem box30300_2_gram23_right_eq : splitChild? row30300Orientation.signs box30300_2_gram23_run0 0 0 4 5 (74860611466206) true = box30300_2_gram23_right := by decide +kernel

private def box30300_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram23_left.bind (run row30300Orientation.signs 27 0x538663a5a68563856583856353626352321053a831a621656194a65496542154a36196513120a195a685426521658564a95491546154))).map Grid.toRows)
private def box30300_2_gram24_run0 : Option (Grid 12) := box30300_2_gram24_run0Rows.map Grid.ofRows
private theorem box30300_2_gram24_run0_eq : (box30300_2_gram23_left.bind (run row30300Orientation.signs 27 0x538663a5a68563856583856353626352321053a831a621656194a65496542154a36196513120a195a685426521658564a95491546154)) = box30300_2_gram24_run0 := by decide +kernel

private theorem box30300_2_gram24_run : box30300_2_gram23_left.bind (run row30300Orientation.signs 27 0x538663a5a68563856583856353626352321053a831a621656194a65496542154a36196513120a195a685426521658564a95491546154) = box30300_2_gram24_run0 :=
  box30300_2_gram24_run0_eq

def box30300_2_gram24 : Tree 12 := .close 27 0x538663a5a68563856583856353626352321053a831a621656194a65496542154a36196513120a195a685426521658564a95491546154
private theorem box30300_2_gram24_checked : box30300_2_gram24.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram24_run (by decide +kernel)

private def box30300_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram23_right.bind (run row30300Orientation.signs 32 0x316553626352321031655362635232103165536263523210316553626352321031655362635232103165635232103165536232103165536153989361312093b853a82165619498649654b361a36196513120a6852165b1948564a65491546154))).map Grid.toRows)
private def box30300_2_gram25_run0 : Option (Grid 12) := box30300_2_gram25_run0Rows.map Grid.ofRows
private theorem box30300_2_gram25_run0_eq : (box30300_2_gram23_right.bind (run row30300Orientation.signs 32 0x316553626352321031655362635232103165536263523210316553626352321031655362635232103165635232103165536232103165536153989361312093b853a82165619498649654b361a36196513120a6852165b1948564a65491546154)) = box30300_2_gram25_run0 := by decide +kernel

private def box30300_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram25_run0.bind (run row30300Orientation.signs 16 0x3165536263523210316553626352321031655362635232103165536263523210))).map Grid.toRows)
private def box30300_2_gram25_run32 : Option (Grid 12) := box30300_2_gram25_run32Rows.map Grid.ofRows
private theorem box30300_2_gram25_run32_eq : (box30300_2_gram25_run0.bind (run row30300Orientation.signs 16 0x3165536263523210316553626352321031655362635232103165536263523210)) = box30300_2_gram25_run32 := by decide +kernel

private theorem box30300_2_gram25_run : box30300_2_gram23_right.bind (run row30300Orientation.signs 48 0x316553626352321031655362635232103165536263523210316553626352321031655362635232103165635232103165536232103165536153989361312093b853a82165619498649654b361a36196513120a6852165b1948564a65491546154) = box30300_2_gram25_run32 :=
  run_from_eq row30300Orientation.signs 32 16 0x316553626352321031655362635232103165536263523210316553626352321031655362635232103165635232103165536232103165536153989361312093b853a82165619498649654b361a36196513120a6852165b1948564a65491546154 box30300_2_gram25_run0_eq (box30300_2_gram25_run32_eq)

private def box30300_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram25_run32 0 0 5 6 (93891061394481) false).map Grid.toRows)
private def box30300_2_gram25_left : Option (Grid 12) := box30300_2_gram25_leftRows.map Grid.ofRows
private theorem box30300_2_gram25_left_eq : splitChild? row30300Orientation.signs box30300_2_gram25_run32 0 0 5 6 (93891061394481) false = box30300_2_gram25_left := by decide +kernel

private def box30300_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram25_run32 0 0 5 6 (93891061394481) true).map Grid.toRows)
private def box30300_2_gram25_right : Option (Grid 12) := box30300_2_gram25_rightRows.map Grid.ofRows
private theorem box30300_2_gram25_right_eq : splitChild? row30300Orientation.signs box30300_2_gram25_run32 0 0 5 6 (93891061394481) true = box30300_2_gram25_right := by decide +kernel

private def box30300_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram25_left.bind (run row30300Orientation.signs 5 0x438663a5a68543658564))).map Grid.toRows)
private def box30300_2_gram26_run0 : Option (Grid 12) := box30300_2_gram26_run0Rows.map Grid.ofRows
private theorem box30300_2_gram26_run0_eq : (box30300_2_gram25_left.bind (run row30300Orientation.signs 5 0x438663a5a68543658564)) = box30300_2_gram26_run0 := by decide +kernel

private theorem box30300_2_gram26_run : box30300_2_gram25_left.bind (run row30300Orientation.signs 5 0x438663a5a68543658564) = box30300_2_gram26_run0 :=
  box30300_2_gram26_run0_eq

def box30300_2_gram26 : Tree 12 := .close 5 0x438663a5a68543658564
private theorem box30300_2_gram26_checked : box30300_2_gram26.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram26_run (by decide +kernel)

private def box30300_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram25_right.bind (run row30300Orientation.signs 4 0x8563536263523210))).map Grid.toRows)
private def box30300_2_gram27_run0 : Option (Grid 12) := box30300_2_gram27_run0Rows.map Grid.ofRows
private theorem box30300_2_gram27_run0_eq : (box30300_2_gram25_right.bind (run row30300Orientation.signs 4 0x8563536263523210)) = box30300_2_gram27_run0 := by decide +kernel

private theorem box30300_2_gram27_run : box30300_2_gram25_right.bind (run row30300Orientation.signs 4 0x8563536263523210) = box30300_2_gram27_run0 :=
  box30300_2_gram27_run0_eq

def box30300_2_gram27 : Tree 12 := .close 4 0x8563536263523210
private theorem box30300_2_gram27_checked : box30300_2_gram27.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram27_run (by decide +kernel)

def box30300_2_gram25 : Tree 12 := .split 48 0x316553626352321031655362635232103165536263523210316553626352321031655362635232103165635232103165536232103165536153989361312093b853a82165619498649654b361a36196513120a6852165b1948564a65491546154 5 6 (93891061394481) box30300_2_gram26 box30300_2_gram27
private theorem box30300_2_gram25_checked : box30300_2_gram25.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram25_run box30300_2_gram25_left_eq box30300_2_gram25_right_eq box30300_2_gram26_checked box30300_2_gram27_checked

def box30300_2_gram23 : Tree 12 := .split 2 0xb465b165 4 5 (74860611466206) box30300_2_gram24 box30300_2_gram25
private theorem box30300_2_gram23_checked : box30300_2_gram23.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram23_run box30300_2_gram23_left_eq box30300_2_gram23_right_eq box30300_2_gram24_checked box30300_2_gram25_checked

def box30300_2_gram19 : Tree 12 := .split 3 0xa94121949154 5 6 (82728556898682) box30300_2_gram20 box30300_2_gram23
private theorem box30300_2_gram19_checked : box30300_2_gram19.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram19_run box30300_2_gram19_left_eq box30300_2_gram19_right_eq box30300_2_gram20_checked box30300_2_gram23_checked

private def box30300_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram18_right.bind (run row30300Orientation.signs 3 0xa94121949154))).map Grid.toRows)
private def box30300_2_gram28_run0 : Option (Grid 12) := box30300_2_gram28_run0Rows.map Grid.ofRows
private theorem box30300_2_gram28_run0_eq : (box30300_2_gram18_right.bind (run row30300Orientation.signs 3 0xa94121949154)) = box30300_2_gram28_run0 := by decide +kernel

private theorem box30300_2_gram28_run : box30300_2_gram18_right.bind (run row30300Orientation.signs 3 0xa94121949154) = box30300_2_gram28_run0 :=
  box30300_2_gram28_run0_eq

private def box30300_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram28_run0 0 0 5 6 (82728556898682) false).map Grid.toRows)
private def box30300_2_gram28_left : Option (Grid 12) := box30300_2_gram28_leftRows.map Grid.ofRows
private theorem box30300_2_gram28_left_eq : splitChild? row30300Orientation.signs box30300_2_gram28_run0 0 0 5 6 (82728556898682) false = box30300_2_gram28_left := by decide +kernel

private def box30300_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram28_run0 0 0 5 6 (82728556898682) true).map Grid.toRows)
private def box30300_2_gram28_right : Option (Grid 12) := box30300_2_gram28_rightRows.map Grid.ofRows
private theorem box30300_2_gram28_right_eq : splitChild? row30300Orientation.signs box30300_2_gram28_run0 0 0 5 6 (82728556898682) true = box30300_2_gram28_right := by decide +kernel

private theorem box30300_2_gram29_run : box30300_2_gram28_left.bind (run row30300Orientation.signs 0 0x0) = box30300_2_gram28_left :=
  run_from_zero row30300Orientation.signs 0 box30300_2_gram28_left

private def box30300_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram28_left 0 0 4 5 (98503444083134) false).map Grid.toRows)
private def box30300_2_gram29_left : Option (Grid 12) := box30300_2_gram29_leftRows.map Grid.ofRows
private theorem box30300_2_gram29_left_eq : splitChild? row30300Orientation.signs box30300_2_gram28_left 0 0 4 5 (98503444083134) false = box30300_2_gram29_left := by decide +kernel

private def box30300_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram28_left 0 0 4 5 (98503444083134) true).map Grid.toRows)
private def box30300_2_gram29_right : Option (Grid 12) := box30300_2_gram29_rightRows.map Grid.ofRows
private theorem box30300_2_gram29_right_eq : splitChild? row30300Orientation.signs box30300_2_gram28_left 0 0 4 5 (98503444083134) true = box30300_2_gram29_right := by decide +kernel

private def box30300_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram29_left.bind (run row30300Orientation.signs 23 0x63a5a685856353626352321031655361a631312053a8216561949654a361965131a65386a195a6858564a9549154))).map Grid.toRows)
private def box30300_2_gram30_run0 : Option (Grid 12) := box30300_2_gram30_run0Rows.map Grid.ofRows
private theorem box30300_2_gram30_run0_eq : (box30300_2_gram29_left.bind (run row30300Orientation.signs 23 0x63a5a685856353626352321031655361a631312053a8216561949654a361965131a65386a195a6858564a9549154)) = box30300_2_gram30_run0 := by decide +kernel

private theorem box30300_2_gram30_run : box30300_2_gram29_left.bind (run row30300Orientation.signs 23 0x63a5a685856353626352321031655361a631312053a8216561949654a361965131a65386a195a6858564a9549154) = box30300_2_gram30_run0 :=
  box30300_2_gram30_run0_eq

def box30300_2_gram30 : Tree 12 := .close 23 0x63a5a685856353626352321031655361a631312053a8216561949654a361965131a65386a195a6858564a9549154
private theorem box30300_2_gram30_checked : box30300_2_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram30_run (by decide +kernel)

private def box30300_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram29_right.bind (run row30300Orientation.signs 22 0x3210a1953165536153a85398a3619361a9413120938621656194219498649654925496514265856491546154))).map Grid.toRows)
private def box30300_2_gram31_run0 : Option (Grid 12) := box30300_2_gram31_run0Rows.map Grid.ofRows
private theorem box30300_2_gram31_run0_eq : (box30300_2_gram29_right.bind (run row30300Orientation.signs 22 0x3210a1953165536153a85398a3619361a9413120938621656194219498649654925496514265856491546154)) = box30300_2_gram31_run0 := by decide +kernel

private theorem box30300_2_gram31_run : box30300_2_gram29_right.bind (run row30300Orientation.signs 22 0x3210a1953165536153a85398a3619361a9413120938621656194219498649654925496514265856491546154) = box30300_2_gram31_run0 :=
  box30300_2_gram31_run0_eq

private def box30300_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram31_run0 0 0 5 6 (71566052402882) false).map Grid.toRows)
private def box30300_2_gram31_left : Option (Grid 12) := box30300_2_gram31_leftRows.map Grid.ofRows
private theorem box30300_2_gram31_left_eq : splitChild? row30300Orientation.signs box30300_2_gram31_run0 0 0 5 6 (71566052402882) false = box30300_2_gram31_left := by decide +kernel

private def box30300_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram31_run0 0 0 5 6 (71566052402882) true).map Grid.toRows)
private def box30300_2_gram31_right : Option (Grid 12) := box30300_2_gram31_rightRows.map Grid.ofRows
private theorem box30300_2_gram31_right_eq : splitChild? row30300Orientation.signs box30300_2_gram31_run0 0 0 5 6 (71566052402882) true = box30300_2_gram31_right := by decide +kernel

private def box30300_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram31_left.bind (run row30300Orientation.signs 14 0x653263a13120321053a831a6a195a985a6852165619485649654a941))).map Grid.toRows)
private def box30300_2_gram32_run0 : Option (Grid 12) := box30300_2_gram32_run0Rows.map Grid.ofRows
private theorem box30300_2_gram32_run0_eq : (box30300_2_gram31_left.bind (run row30300Orientation.signs 14 0x653263a13120321053a831a6a195a985a6852165619485649654a941)) = box30300_2_gram32_run0 := by decide +kernel

private theorem box30300_2_gram32_run : box30300_2_gram31_left.bind (run row30300Orientation.signs 14 0x653263a13120321053a831a6a195a985a6852165619485649654a941) = box30300_2_gram32_run0 :=
  box30300_2_gram32_run0_eq

def box30300_2_gram32 : Tree 12 := .close 14 0x653263a13120321053a831a6a195a985a6852165619485649654a941
private theorem box30300_2_gram32_checked : box30300_2_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram32_run (by decide +kernel)

private def box30300_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram31_right.bind (run row30300Orientation.signs 13 0x83a5a385a365856353626352321053a8a6853165216585645362))).map Grid.toRows)
private def box30300_2_gram33_run0 : Option (Grid 12) := box30300_2_gram33_run0Rows.map Grid.ofRows
private theorem box30300_2_gram33_run0_eq : (box30300_2_gram31_right.bind (run row30300Orientation.signs 13 0x83a5a385a365856353626352321053a8a6853165216585645362)) = box30300_2_gram33_run0 := by decide +kernel

private theorem box30300_2_gram33_run : box30300_2_gram31_right.bind (run row30300Orientation.signs 13 0x83a5a385a365856353626352321053a8a6853165216585645362) = box30300_2_gram33_run0 :=
  box30300_2_gram33_run0_eq

def box30300_2_gram33 : Tree 12 := .close 13 0x83a5a385a365856353626352321053a8a6853165216585645362
private theorem box30300_2_gram33_checked : box30300_2_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram33_run (by decide +kernel)

def box30300_2_gram31 : Tree 12 := .split 22 0x3210a1953165536153a85398a3619361a9413120938621656194219498649654925496514265856491546154 5 6 (71566052402882) box30300_2_gram32 box30300_2_gram33
private theorem box30300_2_gram31_checked : box30300_2_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram31_run box30300_2_gram31_left_eq box30300_2_gram31_right_eq box30300_2_gram32_checked box30300_2_gram33_checked

def box30300_2_gram29 : Tree 12 := .split 0 0x0 4 5 (98503444083134) box30300_2_gram30 box30300_2_gram31
private theorem box30300_2_gram29_checked : box30300_2_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram29_run box30300_2_gram29_left_eq box30300_2_gram29_right_eq box30300_2_gram30_checked box30300_2_gram31_checked

private def box30300_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram28_right.bind (run row30300Orientation.signs 2 0xb465b165))).map Grid.toRows)
private def box30300_2_gram34_run0 : Option (Grid 12) := box30300_2_gram34_run0Rows.map Grid.ofRows
private theorem box30300_2_gram34_run0_eq : (box30300_2_gram28_right.bind (run row30300Orientation.signs 2 0xb465b165)) = box30300_2_gram34_run0 := by decide +kernel

private theorem box30300_2_gram34_run : box30300_2_gram28_right.bind (run row30300Orientation.signs 2 0xb465b165) = box30300_2_gram34_run0 :=
  box30300_2_gram34_run0_eq

private def box30300_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram34_run0 0 0 4 5 (98503444083134) false).map Grid.toRows)
private def box30300_2_gram34_left : Option (Grid 12) := box30300_2_gram34_leftRows.map Grid.ofRows
private theorem box30300_2_gram34_left_eq : splitChild? row30300Orientation.signs box30300_2_gram34_run0 0 0 4 5 (98503444083134) false = box30300_2_gram34_left := by decide +kernel

private def box30300_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram34_run0 0 0 4 5 (98503444083134) true).map Grid.toRows)
private def box30300_2_gram34_right : Option (Grid 12) := box30300_2_gram34_rightRows.map Grid.ofRows
private theorem box30300_2_gram34_right_eq : splitChild? row30300Orientation.signs box30300_2_gram34_run0 0 0 4 5 (98503444083134) true = box30300_2_gram34_right := by decide +kernel

private def box30300_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram34_left.bind (run row30300Orientation.signs 11 0xa36193b8a6b1b3613120a1952165b194a95491546154))).map Grid.toRows)
private def box30300_2_gram35_run0 : Option (Grid 12) := box30300_2_gram35_run0Rows.map Grid.ofRows
private theorem box30300_2_gram35_run0_eq : (box30300_2_gram34_left.bind (run row30300Orientation.signs 11 0xa36193b8a6b1b3613120a1952165b194a95491546154)) = box30300_2_gram35_run0 := by decide +kernel

private theorem box30300_2_gram35_run : box30300_2_gram34_left.bind (run row30300Orientation.signs 11 0xa36193b8a6b1b3613120a1952165b194a95491546154) = box30300_2_gram35_run0 :=
  box30300_2_gram35_run0_eq

private def box30300_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram35_run0 0 0 5 6 (93891061394481) false).map Grid.toRows)
private def box30300_2_gram35_left : Option (Grid 12) := box30300_2_gram35_leftRows.map Grid.ofRows
private theorem box30300_2_gram35_left_eq : splitChild? row30300Orientation.signs box30300_2_gram35_run0 0 0 5 6 (93891061394481) false = box30300_2_gram35_left := by decide +kernel

private def box30300_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram35_run0 0 0 5 6 (93891061394481) true).map Grid.toRows)
private def box30300_2_gram35_right : Option (Grid 12) := box30300_2_gram35_rightRows.map Grid.ofRows
private theorem box30300_2_gram35_right_eq : splitChild? row30300Orientation.signs box30300_2_gram35_run0 0 0 5 6 (93891061394481) true = box30300_2_gram35_right := by decide +kernel

private def box30300_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram35_left.bind (run row30300Orientation.signs 23 0x532121303120321053a8a3b7b385a365326531655362ba61321053a8b59831a6a685b16521656194986485649654))).map Grid.toRows)
private def box30300_2_gram36_run0 : Option (Grid 12) := box30300_2_gram36_run0Rows.map Grid.ofRows
private theorem box30300_2_gram36_run0_eq : (box30300_2_gram35_left.bind (run row30300Orientation.signs 23 0x532121303120321053a8a3b7b385a365326531655362ba61321053a8b59831a6a685b16521656194986485649654)) = box30300_2_gram36_run0 := by decide +kernel

private theorem box30300_2_gram36_run : box30300_2_gram35_left.bind (run row30300Orientation.signs 23 0x532121303120321053a8a3b7b385a365326531655362ba61321053a8b59831a6a685b16521656194986485649654) = box30300_2_gram36_run0 :=
  box30300_2_gram36_run0_eq

def box30300_2_gram36 : Tree 12 := .close 23 0x532121303120321053a8a3b7b385a365326531655362ba61321053a8b59831a6a685b16521656194986485649654
private theorem box30300_2_gram36_checked : box30300_2_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram36_run (by decide +kernel)

private def box30300_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram35_right.bind (run row30300Orientation.signs 15 0x536153623210316553a85398a36193613120b46521658564a65496546154))).map Grid.toRows)
private def box30300_2_gram37_run0 : Option (Grid 12) := box30300_2_gram37_run0Rows.map Grid.ofRows
private theorem box30300_2_gram37_run0_eq : (box30300_2_gram35_right.bind (run row30300Orientation.signs 15 0x536153623210316553a85398a36193613120b46521658564a65496546154)) = box30300_2_gram37_run0 := by decide +kernel

private theorem box30300_2_gram37_run : box30300_2_gram35_right.bind (run row30300Orientation.signs 15 0x536153623210316553a85398a36193613120b46521658564a65496546154) = box30300_2_gram37_run0 :=
  box30300_2_gram37_run0_eq

private def box30300_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram37_run0 0 0 4 5 (92592735928902) false).map Grid.toRows)
private def box30300_2_gram37_left : Option (Grid 12) := box30300_2_gram37_leftRows.map Grid.ofRows
private theorem box30300_2_gram37_left_eq : splitChild? row30300Orientation.signs box30300_2_gram37_run0 0 0 4 5 (92592735928902) false = box30300_2_gram37_left := by decide +kernel

private def box30300_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram37_run0 0 0 4 5 (92592735928902) true).map Grid.toRows)
private def box30300_2_gram37_right : Option (Grid 12) := box30300_2_gram37_rightRows.map Grid.ofRows
private theorem box30300_2_gram37_right_eq : splitChild? row30300Orientation.signs box30300_2_gram37_run0 0 0 4 5 (92592735928902) true = box30300_2_gram37_right := by decide +kernel

private def box30300_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram37_left.bind (run row30300Orientation.signs 18 0x865353626352853253613120321053a831a6a195a6858265216561948564a95496549154))).map Grid.toRows)
private def box30300_2_gram38_run0 : Option (Grid 12) := box30300_2_gram38_run0Rows.map Grid.ofRows
private theorem box30300_2_gram38_run0_eq : (box30300_2_gram37_left.bind (run row30300Orientation.signs 18 0x865353626352853253613120321053a831a6a195a6858265216561948564a95496549154)) = box30300_2_gram38_run0 := by decide +kernel

private theorem box30300_2_gram38_run : box30300_2_gram37_left.bind (run row30300Orientation.signs 18 0x865353626352853253613120321053a831a6a195a6858265216561948564a95496549154) = box30300_2_gram38_run0 :=
  box30300_2_gram38_run0_eq

def box30300_2_gram38 : Tree 12 := .close 18 0x865353626352853253613120321053a831a6a195a6858265216561948564a95496549154
private theorem box30300_2_gram38_checked : box30300_2_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram37_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram38_run (by decide +kernel)

private def box30300_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram37_right.bind (run row30300Orientation.signs 32 0x93a793a597a3a9735362a342973243a193613120321072a893b7b3a772b697b5b385a365326531a487a3a24343825362a342a6b1321075ba63a8b298a1953165b594b194a25492544382a6b1ba61a361a941321063a853a8a195b46543658265426531652165b19498648564a954a654965491546154))).map Grid.toRows)
private def box30300_2_gram39_run0 : Option (Grid 12) := box30300_2_gram39_run0Rows.map Grid.ofRows
private theorem box30300_2_gram39_run0_eq : (box30300_2_gram37_right.bind (run row30300Orientation.signs 32 0x93a793a597a3a9735362a342973243a193613120321072a893b7b3a772b697b5b385a365326531a487a3a24343825362a342a6b1321075ba63a8b298a1953165b594b194a25492544382a6b1ba61a361a941321063a853a8a195b46543658265426531652165b19498648564a954a654965491546154)) = box30300_2_gram39_run0 := by decide +kernel

private def box30300_2_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram39_run0.bind (run row30300Orientation.signs 27 0x93a793a597a3a9735362a342973243a193613120321072a893b7b3a772b697b5b385a365326531a487a3a24343825362a342a6b13210))).map Grid.toRows)
private def box30300_2_gram39_run32 : Option (Grid 12) := box30300_2_gram39_run32Rows.map Grid.ofRows
private theorem box30300_2_gram39_run32_eq : (box30300_2_gram39_run0.bind (run row30300Orientation.signs 27 0x93a793a597a3a9735362a342973243a193613120321072a893b7b3a772b697b5b385a365326531a487a3a24343825362a342a6b13210)) = box30300_2_gram39_run32 := by decide +kernel

private theorem box30300_2_gram39_run : box30300_2_gram37_right.bind (run row30300Orientation.signs 59 0x93a793a597a3a9735362a342973243a193613120321072a893b7b3a772b697b5b385a365326531a487a3a24343825362a342a6b1321075ba63a8b298a1953165b594b194a25492544382a6b1ba61a361a941321063a853a8a195b46543658265426531652165b19498648564a954a654965491546154) = box30300_2_gram39_run32 :=
  run_from_eq row30300Orientation.signs 32 27 0x93a793a597a3a9735362a342973243a193613120321072a893b7b3a772b697b5b385a365326531a487a3a24343825362a342a6b1321075ba63a8b298a1953165b594b194a25492544382a6b1ba61a361a941321063a853a8a195b46543658265426531652165b19498648564a954a654965491546154 box30300_2_gram39_run0_eq (box30300_2_gram39_run32_eq)

def box30300_2_gram39 : Tree 12 := .close 59 0x93a793a597a3a9735362a342973243a193613120321072a893b7b3a772b697b5b385a365326531a487a3a24343825362a342a6b1321075ba63a8b298a1953165b594b194a25492544382a6b1ba61a361a941321063a853a8a195b46543658265426531652165b19498648564a954a654965491546154
private theorem box30300_2_gram39_checked : box30300_2_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram37_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram39_run (by decide +kernel)

def box30300_2_gram37 : Tree 12 := .split 15 0x536153623210316553a85398a36193613120b46521658564a65496546154 4 5 (92592735928902) box30300_2_gram38 box30300_2_gram39
private theorem box30300_2_gram37_checked : box30300_2_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram37_run box30300_2_gram37_left_eq box30300_2_gram37_right_eq box30300_2_gram38_checked box30300_2_gram39_checked

def box30300_2_gram35 : Tree 12 := .split 11 0xa36193b8a6b1b3613120a1952165b194a95491546154 5 6 (93891061394481) box30300_2_gram36 box30300_2_gram37
private theorem box30300_2_gram35_checked : box30300_2_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram35_run box30300_2_gram35_left_eq box30300_2_gram35_right_eq box30300_2_gram36_checked box30300_2_gram37_checked

private def box30300_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram34_right.bind (run row30300Orientation.signs 19 0xa195a941a195a941a195b361a94193b8a195b194a95490514051a941b465a654a25491545042))).map Grid.toRows)
private def box30300_2_gram40_run0 : Option (Grid 12) := box30300_2_gram40_run0Rows.map Grid.ofRows
private theorem box30300_2_gram40_run0_eq : (box30300_2_gram34_right.bind (run row30300Orientation.signs 19 0xa195a941a195a941a195b361a94193b8a195b194a95490514051a941b465a654a25491545042)) = box30300_2_gram40_run0 := by decide +kernel

private theorem box30300_2_gram40_run : box30300_2_gram34_right.bind (run row30300Orientation.signs 19 0xa195a941a195a941a195b361a94193b8a195b194a95490514051a941b465a654a25491545042) = box30300_2_gram40_run0 :=
  box30300_2_gram40_run0_eq

private def box30300_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram40_run0 0 0 5 6 (93891061394481) false).map Grid.toRows)
private def box30300_2_gram40_left : Option (Grid 12) := box30300_2_gram40_leftRows.map Grid.ofRows
private theorem box30300_2_gram40_left_eq : splitChild? row30300Orientation.signs box30300_2_gram40_run0 0 0 5 6 (93891061394481) false = box30300_2_gram40_left := by decide +kernel

private def box30300_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram40_run0 0 0 5 6 (93891061394481) true).map Grid.toRows)
private def box30300_2_gram40_right : Option (Grid 12) := box30300_2_gram40_rightRows.map Grid.ofRows
private theorem box30300_2_gram40_right_eq : splitChild? row30300Orientation.signs box30300_2_gram40_run0 0 0 5 6 (93891061394481) true = box30300_2_gram40_right := by decide +kernel

private def box30300_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram40_left.bind (run row30300Orientation.signs 7 0x31207465b16521656154ba61a361))).map Grid.toRows)
private def box30300_2_gram41_run0 : Option (Grid 12) := box30300_2_gram41_run0Rows.map Grid.ofRows
private theorem box30300_2_gram41_run0_eq : (box30300_2_gram40_left.bind (run row30300Orientation.signs 7 0x31207465b16521656154ba61a361)) = box30300_2_gram41_run0 := by decide +kernel

private theorem box30300_2_gram41_run : box30300_2_gram40_left.bind (run row30300Orientation.signs 7 0x31207465b16521656154ba61a361) = box30300_2_gram41_run0 :=
  box30300_2_gram41_run0_eq

private def box30300_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram41_run0 0 0 4 5 (104414152237366) false).map Grid.toRows)
private def box30300_2_gram41_left : Option (Grid 12) := box30300_2_gram41_leftRows.map Grid.ofRows
private theorem box30300_2_gram41_left_eq : splitChild? row30300Orientation.signs box30300_2_gram41_run0 0 0 4 5 (104414152237366) false = box30300_2_gram41_left := by decide +kernel

private def box30300_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram41_run0 0 0 4 5 (104414152237366) true).map Grid.toRows)
private def box30300_2_gram41_right : Option (Grid 12) := box30300_2_gram41_rightRows.map Grid.ofRows
private theorem box30300_2_gram41_right_eq : splitChild? row30300Orientation.signs box30300_2_gram41_run0 0 0 4 5 (104414152237366) true = box30300_2_gram41_right := by decide +kernel

private def box30300_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram41_left.bind (run row30300Orientation.signs 26 0x93b7b3a797b5b38575a474a343825362a36193613120321075ba53a8b59831a6a195a68582654265216561949864856496549154))).map Grid.toRows)
private def box30300_2_gram42_run0 : Option (Grid 12) := box30300_2_gram42_run0Rows.map Grid.ofRows
private theorem box30300_2_gram42_run0_eq : (box30300_2_gram41_left.bind (run row30300Orientation.signs 26 0x93b7b3a797b5b38575a474a343825362a36193613120321075ba53a8b59831a6a195a68582654265216561949864856496549154)) = box30300_2_gram42_run0 := by decide +kernel

private theorem box30300_2_gram42_run : box30300_2_gram41_left.bind (run row30300Orientation.signs 26 0x93b7b3a797b5b38575a474a343825362a36193613120321075ba53a8b59831a6a195a68582654265216561949864856496549154) = box30300_2_gram42_run0 :=
  box30300_2_gram42_run0_eq

def box30300_2_gram42 : Tree 12 := .close 26 0x93b7b3a797b5b38575a474a343825362a36193613120321075ba53a8b59831a6a195a68582654265216561949864856496549154
private theorem box30300_2_gram42_checked : box30300_2_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram41_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram42_run (by decide +kernel)

private def box30300_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram41_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a39553629732976193617130321093b7b3a792a531a47263438276a19761b361a361a9417130321071a5a19531a4706343826052a6b176a1a361a94150213210319671a5a19521944392936175ba63a893a797b592a5b594b194a6b1ba61a36196514251a9413120a195b46582652165b1948564a6549654a25491546154))).map Grid.toRows)
private def box30300_2_gram43_run0 : Option (Grid 12) := box30300_2_gram43_run0Rows.map Grid.ofRows
private theorem box30300_2_gram43_run0_eq : (box30300_2_gram41_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a39553629732976193617130321093b7b3a792a531a47263438276a19761b361a361a9417130321071a5a19531a4706343826052a6b176a1a361a94150213210319671a5a19521944392936175ba63a893a797b592a5b594b194a6b1ba61a36196514251a9413120a195b46582652165b1948564a6549654a25491546154)) = box30300_2_gram43_run0 := by decide +kernel

private def box30300_2_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram43_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a39553629732976193617130321093b7b3a792a531a47263438276a19761b361a361a9417130321071a5a19531a4706343826052a6b176a1a361a9415021))).map Grid.toRows)
private def box30300_2_gram43_run32 : Option (Grid 12) := box30300_2_gram43_run32Rows.map Grid.ofRows
private theorem box30300_2_gram43_run32_eq : (box30300_2_gram43_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a39553629732976193617130321093b7b3a792a531a47263438276a19761b361a361a9417130321071a5a19531a4706343826052a6b176a1a361a9415021)) = box30300_2_gram43_run32 := by decide +kernel

private def box30300_2_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram43_run32.bind (run row30300Orientation.signs 1 0x93b7))).map Grid.toRows)
private def box30300_2_gram43_run64 : Option (Grid 12) := box30300_2_gram43_run64Rows.map Grid.ofRows
private theorem box30300_2_gram43_run64_eq : (box30300_2_gram43_run32.bind (run row30300Orientation.signs 1 0x93b7)) = box30300_2_gram43_run64 := by decide +kernel

private theorem box30300_2_gram43_run : box30300_2_gram41_right.bind (run row30300Orientation.signs 65 0x93b7b3a7a39553629732976193617130321093b7b3a792a531a47263438276a19761b361a361a9417130321071a5a19531a4706343826052a6b176a1a361a94150213210319671a5a19521944392936175ba63a893a797b592a5b594b194a6b1ba61a36196514251a9413120a195b46582652165b1948564a6549654a25491546154) = box30300_2_gram43_run64 :=
  run_from_eq row30300Orientation.signs 32 33 0x93b7b3a7a39553629732976193617130321093b7b3a792a531a47263438276a19761b361a361a9417130321071a5a19531a4706343826052a6b176a1a361a94150213210319671a5a19521944392936175ba63a893a797b592a5b594b194a6b1ba61a36196514251a9413120a195b46582652165b1948564a6549654a25491546154 box30300_2_gram43_run0_eq (run_from_eq row30300Orientation.signs 32 1 0x93b7b3a7a39553629732976193617130321093b7b3a792a531a47263438276a19761b361a361a9417130321071a5a19531a4706343826052a6b176a1a361a9415021 box30300_2_gram43_run32_eq (box30300_2_gram43_run64_eq))

def box30300_2_gram43 : Tree 12 := .close 65 0x93b7b3a7a39553629732976193617130321093b7b3a792a531a47263438276a19761b361a361a9417130321071a5a19531a4706343826052a6b176a1a361a94150213210319671a5a19521944392936175ba63a893a797b592a5b594b194a6b1ba61a36196514251a9413120a195b46582652165b1948564a6549654a25491546154
private theorem box30300_2_gram43_checked : box30300_2_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram43_run (by decide +kernel)

def box30300_2_gram41 : Tree 12 := .split 7 0x31207465b16521656154ba61a361 4 5 (104414152237366) box30300_2_gram42 box30300_2_gram43
private theorem box30300_2_gram41_checked : box30300_2_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram40_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram41_run box30300_2_gram41_left_eq box30300_2_gram41_right_eq box30300_2_gram42_checked box30300_2_gram43_checked

private def box30300_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram40_right.bind (run row30300Orientation.signs 32 0x539893b7b3a753a7ba86a39575a498649354439243825362a65297327432b3619361a210321096b863a893b7b3a797b592a575a431a498647263a0434382a652a342743240a1b361a210321031a47263a043438276a1a3613210319671a5a0834392809275ba96b863a893b7b3a7809697b5a265a042a6b1ba61b361a36193619061312075ba63a872b6a195b2652165b594b1946184b8648154a052a6b1ba61a361a9415021312093b853a8b298a1958195b4657465a2658265b165216598648564a65496546052a6b1a941))).map Grid.toRows)
private def box30300_2_gram44_run0 : Option (Grid 12) := box30300_2_gram44_run0Rows.map Grid.ofRows
private theorem box30300_2_gram44_run0_eq : (box30300_2_gram40_right.bind (run row30300Orientation.signs 32 0x539893b7b3a753a7ba86a39575a498649354439243825362a65297327432b3619361a210321096b863a893b7b3a797b592a575a431a498647263a0434382a652a342743240a1b361a210321031a47263a043438276a1a3613210319671a5a0834392809275ba96b863a893b7b3a7809697b5a265a042a6b1ba61b361a36193619061312075ba63a872b6a195b2652165b594b1946184b8648154a052a6b1ba61a361a9415021312093b853a8b298a1958195b4657465a2658265b165216598648564a65496546052a6b1a941)) = box30300_2_gram44_run0 := by decide +kernel

private def box30300_2_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram44_run0.bind (run row30300Orientation.signs 32 0x539893b7b3a753a7ba86a39575a498649354439243825362a65297327432b3619361a210321096b863a893b7b3a797b592a575a431a498647263a0434382a652a342743240a1b361a210321031a47263a043438276a1a3613210319671a5a0834392809275ba96b863a893b7b3a7809697b5a265a042a6b1ba61b361a36193619061312075ba63a872b6a195))).map Grid.toRows)
private def box30300_2_gram44_run32 : Option (Grid 12) := box30300_2_gram44_run32Rows.map Grid.ofRows
private theorem box30300_2_gram44_run32_eq : (box30300_2_gram44_run0.bind (run row30300Orientation.signs 32 0x539893b7b3a753a7ba86a39575a498649354439243825362a65297327432b3619361a210321096b863a893b7b3a797b592a575a431a498647263a0434382a652a342743240a1b361a210321031a47263a043438276a1a3613210319671a5a0834392809275ba96b863a893b7b3a7809697b5a265a042a6b1ba61b361a36193619061312075ba63a872b6a195)) = box30300_2_gram44_run32 := by decide +kernel

private def box30300_2_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram44_run32.bind (run row30300Orientation.signs 32 0x539893b7b3a753a7ba86a39575a498649354439243825362a65297327432b3619361a210321096b863a893b7b3a797b592a575a431a498647263a0434382a652a342743240a1b361a2103210))).map Grid.toRows)
private def box30300_2_gram44_run64 : Option (Grid 12) := box30300_2_gram44_run64Rows.map Grid.ofRows
private theorem box30300_2_gram44_run64_eq : (box30300_2_gram44_run32.bind (run row30300Orientation.signs 32 0x539893b7b3a753a7ba86a39575a498649354439243825362a65297327432b3619361a210321096b863a893b7b3a797b592a575a431a498647263a0434382a652a342743240a1b361a2103210)) = box30300_2_gram44_run64 := by decide +kernel

private def box30300_2_gram44_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram44_run64.bind (run row30300Orientation.signs 6 0x539893b7b3a753a7ba86a395))).map Grid.toRows)
private def box30300_2_gram44_run96 : Option (Grid 12) := box30300_2_gram44_run96Rows.map Grid.ofRows
private theorem box30300_2_gram44_run96_eq : (box30300_2_gram44_run64.bind (run row30300Orientation.signs 6 0x539893b7b3a753a7ba86a395)) = box30300_2_gram44_run96 := by decide +kernel

private theorem box30300_2_gram44_run : box30300_2_gram40_right.bind (run row30300Orientation.signs 102 0x539893b7b3a753a7ba86a39575a498649354439243825362a65297327432b3619361a210321096b863a893b7b3a797b592a575a431a498647263a0434382a652a342743240a1b361a210321031a47263a043438276a1a3613210319671a5a0834392809275ba96b863a893b7b3a7809697b5a265a042a6b1ba61b361a36193619061312075ba63a872b6a195b2652165b594b1946184b8648154a052a6b1ba61a361a9415021312093b853a8b298a1958195b4657465a2658265b165216598648564a65496546052a6b1a941) = box30300_2_gram44_run96 :=
  run_from_eq row30300Orientation.signs 32 70 0x539893b7b3a753a7ba86a39575a498649354439243825362a65297327432b3619361a210321096b863a893b7b3a797b592a575a431a498647263a0434382a652a342743240a1b361a210321031a47263a043438276a1a3613210319671a5a0834392809275ba96b863a893b7b3a7809697b5a265a042a6b1ba61b361a36193619061312075ba63a872b6a195b2652165b594b1946184b8648154a052a6b1ba61a361a9415021312093b853a8b298a1958195b4657465a2658265b165216598648564a65496546052a6b1a941 box30300_2_gram44_run0_eq (run_from_eq row30300Orientation.signs 32 38 0x539893b7b3a753a7ba86a39575a498649354439243825362a65297327432b3619361a210321096b863a893b7b3a797b592a575a431a498647263a0434382a652a342743240a1b361a210321031a47263a043438276a1a3613210319671a5a0834392809275ba96b863a893b7b3a7809697b5a265a042a6b1ba61b361a36193619061312075ba63a872b6a195 box30300_2_gram44_run32_eq (run_from_eq row30300Orientation.signs 32 6 0x539893b7b3a753a7ba86a39575a498649354439243825362a65297327432b3619361a210321096b863a893b7b3a797b592a575a431a498647263a0434382a652a342743240a1b361a2103210 box30300_2_gram44_run64_eq (box30300_2_gram44_run96_eq)))

def box30300_2_gram44 : Tree 12 := .close 102 0x539893b7b3a753a7ba86a39575a498649354439243825362a65297327432b3619361a210321096b863a893b7b3a797b592a575a431a498647263a0434382a652a342743240a1b361a210321031a47263a043438276a1a3613210319671a5a0834392809275ba96b863a893b7b3a7809697b5a265a042a6b1ba61b361a36193619061312075ba63a872b6a195b2652165b594b1946184b8648154a052a6b1ba61a361a9415021312093b853a8b298a1958195b4657465a2658265b165216598648564a65496546052a6b1a941
private theorem box30300_2_gram44_checked : box30300_2_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram44_run (by decide +kernel)

def box30300_2_gram40 : Tree 12 := .split 19 0xa195a941a195a941a195b361a94193b8a195b194a95490514051a941b465a654a25491545042 5 6 (93891061394481) box30300_2_gram41 box30300_2_gram44
private theorem box30300_2_gram40_checked : box30300_2_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram40_run box30300_2_gram40_left_eq box30300_2_gram40_right_eq box30300_2_gram41_checked box30300_2_gram44_checked

def box30300_2_gram34 : Tree 12 := .split 2 0xb465b165 4 5 (98503444083134) box30300_2_gram35 box30300_2_gram40
private theorem box30300_2_gram34_checked : box30300_2_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram34_run box30300_2_gram34_left_eq box30300_2_gram34_right_eq box30300_2_gram35_checked box30300_2_gram40_checked

def box30300_2_gram28 : Tree 12 := .split 3 0xa94121949154 5 6 (82728556898682) box30300_2_gram29 box30300_2_gram34
private theorem box30300_2_gram28_checked : box30300_2_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram28_run box30300_2_gram28_left_eq box30300_2_gram28_right_eq box30300_2_gram29_checked box30300_2_gram34_checked

def box30300_2_gram18 : Tree 12 := .split 0 0x0 4 5 (86682027774670) box30300_2_gram19 box30300_2_gram28
private theorem box30300_2_gram18_checked : box30300_2_gram18.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram18_run box30300_2_gram18_left_eq box30300_2_gram18_right_eq box30300_2_gram19_checked box30300_2_gram28_checked

def box30300_2_gram6 : Tree 12 := .split 0 0x0 5 6 (60403547907083) box30300_2_gram7 box30300_2_gram18
theorem box30300_2_gram6_checked : box30300_2_gram6.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram6_run box30300_2_gram6_left_eq box30300_2_gram6_right_eq box30300_2_gram7_checked box30300_2_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

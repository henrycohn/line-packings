module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14.Bounds

/-! # Gram checks for row 27704 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram1_right.bind (run row27704Orientation.signs 11 0x52313210213032102130321021303210213032102130))).map Grid.toRows)
private def box27704_14_gram57_run0 : Option (Grid 12) := box27704_14_gram57_run0Rows.map Grid.ofRows
private theorem box27704_14_gram57_run0_eq : (box27704_14_gram1_right.bind (run row27704Orientation.signs 11 0x52313210213032102130321021303210213032102130)) = box27704_14_gram57_run0 := by decide +kernel

private theorem box27704_14_gram57_run : box27704_14_gram1_right.bind (run row27704Orientation.signs 11 0x52313210213032102130321021303210213032102130) = box27704_14_gram57_run0 :=
  box27704_14_gram57_run0_eq

private def box27704_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram57_run0 0 0 0 8 (76870494558632) false).map Grid.toRows)
private def box27704_14_gram57_left : Option (Grid 12) := box27704_14_gram57_leftRows.map Grid.ofRows
private theorem box27704_14_gram57_left_eq : splitChild? row27704Orientation.signs box27704_14_gram57_run0 0 0 0 8 (76870494558632) false = box27704_14_gram57_left := by decide +kernel

private def box27704_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram57_run0 0 0 0 8 (76870494558632) true).map Grid.toRows)
private def box27704_14_gram57_right : Option (Grid 12) := box27704_14_gram57_rightRows.map Grid.ofRows
private theorem box27704_14_gram57_right_eq : splitChild? row27704Orientation.signs box27704_14_gram57_run0 0 0 0 8 (76870494558632) true = box27704_14_gram57_right := by decide +kernel

private theorem box27704_14_gram58_run : box27704_14_gram57_left.bind (run row27704Orientation.signs 0 0x0) = box27704_14_gram57_left :=
  run_from_zero row27704Orientation.signs 0 box27704_14_gram57_left

private def box27704_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram57_left 0 0 0 8 (54794006694653) false).map Grid.toRows)
private def box27704_14_gram58_left : Option (Grid 12) := box27704_14_gram58_leftRows.map Grid.ofRows
private theorem box27704_14_gram58_left_eq : splitChild? row27704Orientation.signs box27704_14_gram57_left 0 0 0 8 (54794006694653) false = box27704_14_gram58_left := by decide +kernel

private def box27704_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram57_left 0 0 0 8 (54794006694653) true).map Grid.toRows)
private def box27704_14_gram58_right : Option (Grid 12) := box27704_14_gram58_rightRows.map Grid.ofRows
private theorem box27704_14_gram58_right_eq : splitChild? row27704Orientation.signs box27704_14_gram57_left 0 0 0 8 (54794006694653) true = box27704_14_gram58_right := by decide +kernel

private theorem box27704_14_gram59_run : box27704_14_gram58_left.bind (run row27704Orientation.signs 0 0x0) = box27704_14_gram58_left :=
  run_from_zero row27704Orientation.signs 0 box27704_14_gram58_left

private def box27704_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram58_left 0 0 0 8 (43755762762663) false).map Grid.toRows)
private def box27704_14_gram59_left : Option (Grid 12) := box27704_14_gram59_leftRows.map Grid.ofRows
private theorem box27704_14_gram59_left_eq : splitChild? row27704Orientation.signs box27704_14_gram58_left 0 0 0 8 (43755762762663) false = box27704_14_gram59_left := by decide +kernel

private def box27704_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram58_left 0 0 0 8 (43755762762663) true).map Grid.toRows)
private def box27704_14_gram59_right : Option (Grid 12) := box27704_14_gram59_rightRows.map Grid.ofRows
private theorem box27704_14_gram59_right_eq : splitChild? row27704Orientation.signs box27704_14_gram58_left 0 0 0 8 (43755762762663) true = box27704_14_gram59_right := by decide +kernel

private def box27704_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram59_left.bind (run row27704Orientation.signs 9 0x8490b19391839083a0814081849091808130))).map Grid.toRows)
private def box27704_14_gram60_run0 : Option (Grid 12) := box27704_14_gram60_run0Rows.map Grid.ofRows
private theorem box27704_14_gram60_run0_eq : (box27704_14_gram59_left.bind (run row27704Orientation.signs 9 0x8490b19391839083a0814081849091808130)) = box27704_14_gram60_run0 := by decide +kernel

private theorem box27704_14_gram60_run : box27704_14_gram59_left.bind (run row27704Orientation.signs 9 0x8490b19391839083a0814081849091808130) = box27704_14_gram60_run0 :=
  box27704_14_gram60_run0_eq

private def box27704_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram60_run0 0 0 2 3 (99195184572644) false).map Grid.toRows)
private def box27704_14_gram60_left : Option (Grid 12) := box27704_14_gram60_leftRows.map Grid.ofRows
private theorem box27704_14_gram60_left_eq : splitChild? row27704Orientation.signs box27704_14_gram60_run0 0 0 2 3 (99195184572644) false = box27704_14_gram60_left := by decide +kernel

private def box27704_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram60_run0 0 0 2 3 (99195184572644) true).map Grid.toRows)
private def box27704_14_gram60_right : Option (Grid 12) := box27704_14_gram60_rightRows.map Grid.ofRows
private theorem box27704_14_gram60_right_eq : splitChild? row27704Orientation.signs box27704_14_gram60_run0 0 0 2 3 (99195184572644) true = box27704_14_gram60_right := by decide +kernel

private def box27704_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram60_left.bind (run row27704Orientation.signs 32 0x42a7a261a480a6b8a165a082ba21a6218621a6b8a2b8a1b5a2746132ba218621a480a1b561b565b3b182a082ba326521a321a27452b3b263a382a182a480b296a08261324281923182302130))).map Grid.toRows)
private def box27704_14_gram61_run0 : Option (Grid 12) := box27704_14_gram61_run0Rows.map Grid.ofRows
private theorem box27704_14_gram61_run0_eq : (box27704_14_gram60_left.bind (run row27704Orientation.signs 32 0x42a7a261a480a6b8a165a082ba21a6218621a6b8a2b8a1b5a2746132ba218621a480a1b561b565b3b182a082ba326521a321a27452b3b263a382a182a480b296a08261324281923182302130)) = box27704_14_gram61_run0 := by decide +kernel

private def box27704_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram61_run0.bind (run row27704Orientation.signs 6 0x42a7a261a480a6b8a165a082))).map Grid.toRows)
private def box27704_14_gram61_run32 : Option (Grid 12) := box27704_14_gram61_run32Rows.map Grid.ofRows
private theorem box27704_14_gram61_run32_eq : (box27704_14_gram61_run0.bind (run row27704Orientation.signs 6 0x42a7a261a480a6b8a165a082)) = box27704_14_gram61_run32 := by decide +kernel

private theorem box27704_14_gram61_run : box27704_14_gram60_left.bind (run row27704Orientation.signs 38 0x42a7a261a480a6b8a165a082ba21a6218621a6b8a2b8a1b5a2746132ba218621a480a1b561b565b3b182a082ba326521a321a27452b3b263a382a182a480b296a08261324281923182302130) = box27704_14_gram61_run32 :=
  run_from_eq row27704Orientation.signs 32 6 0x42a7a261a480a6b8a165a082ba21a6218621a6b8a2b8a1b5a2746132ba218621a480a1b561b565b3b182a082ba326521a321a27452b3b263a382a182a480b296a08261324281923182302130 box27704_14_gram61_run0_eq (box27704_14_gram61_run32_eq)

def box27704_14_gram61 : Tree 12 := .close 38 0x42a7a261a480a6b8a165a082ba21a6218621a6b8a2b8a1b5a2746132ba218621a480a1b561b565b3b182a082ba326521a321a27452b3b263a382a182a480b296a08261324281923182302130
private theorem box27704_14_gram61_checked : box27704_14_gram61.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram60_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram61_run (by decide +kernel)

private def box27704_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram60_right.bind (run row27704Orientation.signs 9 0xa274a48042803210a0828230213032102130))).map Grid.toRows)
private def box27704_14_gram62_run0 : Option (Grid 12) := box27704_14_gram62_run0Rows.map Grid.ofRows
private theorem box27704_14_gram62_run0_eq : (box27704_14_gram60_right.bind (run row27704Orientation.signs 9 0xa274a48042803210a0828230213032102130)) = box27704_14_gram62_run0 := by decide +kernel

private theorem box27704_14_gram62_run : box27704_14_gram60_right.bind (run row27704Orientation.signs 9 0xa274a48042803210a0828230213032102130) = box27704_14_gram62_run0 :=
  box27704_14_gram62_run0_eq

private def box27704_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram62_run0 0 0 0 8 (38236640796668) false).map Grid.toRows)
private def box27704_14_gram62_left : Option (Grid 12) := box27704_14_gram62_leftRows.map Grid.ofRows
private theorem box27704_14_gram62_left_eq : splitChild? row27704Orientation.signs box27704_14_gram62_run0 0 0 0 8 (38236640796668) false = box27704_14_gram62_left := by decide +kernel

private def box27704_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram62_run0 0 0 0 8 (38236640796668) true).map Grid.toRows)
private def box27704_14_gram62_right : Option (Grid 12) := box27704_14_gram62_rightRows.map Grid.ofRows
private theorem box27704_14_gram62_right_eq : splitChild? row27704Orientation.signs box27704_14_gram62_run0 0 0 0 8 (38236640796668) true = box27704_14_gram62_right := by decide +kernel

private def box27704_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram62_left.bind (run row27704Orientation.signs 31 0xa084a083a382a472a352a251532152b8b2a852a8ba85a274b263a18285415431a4804380a297b2969283a082974242814081923184909280918082308130))).map Grid.toRows)
private def box27704_14_gram63_run0 : Option (Grid 12) := box27704_14_gram63_run0Rows.map Grid.ofRows
private theorem box27704_14_gram63_run0_eq : (box27704_14_gram62_left.bind (run row27704Orientation.signs 31 0xa084a083a382a472a352a251532152b8b2a852a8ba85a274b263a18285415431a4804380a297b2969283a082974242814081923184909280918082308130)) = box27704_14_gram63_run0 := by decide +kernel

private theorem box27704_14_gram63_run : box27704_14_gram62_left.bind (run row27704Orientation.signs 31 0xa084a083a382a472a352a251532152b8b2a852a8ba85a274b263a18285415431a4804380a297b2969283a082974242814081923184909280918082308130) = box27704_14_gram63_run0 :=
  box27704_14_gram63_run0_eq

def box27704_14_gram63 : Tree 12 := .close 31 0xa084a083a382a472a352a251532152b8b2a852a8ba85a274b263a18285415431a4804380a297b2969283a082974242814081923184909280918082308130
private theorem box27704_14_gram63_checked : box27704_14_gram63.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram63_run (by decide +kernel)

private def box27704_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram62_right.bind (run row27704Orientation.signs 21 0xa25152b8b2a8a297b263a1829742852152a8a297b29692839742ba814281854154319231438082308130))).map Grid.toRows)
private def box27704_14_gram64_run0 : Option (Grid 12) := box27704_14_gram64_run0Rows.map Grid.ofRows
private theorem box27704_14_gram64_run0_eq : (box27704_14_gram62_right.bind (run row27704Orientation.signs 21 0xa25152b8b2a8a297b263a1829742852152a8a297b29692839742ba814281854154319231438082308130)) = box27704_14_gram64_run0 := by decide +kernel

private theorem box27704_14_gram64_run : box27704_14_gram62_right.bind (run row27704Orientation.signs 21 0xa25152b8b2a8a297b263a1829742852152a8a297b29692839742ba814281854154319231438082308130) = box27704_14_gram64_run0 :=
  box27704_14_gram64_run0_eq

def box27704_14_gram64 : Tree 12 := .close 21 0xa25152b8b2a8a297b263a1829742852152a8a297b29692839742ba814281854154319231438082308130
private theorem box27704_14_gram64_checked : box27704_14_gram64.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram64_run (by decide +kernel)

def box27704_14_gram62 : Tree 12 := .split 9 0xa274a48042803210a0828230213032102130 0 8 (38236640796668) box27704_14_gram63 box27704_14_gram64
private theorem box27704_14_gram62_checked : box27704_14_gram62.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram62_run box27704_14_gram62_left_eq box27704_14_gram62_right_eq box27704_14_gram63_checked box27704_14_gram64_checked

def box27704_14_gram60 : Tree 12 := .split 9 0x8490b19391839083a0814081849091808130 2 3 (99195184572644) box27704_14_gram61 box27704_14_gram62
private theorem box27704_14_gram60_checked : box27704_14_gram60.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram60_run box27704_14_gram60_left_eq box27704_14_gram60_right_eq box27704_14_gram61_checked box27704_14_gram62_checked

private def box27704_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram59_right.bind (run row27704Orientation.signs 15 0x4081a0828490a2878742428140818490b296928391839083408182308130))).map Grid.toRows)
private def box27704_14_gram65_run0 : Option (Grid 12) := box27704_14_gram65_run0Rows.map Grid.ofRows
private theorem box27704_14_gram65_run0_eq : (box27704_14_gram59_right.bind (run row27704Orientation.signs 15 0x4081a0828490a2878742428140818490b296928391839083408182308130)) = box27704_14_gram65_run0 := by decide +kernel

private theorem box27704_14_gram65_run : box27704_14_gram59_right.bind (run row27704Orientation.signs 15 0x4081a0828490a2878742428140818490b296928391839083408182308130) = box27704_14_gram65_run0 :=
  box27704_14_gram65_run0_eq

private def box27704_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram65_run0 0 0 2 3 (99195184572644) false).map Grid.toRows)
private def box27704_14_gram65_left : Option (Grid 12) := box27704_14_gram65_leftRows.map Grid.ofRows
private theorem box27704_14_gram65_left_eq : splitChild? row27704Orientation.signs box27704_14_gram65_run0 0 0 2 3 (99195184572644) false = box27704_14_gram65_left := by decide +kernel

private def box27704_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram65_run0 0 0 2 3 (99195184572644) true).map Grid.toRows)
private def box27704_14_gram65_right : Option (Grid 12) := box27704_14_gram65_rightRows.map Grid.ofRows
private theorem box27704_14_gram65_right_eq : splitChild? row27704Orientation.signs box27704_14_gram65_run0 0 0 2 3 (99195184572644) true = box27704_14_gram65_right := by decide +kernel

private def box27704_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram65_left.bind (run row27704Orientation.signs 24 0x216565b352a3a382a3526132532152a8a2976194a2746492974285415421a48052b39283b26342814280918082302130))).map Grid.toRows)
private def box27704_14_gram66_run0 : Option (Grid 12) := box27704_14_gram66_run0Rows.map Grid.ofRows
private theorem box27704_14_gram66_run0_eq : (box27704_14_gram65_left.bind (run row27704Orientation.signs 24 0x216565b352a3a382a3526132532152a8a2976194a2746492974285415421a48052b39283b26342814280918082302130)) = box27704_14_gram66_run0 := by decide +kernel

private theorem box27704_14_gram66_run : box27704_14_gram65_left.bind (run row27704Orientation.signs 24 0x216565b352a3a382a3526132532152a8a2976194a2746492974285415421a48052b39283b26342814280918082302130) = box27704_14_gram66_run0 :=
  box27704_14_gram66_run0_eq

def box27704_14_gram66 : Tree 12 := .close 24 0x216565b352a3a382a3526132532152a8a2976194a2746492974285415421a48052b39283b26342814280918082302130
private theorem box27704_14_gram66_checked : box27704_14_gram66.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram66_run (by decide +kernel)

private def box27704_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram65_right.bind (run row27704Orientation.signs 32 0xa4724281a251a4802130321052a8a29752b39283b263a182a0829742852182302130321052a8a297b296a274928397424281854154319231a48043804280918082302130))).map Grid.toRows)
private def box27704_14_gram67_run0 : Option (Grid 12) := box27704_14_gram67_run0Rows.map Grid.ofRows
private theorem box27704_14_gram67_run0_eq : (box27704_14_gram65_right.bind (run row27704Orientation.signs 32 0xa4724281a251a4802130321052a8a29752b39283b263a182a0829742852182302130321052a8a297b296a274928397424281854154319231a48043804280918082302130)) = box27704_14_gram67_run0 := by decide +kernel

private def box27704_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram67_run0.bind (run row27704Orientation.signs 2 0xa4724281))).map Grid.toRows)
private def box27704_14_gram67_run32 : Option (Grid 12) := box27704_14_gram67_run32Rows.map Grid.ofRows
private theorem box27704_14_gram67_run32_eq : (box27704_14_gram67_run0.bind (run row27704Orientation.signs 2 0xa4724281)) = box27704_14_gram67_run32 := by decide +kernel

private theorem box27704_14_gram67_run : box27704_14_gram65_right.bind (run row27704Orientation.signs 34 0xa4724281a251a4802130321052a8a29752b39283b263a182a0829742852182302130321052a8a297b296a274928397424281854154319231a48043804280918082302130) = box27704_14_gram67_run32 :=
  run_from_eq row27704Orientation.signs 32 2 0xa4724281a251a4802130321052a8a29752b39283b263a182a0829742852182302130321052a8a297b296a274928397424281854154319231a48043804280918082302130 box27704_14_gram67_run0_eq (box27704_14_gram67_run32_eq)

def box27704_14_gram67 : Tree 12 := .close 34 0xa4724281a251a4802130321052a8a29752b39283b263a182a0829742852182302130321052a8a297b296a274928397424281854154319231a48043804280918082302130
private theorem box27704_14_gram67_checked : box27704_14_gram67.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram67_run (by decide +kernel)

def box27704_14_gram65 : Tree 12 := .split 15 0x4081a0828490a2878742428140818490b296928391839083408182308130 2 3 (99195184572644) box27704_14_gram66 box27704_14_gram67
private theorem box27704_14_gram65_checked : box27704_14_gram65.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram65_run box27704_14_gram65_left_eq box27704_14_gram65_right_eq box27704_14_gram66_checked box27704_14_gram67_checked

def box27704_14_gram59 : Tree 12 := .split 0 0x0 0 8 (43755762762663) box27704_14_gram60 box27704_14_gram65
private theorem box27704_14_gram59_checked : box27704_14_gram59.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram59_run box27704_14_gram59_left_eq box27704_14_gram59_right_eq box27704_14_gram60_checked box27704_14_gram65_checked

private def box27704_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram58_right.bind (run row27704Orientation.signs 6 0x40819283a083908382308130))).map Grid.toRows)
private def box27704_14_gram68_run0 : Option (Grid 12) := box27704_14_gram68_run0Rows.map Grid.ofRows
private theorem box27704_14_gram68_run0_eq : (box27704_14_gram58_right.bind (run row27704Orientation.signs 6 0x40819283a083908382308130)) = box27704_14_gram68_run0 := by decide +kernel

private theorem box27704_14_gram68_run : box27704_14_gram58_right.bind (run row27704Orientation.signs 6 0x40819283a083908382308130) = box27704_14_gram68_run0 :=
  box27704_14_gram68_run0_eq

private def box27704_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram68_run0 0 0 0 8 (65832250626642) false).map Grid.toRows)
private def box27704_14_gram68_left : Option (Grid 12) := box27704_14_gram68_leftRows.map Grid.ofRows
private theorem box27704_14_gram68_left_eq : splitChild? row27704Orientation.signs box27704_14_gram68_run0 0 0 0 8 (65832250626642) false = box27704_14_gram68_left := by decide +kernel

private def box27704_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram68_run0 0 0 0 8 (65832250626642) true).map Grid.toRows)
private def box27704_14_gram68_right : Option (Grid 12) := box27704_14_gram68_rightRows.map Grid.ofRows
private theorem box27704_14_gram68_right_eq : splitChild? row27704Orientation.signs box27704_14_gram68_run0 0 0 0 8 (65832250626642) true = box27704_14_gram68_right := by decide +kernel

private def box27704_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram68_left.bind (run row27704Orientation.signs 32 0x108381a2a1525261a2512180612052a86098a297a274a193a382a18261325261854186215421a4904280974061206098a27465b352b381939283b2637092a0828621a490849082306120321065b86098a274a08261324081854186215421a4908490a4804280918021809740a28752b39283b263a08287426132408184904280874082303210a287b29661949283908364927092b98297428742428140819231702184909180218082308130))).map Grid.toRows)
private def box27704_14_gram69_run0 : Option (Grid 12) := box27704_14_gram69_run0Rows.map Grid.ofRows
private theorem box27704_14_gram69_run0_eq : (box27704_14_gram68_left.bind (run row27704Orientation.signs 32 0x108381a2a1525261a2512180612052a86098a297a274a193a382a18261325261854186215421a4904280974061206098a27465b352b381939283b2637092a0828621a490849082306120321065b86098a274a08261324081854186215421a4908490a4804280918021809740a28752b39283b263a08287426132408184904280874082303210a287b29661949283908364927092b98297428742428140819231702184909180218082308130)) = box27704_14_gram69_run0 := by decide +kernel

private def box27704_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram69_run0.bind (run row27704Orientation.signs 32 0x108381a2a1525261a2512180612052a86098a297a274a193a382a18261325261854186215421a4904280974061206098a27465b352b381939283b2637092a0828621a490849082306120321065b86098a274a08261324081854186215421a4908490a4804280918021809740))).map Grid.toRows)
private def box27704_14_gram69_run32 : Option (Grid 12) := box27704_14_gram69_run32Rows.map Grid.ofRows
private theorem box27704_14_gram69_run32_eq : (box27704_14_gram69_run0.bind (run row27704Orientation.signs 32 0x108381a2a1525261a2512180612052a86098a297a274a193a382a18261325261854186215421a4904280974061206098a27465b352b381939283b2637092a0828621a490849082306120321065b86098a274a08261324081854186215421a4908490a4804280918021809740)) = box27704_14_gram69_run32 := by decide +kernel

private def box27704_14_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram69_run32.bind (run row27704Orientation.signs 22 0x108381a2a1525261a2512180612052a86098a297a274a193a382a18261325261854186215421a49042809740))).map Grid.toRows)
private def box27704_14_gram69_run64 : Option (Grid 12) := box27704_14_gram69_run64Rows.map Grid.ofRows
private theorem box27704_14_gram69_run64_eq : (box27704_14_gram69_run32.bind (run row27704Orientation.signs 22 0x108381a2a1525261a2512180612052a86098a297a274a193a382a18261325261854186215421a49042809740)) = box27704_14_gram69_run64 := by decide +kernel

private theorem box27704_14_gram69_run : box27704_14_gram68_left.bind (run row27704Orientation.signs 86 0x108381a2a1525261a2512180612052a86098a297a274a193a382a18261325261854186215421a4904280974061206098a27465b352b381939283b2637092a0828621a490849082306120321065b86098a274a08261324081854186215421a4908490a4804280918021809740a28752b39283b263a08287426132408184904280874082303210a287b29661949283908364927092b98297428742428140819231702184909180218082308130) = box27704_14_gram69_run64 :=
  run_from_eq row27704Orientation.signs 32 54 0x108381a2a1525261a2512180612052a86098a297a274a193a382a18261325261854186215421a4904280974061206098a27465b352b381939283b2637092a0828621a490849082306120321065b86098a274a08261324081854186215421a4908490a4804280918021809740a28752b39283b263a08287426132408184904280874082303210a287b29661949283908364927092b98297428742428140819231702184909180218082308130 box27704_14_gram69_run0_eq (run_from_eq row27704Orientation.signs 32 22 0x108381a2a1525261a2512180612052a86098a297a274a193a382a18261325261854186215421a4904280974061206098a27465b352b381939283b2637092a0828621a490849082306120321065b86098a274a08261324081854186215421a4908490a4804280918021809740 box27704_14_gram69_run32_eq (box27704_14_gram69_run64_eq))

def box27704_14_gram69 : Tree 12 := .close 86 0x108381a2a1525261a2512180612052a86098a297a274a193a382a18261325261854186215421a4904280974061206098a27465b352b381939283b2637092a0828621a490849082306120321065b86098a274a08261324081854186215421a4908490a4804280918021809740a28752b39283b263a08287426132408184904280874082303210a287b29661949283908364927092b98297428742428140819231702184909180218082308130
private theorem box27704_14_gram69_checked : box27704_14_gram69.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram69_run (by decide +kernel)

private def box27704_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram68_right.bind (run row27704Orientation.signs 32 0xa182a15252a8a297a274428185415421a4908490a480974052b3b2637092a0829742a287b2969283a0839083b982a18270828742428140818741849082308130))).map Grid.toRows)
private def box27704_14_gram70_run0 : Option (Grid 12) := box27704_14_gram70_run0Rows.map Grid.ofRows
private theorem box27704_14_gram70_run0_eq : (box27704_14_gram68_right.bind (run row27704Orientation.signs 32 0xa182a15252a8a297a274428185415421a4908490a480974052b3b2637092a0829742a287b2969283a0839083b982a18270828742428140818741849082308130)) = box27704_14_gram70_run0 := by decide +kernel

private theorem box27704_14_gram70_run : box27704_14_gram68_right.bind (run row27704Orientation.signs 32 0xa182a15252a8a297a274428185415421a4908490a480974052b3b2637092a0829742a287b2969283a0839083b982a18270828742428140818741849082308130) = box27704_14_gram70_run0 :=
  box27704_14_gram70_run0_eq

def box27704_14_gram70 : Tree 12 := .close 32 0xa182a15252a8a297a274428185415421a4908490a480974052b3b2637092a0829742a287b2969283a0839083b982a18270828742428140818741849082308130
private theorem box27704_14_gram70_checked : box27704_14_gram70.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram70_run (by decide +kernel)

def box27704_14_gram68 : Tree 12 := .split 6 0x40819283a083908382308130 0 8 (65832250626642) box27704_14_gram69 box27704_14_gram70
private theorem box27704_14_gram68_checked : box27704_14_gram68.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram68_run box27704_14_gram68_left_eq box27704_14_gram68_right_eq box27704_14_gram69_checked box27704_14_gram70_checked

def box27704_14_gram58 : Tree 12 := .split 0 0x0 0 8 (54794006694653) box27704_14_gram59 box27704_14_gram68
private theorem box27704_14_gram58_checked : box27704_14_gram58.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram58_run box27704_14_gram58_left_eq box27704_14_gram58_right_eq box27704_14_gram59_checked box27704_14_gram68_checked

private def box27704_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram57_right.bind (run row27704Orientation.signs 8 0x52b39283a0839083b263b28182308130))).map Grid.toRows)
private def box27704_14_gram71_run0 : Option (Grid 12) := box27704_14_gram71_run0Rows.map Grid.ofRows
private theorem box27704_14_gram71_run0_eq : (box27704_14_gram57_right.bind (run row27704Orientation.signs 8 0x52b39283a0839083b263b28182308130)) = box27704_14_gram71_run0 := by decide +kernel

private theorem box27704_14_gram71_run : box27704_14_gram57_right.bind (run row27704Orientation.signs 8 0x52b39283a0839083b263b28182308130) = box27704_14_gram71_run0 :=
  box27704_14_gram71_run0_eq

private def box27704_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram71_run0 0 0 0 8 (98946982422611) false).map Grid.toRows)
private def box27704_14_gram71_left : Option (Grid 12) := box27704_14_gram71_leftRows.map Grid.ofRows
private theorem box27704_14_gram71_left_eq : splitChild? row27704Orientation.signs box27704_14_gram71_run0 0 0 0 8 (98946982422611) false = box27704_14_gram71_left := by decide +kernel

private def box27704_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram71_run0 0 0 0 8 (98946982422611) true).map Grid.toRows)
private def box27704_14_gram71_right : Option (Grid 12) := box27704_14_gram71_rightRows.map Grid.ofRows
private theorem box27704_14_gram71_right_eq : splitChild? row27704Orientation.signs box27704_14_gram71_run0 0 0 0 8 (98946982422611) true = box27704_14_gram71_right := by decide +kernel

private def box27704_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram71_left.bind (run row27704Orientation.signs 25 0x9740719270924081849097407092526197426132428140818490918061949283908364927082428140818490918082308130))).map Grid.toRows)
private def box27704_14_gram72_run0 : Option (Grid 12) := box27704_14_gram72_run0Rows.map Grid.ofRows
private theorem box27704_14_gram72_run0_eq : (box27704_14_gram71_left.bind (run row27704Orientation.signs 25 0x9740719270924081849097407092526197426132428140818490918061949283908364927082428140818490918082308130)) = box27704_14_gram72_run0 := by decide +kernel

private theorem box27704_14_gram72_run : box27704_14_gram71_left.bind (run row27704Orientation.signs 25 0x9740719270924081849097407092526197426132428140818490918061949283908364927082428140818490918082308130) = box27704_14_gram72_run0 :=
  box27704_14_gram72_run0_eq

private def box27704_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram72_run0 0 0 0 8 (87908738490621) false).map Grid.toRows)
private def box27704_14_gram72_left : Option (Grid 12) := box27704_14_gram72_leftRows.map Grid.ofRows
private theorem box27704_14_gram72_left_eq : splitChild? row27704Orientation.signs box27704_14_gram72_run0 0 0 0 8 (87908738490621) false = box27704_14_gram72_left := by decide +kernel

private def box27704_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram72_run0 0 0 0 8 (87908738490621) true).map Grid.toRows)
private def box27704_14_gram72_right : Option (Grid 12) := box27704_14_gram72_rightRows.map Grid.ofRows
private theorem box27704_14_gram72_right_eq : splitChild? row27704Orientation.signs box27704_14_gram72_run0 0 0 0 8 (87908738490621) true = box27704_14_gram72_right := by decide +kernel

private def box27704_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram72_left.bind (run row27704Orientation.signs 25 0xa4724281a251a490a18052a8a297a097a2877092a08297408740a28790837092408187419231852187908490918082308130))).map Grid.toRows)
private def box27704_14_gram73_run0 : Option (Grid 12) := box27704_14_gram73_run0Rows.map Grid.ofRows
private theorem box27704_14_gram73_run0_eq : (box27704_14_gram72_left.bind (run row27704Orientation.signs 25 0xa4724281a251a490a18052a8a297a097a2877092a08297408740a28790837092408187419231852187908490918082308130)) = box27704_14_gram73_run0 := by decide +kernel

private theorem box27704_14_gram73_run : box27704_14_gram72_left.bind (run row27704Orientation.signs 25 0xa4724281a251a490a18052a8a297a097a2877092a08297408740a28790837092408187419231852187908490918082308130) = box27704_14_gram73_run0 :=
  box27704_14_gram73_run0_eq

def box27704_14_gram73 : Tree 12 := .close 25 0xa4724281a251a490a18052a8a297a097a2877092a08297408740a28790837092408187419231852187908490918082308130
private theorem box27704_14_gram73_checked : box27704_14_gram73.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram72_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram73_run (by decide +kernel)

private def box27704_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram72_right.bind (run row27704Orientation.signs 22 0xa182a15252a952a8a297a274a19395218521a49091809740a283928390837092a08242819541918082308130))).map Grid.toRows)
private def box27704_14_gram74_run0 : Option (Grid 12) := box27704_14_gram74_run0Rows.map Grid.ofRows
private theorem box27704_14_gram74_run0_eq : (box27704_14_gram72_right.bind (run row27704Orientation.signs 22 0xa182a15252a952a8a297a274a19395218521a49091809740a283928390837092a08242819541918082308130)) = box27704_14_gram74_run0 := by decide +kernel

private theorem box27704_14_gram74_run : box27704_14_gram72_right.bind (run row27704Orientation.signs 22 0xa182a15252a952a8a297a274a19395218521a49091809740a283928390837092a08242819541918082308130) = box27704_14_gram74_run0 :=
  box27704_14_gram74_run0_eq

def box27704_14_gram74 : Tree 12 := .close 22 0xa182a15252a952a8a297a274a19395218521a49091809740a283928390837092a08242819541918082308130
private theorem box27704_14_gram74_checked : box27704_14_gram74.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram72_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram74_run (by decide +kernel)

def box27704_14_gram72 : Tree 12 := .split 25 0x9740719270924081849097407092526197426132428140818490918061949283908364927082428140818490918082308130 0 8 (87908738490621) box27704_14_gram73 box27704_14_gram74
private theorem box27704_14_gram72_checked : box27704_14_gram72.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box27704_14_gram72_run box27704_14_gram72_left_eq box27704_14_gram72_right_eq box27704_14_gram73_checked box27704_14_gram74_checked

private def box27704_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram71_right.bind (run row27704Orientation.signs 15 0x709297407092974070829742428187419283a08390837182874182308130))).map Grid.toRows)
private def box27704_14_gram75_run0 : Option (Grid 12) := box27704_14_gram75_run0Rows.map Grid.ofRows
private theorem box27704_14_gram75_run0_eq : (box27704_14_gram71_right.bind (run row27704Orientation.signs 15 0x709297407092974070829742428187419283a08390837182874182308130)) = box27704_14_gram75_run0 := by decide +kernel

private theorem box27704_14_gram75_run : box27704_14_gram71_right.bind (run row27704Orientation.signs 15 0x709297407092974070829742428187419283a08390837182874182308130) = box27704_14_gram75_run0 :=
  box27704_14_gram75_run0_eq

private def box27704_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram75_run0 0 0 0 8 (109985226354600) false).map Grid.toRows)
private def box27704_14_gram75_left : Option (Grid 12) := box27704_14_gram75_leftRows.map Grid.ofRows
private theorem box27704_14_gram75_left_eq : splitChild? row27704Orientation.signs box27704_14_gram75_run0 0 0 0 8 (109985226354600) false = box27704_14_gram75_left := by decide +kernel

private def box27704_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram75_run0 0 0 0 8 (109985226354600) true).map Grid.toRows)
private def box27704_14_gram75_right : Option (Grid 12) := box27704_14_gram75_rightRows.map Grid.ofRows
private theorem box27704_14_gram75_right_eq : splitChild? row27704Orientation.signs box27704_14_gram75_run0 0 0 0 8 (109985226354600) true = box27704_14_gram75_right := by decide +kernel

private def box27704_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram75_left.bind (run row27704Orientation.signs 19 0x972070a992a7a297a097a27497a0a490a290a970974090837092a08242814081974082308130))).map Grid.toRows)
private def box27704_14_gram76_run0 : Option (Grid 12) := box27704_14_gram76_run0Rows.map Grid.ofRows
private theorem box27704_14_gram76_run0_eq : (box27704_14_gram75_left.bind (run row27704Orientation.signs 19 0x972070a992a7a297a097a27497a0a490a290a970974090837092a08242814081974082308130)) = box27704_14_gram76_run0 := by decide +kernel

private theorem box27704_14_gram76_run : box27704_14_gram75_left.bind (run row27704Orientation.signs 19 0x972070a992a7a297a097a27497a0a490a290a970974090837092a08242814081974082308130) = box27704_14_gram76_run0 :=
  box27704_14_gram76_run0_eq

def box27704_14_gram76 : Tree 12 := .close 19 0x972070a992a7a297a097a27497a0a490a290a970974090837092a08242814081974082308130
private theorem box27704_14_gram76_checked : box27704_14_gram76.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram75_left = true :=
  Tree.checkToFrom_close_eq box27704_14_gram76_run (by decide +kernel)

private def box27704_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram75_right.bind (run row27704Orientation.signs 10 0xa970972070a99283a08390837092a08297408230))).map Grid.toRows)
private def box27704_14_gram77_run0 : Option (Grid 12) := box27704_14_gram77_run0Rows.map Grid.ofRows
private theorem box27704_14_gram77_run0_eq : (box27704_14_gram75_right.bind (run row27704Orientation.signs 10 0xa970972070a99283a08390837092a08297408230)) = box27704_14_gram77_run0 := by decide +kernel

private theorem box27704_14_gram77_run : box27704_14_gram75_right.bind (run row27704Orientation.signs 10 0xa970972070a99283a08390837092a08297408230) = box27704_14_gram77_run0 :=
  box27704_14_gram77_run0_eq

def box27704_14_gram77 : Tree 12 := .close 10 0xa970972070a99283a08390837092a08297408230
private theorem box27704_14_gram77_checked : box27704_14_gram77.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box27704_14_gram77_run (by decide +kernel)

def box27704_14_gram75 : Tree 12 := .split 15 0x709297407092974070829742428187419283a08390837182874182308130 0 8 (109985226354600) box27704_14_gram76 box27704_14_gram77
private theorem box27704_14_gram75_checked : box27704_14_gram75.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram71_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram75_run box27704_14_gram75_left_eq box27704_14_gram75_right_eq box27704_14_gram76_checked box27704_14_gram77_checked

def box27704_14_gram71 : Tree 12 := .split 8 0x52b39283a0839083b263b28182308130 0 8 (98946982422611) box27704_14_gram72 box27704_14_gram75
private theorem box27704_14_gram71_checked : box27704_14_gram71.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram71_run box27704_14_gram71_left_eq box27704_14_gram71_right_eq box27704_14_gram72_checked box27704_14_gram75_checked

def box27704_14_gram57 : Tree 12 := .split 11 0x52313210213032102130321021303210213032102130 0 8 (76870494558632) box27704_14_gram58 box27704_14_gram71
theorem box27704_14_gram57_checked : box27704_14_gram57.checkToFrom row27704Orientation.signs (fun _ => false) box27704_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_14_gram57_run box27704_14_gram57_left_eq box27704_14_gram57_right_eq box27704_14_gram58_checked box27704_14_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

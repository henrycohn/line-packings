module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.Bounds

/-! # Gram checks for row 27704 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram1_right.bind (run row27704Orientation.signs 12 0x523132106132213032102130321021303210213032102130))).map Grid.toRows)
private def box27704_12_gram45_run0 : Option (Grid 12) := box27704_12_gram45_run0Rows.map Grid.ofRows
private theorem box27704_12_gram45_run0_eq : (box27704_12_gram1_right.bind (run row27704Orientation.signs 12 0x523132106132213032102130321021303210213032102130)) = box27704_12_gram45_run0 := by decide +kernel

private theorem box27704_12_gram45_run : box27704_12_gram1_right.bind (run row27704Orientation.signs 12 0x523132106132213032102130321021303210213032102130) = box27704_12_gram45_run0 :=
  box27704_12_gram45_run0_eq

private def box27704_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram45_run0 0 0 0 8 (75137100611486) false).map Grid.toRows)
private def box27704_12_gram45_left : Option (Grid 12) := box27704_12_gram45_leftRows.map Grid.ofRows
private theorem box27704_12_gram45_left_eq : splitChild? row27704Orientation.signs box27704_12_gram45_run0 0 0 0 8 (75137100611486) false = box27704_12_gram45_left := by decide +kernel

private def box27704_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram45_run0 0 0 0 8 (75137100611486) true).map Grid.toRows)
private def box27704_12_gram45_right : Option (Grid 12) := box27704_12_gram45_rightRows.map Grid.ofRows
private theorem box27704_12_gram45_right_eq : splitChild? row27704Orientation.signs box27704_12_gram45_run0 0 0 0 8 (75137100611486) true = box27704_12_gram45_right := by decide +kernel

private theorem box27704_12_gram46_run : box27704_12_gram45_left.bind (run row27704Orientation.signs 0 0x0) = box27704_12_gram45_left :=
  run_from_zero row27704Orientation.signs 0 box27704_12_gram45_left

private def box27704_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram45_left 0 0 0 8 (52894859058627) false).map Grid.toRows)
private def box27704_12_gram46_left : Option (Grid 12) := box27704_12_gram46_leftRows.map Grid.ofRows
private theorem box27704_12_gram46_left_eq : splitChild? row27704Orientation.signs box27704_12_gram45_left 0 0 0 8 (52894859058627) false = box27704_12_gram46_left := by decide +kernel

private def box27704_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram45_left 0 0 0 8 (52894859058627) true).map Grid.toRows)
private def box27704_12_gram46_right : Option (Grid 12) := box27704_12_gram46_rightRows.map Grid.ofRows
private theorem box27704_12_gram46_right_eq : splitChild? row27704Orientation.signs box27704_12_gram45_left 0 0 0 8 (52894859058627) true = box27704_12_gram46_right := by decide +kernel

private def box27704_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram46_left.bind (run row27704Orientation.signs 3 0x849040818490))).map Grid.toRows)
private def box27704_12_gram47_run0 : Option (Grid 12) := box27704_12_gram47_run0Rows.map Grid.ofRows
private theorem box27704_12_gram47_run0_eq : (box27704_12_gram46_left.bind (run row27704Orientation.signs 3 0x849040818490)) = box27704_12_gram47_run0 := by decide +kernel

private theorem box27704_12_gram47_run : box27704_12_gram46_left.bind (run row27704Orientation.signs 3 0x849040818490) = box27704_12_gram47_run0 :=
  box27704_12_gram47_run0_eq

private def box27704_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram47_run0 0 0 0 8 (41773738282197) false).map Grid.toRows)
private def box27704_12_gram47_left : Option (Grid 12) := box27704_12_gram47_leftRows.map Grid.ofRows
private theorem box27704_12_gram47_left_eq : splitChild? row27704Orientation.signs box27704_12_gram47_run0 0 0 0 8 (41773738282197) false = box27704_12_gram47_left := by decide +kernel

private def box27704_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram47_run0 0 0 0 8 (41773738282197) true).map Grid.toRows)
private def box27704_12_gram47_right : Option (Grid 12) := box27704_12_gram47_rightRows.map Grid.ofRows
private theorem box27704_12_gram47_right_eq : splitChild? row27704Orientation.signs box27704_12_gram47_run0 0 0 0 8 (41773738282197) true = box27704_12_gram47_right := by decide +kernel

private def box27704_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram47_left.bind (run row27704Orientation.signs 17 0xa274a480a082a274a480a082b2964281a08192318490918390834081918082308130))).map Grid.toRows)
private def box27704_12_gram48_run0 : Option (Grid 12) := box27704_12_gram48_run0Rows.map Grid.ofRows
private theorem box27704_12_gram48_run0_eq : (box27704_12_gram47_left.bind (run row27704Orientation.signs 17 0xa274a480a082a274a480a082b2964281a08192318490918390834081918082308130)) = box27704_12_gram48_run0 := by decide +kernel

private theorem box27704_12_gram48_run : box27704_12_gram47_left.bind (run row27704Orientation.signs 17 0xa274a480a082a274a480a082b2964281a08192318490918390834081918082308130) = box27704_12_gram48_run0 :=
  box27704_12_gram48_run0_eq

private def box27704_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram48_run0 0 0 2 3 (97659951915072) false).map Grid.toRows)
private def box27704_12_gram48_left : Option (Grid 12) := box27704_12_gram48_leftRows.map Grid.ofRows
private theorem box27704_12_gram48_left_eq : splitChild? row27704Orientation.signs box27704_12_gram48_run0 0 0 2 3 (97659951915072) false = box27704_12_gram48_left := by decide +kernel

private def box27704_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram48_run0 0 0 2 3 (97659951915072) true).map Grid.toRows)
private def box27704_12_gram48_right : Option (Grid 12) := box27704_12_gram48_rightRows.map Grid.ofRows
private theorem box27704_12_gram48_right_eq : splitChild? row27704Orientation.signs box27704_12_gram48_run0 0 0 2 3 (97659951915072) true = box27704_12_gram48_right := by decide +kernel

private def box27704_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram48_left.bind (run row27704Orientation.signs 28 0xa084a082a472a261a6b842a7a1b5a2746132ba218621a480a2b8a1b561b5a274b182a082ba32b132a480a274b263a382a082428182302130))).map Grid.toRows)
private def box27704_12_gram49_run0 : Option (Grid 12) := box27704_12_gram49_run0Rows.map Grid.ofRows
private theorem box27704_12_gram49_run0_eq : (box27704_12_gram48_left.bind (run row27704Orientation.signs 28 0xa084a082a472a261a6b842a7a1b5a2746132ba218621a480a2b8a1b561b5a274b182a082ba32b132a480a274b263a382a082428182302130)) = box27704_12_gram49_run0 := by decide +kernel

private theorem box27704_12_gram49_run : box27704_12_gram48_left.bind (run row27704Orientation.signs 28 0xa084a082a472a261a6b842a7a1b5a2746132ba218621a480a2b8a1b561b5a274b182a082ba32b132a480a274b263a382a082428182302130) = box27704_12_gram49_run0 :=
  box27704_12_gram49_run0_eq

def box27704_12_gram49 : Tree 12 := .close 28 0xa084a082a472a261a6b842a7a1b5a2746132ba218621a480a2b8a1b561b5a274b182a082ba32b132a480a274b263a382a082428182302130
private theorem box27704_12_gram49_checked : box27704_12_gram49.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram49_run (by decide +kernel)

private def box27704_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram48_right.bind (run row27704Orientation.signs 25 0x842142a7a480a2b8b263a082ba32823021303210a274b263a382a480823021303210b296a274a08242819231428082302130))).map Grid.toRows)
private def box27704_12_gram50_run0 : Option (Grid 12) := box27704_12_gram50_run0Rows.map Grid.ofRows
private theorem box27704_12_gram50_run0_eq : (box27704_12_gram48_right.bind (run row27704Orientation.signs 25 0x842142a7a480a2b8b263a082ba32823021303210a274b263a382a480823021303210b296a274a08242819231428082302130)) = box27704_12_gram50_run0 := by decide +kernel

private theorem box27704_12_gram50_run : box27704_12_gram48_right.bind (run row27704Orientation.signs 25 0x842142a7a480a2b8b263a082ba32823021303210a274b263a382a480823021303210b296a274a08242819231428082302130) = box27704_12_gram50_run0 :=
  box27704_12_gram50_run0_eq

def box27704_12_gram50 : Tree 12 := .close 25 0x842142a7a480a2b8b263a082ba32823021303210a274b263a382a480823021303210b296a274a08242819231428082302130
private theorem box27704_12_gram50_checked : box27704_12_gram50.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram50_run (by decide +kernel)

def box27704_12_gram48 : Tree 12 := .split 17 0xa274a480a082a274a480a082b2964281a08192318490918390834081918082308130 2 3 (97659951915072) box27704_12_gram49 box27704_12_gram50
private theorem box27704_12_gram48_checked : box27704_12_gram48.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram48_run box27704_12_gram48_left_eq box27704_12_gram48_right_eq box27704_12_gram49_checked box27704_12_gram50_checked

private def box27704_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram47_right.bind (run row27704Orientation.signs 32 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472ba324281a251a0518521532150218490a48052a8a1b5a27465b3819352635043a382a182a082ba3242814081a051852153218490a48043804280918052a8a1b5a27481935043a382a182a082ba32428140818541542150218490a480438042809180a27481935263a382a082428140818490a48042809180a27465b38193b182a0824281408165218490a48042809180a28752b38193b263a0828742428140818490428091808740a287b2969283908387427042428140818490428082308130))).map Grid.toRows)
private def box27704_12_gram51_run0 : Option (Grid 12) := box27704_12_gram51_run0Rows.map Grid.ofRows
private theorem box27704_12_gram51_run0_eq : (box27704_12_gram47_right.bind (run row27704Orientation.signs 32 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472ba324281a251a0518521532150218490a48052a8a1b5a27465b3819352635043a382a182a082ba3242814081a051852153218490a48043804280918052a8a1b5a27481935043a382a182a082ba32428140818541542150218490a480438042809180a27481935263a382a082428140818490a48042809180a27465b38193b182a0824281408165218490a48042809180a28752b38193b263a0828742428140818490428091808740a287b2969283908387427042428140818490428082308130)) = box27704_12_gram51_run0 := by decide +kernel

private def box27704_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram51_run0.bind (run row27704Orientation.signs 32 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472ba324281a251a0518521532150218490a48052a8a1b5a27465b3819352635043a382a182a082ba3242814081a051852153218490a48043804280918052a8a1b5a27481935043a382a182a082ba32428140818541542150218490a480438042809180a27481935263a382a082428140818490a48042809180a27465b38193b182))).map Grid.toRows)
private def box27704_12_gram51_run32 : Option (Grid 12) := box27704_12_gram51_run32Rows.map Grid.ofRows
private theorem box27704_12_gram51_run32_eq : (box27704_12_gram51_run0.bind (run row27704Orientation.signs 32 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472ba324281a251a0518521532150218490a48052a8a1b5a27465b3819352635043a382a182a082ba3242814081a051852153218490a48043804280918052a8a1b5a27481935043a382a182a082ba32428140818541542150218490a480438042809180a27481935263a382a082428140818490a48042809180a27465b38193b182)) = box27704_12_gram51_run32 := by decide +kernel

private def box27704_12_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram51_run32.bind (run row27704Orientation.signs 32 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472ba324281a251a0518521532150218490a48052a8a1b5a27465b3819352635043a382a182a082ba3242814081a051852153218490a48043804280918052a8a1b5))).map Grid.toRows)
private def box27704_12_gram51_run64 : Option (Grid 12) := box27704_12_gram51_run64Rows.map Grid.ofRows
private theorem box27704_12_gram51_run64_eq : (box27704_12_gram51_run32.bind (run row27704Orientation.signs 32 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472ba324281a251a0518521532150218490a48052a8a1b5a27465b3819352635043a382a182a082ba3242814081a051852153218490a48043804280918052a8a1b5)) = box27704_12_gram51_run64 := by decide +kernel

private def box27704_12_gram51_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram51_run64.bind (run row27704Orientation.signs 19 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472))).map Grid.toRows)
private def box27704_12_gram51_run96 : Option (Grid 12) := box27704_12_gram51_run96Rows.map Grid.ofRows
private theorem box27704_12_gram51_run96_eq : (box27704_12_gram51_run64.bind (run row27704Orientation.signs 19 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472)) = box27704_12_gram51_run96 := by decide +kernel

private theorem box27704_12_gram51_run : box27704_12_gram47_right.bind (run row27704Orientation.signs 115 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472ba324281a251a0518521532150218490a48052a8a1b5a27465b3819352635043a382a182a082ba3242814081a051852153218490a48043804280918052a8a1b5a27481935043a382a182a082ba32428140818541542150218490a480438042809180a27481935263a382a082428140818490a48042809180a27465b38193b182a0824281408165218490a48042809180a28752b38193b263a0828742428140818490428091808740a287b2969283908387427042428140818490428082308130) = box27704_12_gram51_run96 :=
  run_from_eq row27704Orientation.signs 32 83 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472ba324281a251a0518521532150218490a48052a8a1b5a27465b3819352635043a382a182a082ba3242814081a051852153218490a48043804280918052a8a1b5a27481935043a382a182a082ba32428140818541542150218490a480438042809180a27481935263a382a082428140818490a48042809180a27465b38193b182a0824281408165218490a48042809180a28752b38193b263a0828742428140818490428091808740a287b2969283908387427042428140818490428082308130 box27704_12_gram51_run0_eq (run_from_eq row27704Orientation.signs 32 51 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472ba324281a251a0518521532150218490a48052a8a1b5a27465b3819352635043a382a182a082ba3242814081a051852153218490a48043804280918052a8a1b5a27481935043a382a182a082ba32428140818541542150218490a480438042809180a27481935263a382a082428140818490a48042809180a27465b38193b182 box27704_12_gram51_run32_eq (run_from_eq row27704Orientation.signs 32 19 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472ba324281a251a0518521532150218490a48052a8a1b5a27465b3819352635043a382a182a082ba3242814081a051852153218490a48043804280918052a8a1b5 box27704_12_gram51_run64_eq (box27704_12_gram51_run96_eq)))

def box27704_12_gram51 : Tree 12 := .close 115 0x90a5a09550a4a084a472a25195415431952153215021a48052a8a1b5a2745263a182a082a472ba324281a251a0518521532150218490a48052a8a1b5a27465b3819352635043a382a182a082ba3242814081a051852153218490a48043804280918052a8a1b5a27481935043a382a182a082ba32428140818541542150218490a480438042809180a27481935263a382a082428140818490a48042809180a27465b38193b182a0824281408165218490a48042809180a28752b38193b263a0828742428140818490428091808740a287b2969283908387427042428140818490428082308130
private theorem box27704_12_gram51_checked : box27704_12_gram51.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram51_run (by decide +kernel)

def box27704_12_gram47 : Tree 12 := .split 3 0x849040818490 0 8 (41773738282197) box27704_12_gram48 box27704_12_gram51
private theorem box27704_12_gram47_checked : box27704_12_gram47.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram47_run box27704_12_gram47_left_eq box27704_12_gram47_right_eq box27704_12_gram48_checked box27704_12_gram51_checked

private def box27704_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram46_right.bind (run row27704Orientation.signs 12 0x408184906194649242814081928391839083918082308130))).map Grid.toRows)
private def box27704_12_gram52_run0 : Option (Grid 12) := box27704_12_gram52_run0Rows.map Grid.ofRows
private theorem box27704_12_gram52_run0_eq : (box27704_12_gram46_right.bind (run row27704Orientation.signs 12 0x408184906194649242814081928391839083918082308130)) = box27704_12_gram52_run0 := by decide +kernel

private theorem box27704_12_gram52_run : box27704_12_gram46_right.bind (run row27704Orientation.signs 12 0x408184906194649242814081928391839083918082308130) = box27704_12_gram52_run0 :=
  box27704_12_gram52_run0_eq

private def box27704_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram52_run0 0 0 0 8 (64015979835056) false).map Grid.toRows)
private def box27704_12_gram52_left : Option (Grid 12) := box27704_12_gram52_leftRows.map Grid.ofRows
private theorem box27704_12_gram52_left_eq : splitChild? row27704Orientation.signs box27704_12_gram52_run0 0 0 0 8 (64015979835056) false = box27704_12_gram52_left := by decide +kernel

private def box27704_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram52_run0 0 0 0 8 (64015979835056) true).map Grid.toRows)
private def box27704_12_gram52_right : Option (Grid 12) := box27704_12_gram52_rightRows.map Grid.ofRows
private theorem box27704_12_gram52_right_eq : splitChild? row27704Orientation.signs box27704_12_gram52_run0 0 0 0 8 (64015979835056) true = box27704_12_gram52_right := by decide +kernel

private def box27704_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram52_left.bind (run row27704Orientation.signs 32 0xb162b1525261b2512180612052a86098a297a27465b39283b1328541862165215421a4908490a48042809740823052b3b2637092a082974261323210a287b2966194928390836492874240817021849042809180218082308130))).map Grid.toRows)
private def box27704_12_gram53_run0 : Option (Grid 12) := box27704_12_gram53_run0Rows.map Grid.ofRows
private theorem box27704_12_gram53_run0_eq : (box27704_12_gram52_left.bind (run row27704Orientation.signs 32 0xb162b1525261b2512180612052a86098a297a27465b39283b1328541862165215421a4908490a48042809740823052b3b2637092a082974261323210a287b2966194928390836492874240817021849042809180218082308130)) = box27704_12_gram53_run0 := by decide +kernel

private def box27704_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram53_run0.bind (run row27704Orientation.signs 13 0xb162b1525261b2512180612052a86098a297a27465b39283b132))).map Grid.toRows)
private def box27704_12_gram53_run32 : Option (Grid 12) := box27704_12_gram53_run32Rows.map Grid.ofRows
private theorem box27704_12_gram53_run32_eq : (box27704_12_gram53_run0.bind (run row27704Orientation.signs 13 0xb162b1525261b2512180612052a86098a297a27465b39283b132)) = box27704_12_gram53_run32 := by decide +kernel

private theorem box27704_12_gram53_run : box27704_12_gram52_left.bind (run row27704Orientation.signs 45 0xb162b1525261b2512180612052a86098a297a27465b39283b1328541862165215421a4908490a48042809740823052b3b2637092a082974261323210a287b2966194928390836492874240817021849042809180218082308130) = box27704_12_gram53_run32 :=
  run_from_eq row27704Orientation.signs 32 13 0xb162b1525261b2512180612052a86098a297a27465b39283b1328541862165215421a4908490a48042809740823052b3b2637092a082974261323210a287b2966194928390836492874240817021849042809180218082308130 box27704_12_gram53_run0_eq (box27704_12_gram53_run32_eq)

def box27704_12_gram53 : Tree 12 := .close 45 0xb162b1525261b2512180612052a86098a297a27465b39283b1328541862165215421a4908490a48042809740823052b3b2637092a082974261323210a287b2966194928390836492874240817021849042809180218082308130
private theorem box27704_12_gram53_checked : box27704_12_gram53.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram53_run (by decide +kernel)

private def box27704_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram52_right.bind (run row27704Orientation.signs 32 0x652152a8a297a27465b3854165215421a4908490974052b3b26361927092974261324281a081408184909180b29661949283a083908370826481408186218490918082308130))).map Grid.toRows)
private def box27704_12_gram54_run0 : Option (Grid 12) := box27704_12_gram54_run0Rows.map Grid.ofRows
private theorem box27704_12_gram54_run0_eq : (box27704_12_gram52_right.bind (run row27704Orientation.signs 32 0x652152a8a297a27465b3854165215421a4908490974052b3b26361927092974261324281a081408184909180b29661949283a083908370826481408186218490918082308130)) = box27704_12_gram54_run0 := by decide +kernel

private def box27704_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram54_run0.bind (run row27704Orientation.signs 3 0x652152a8a297))).map Grid.toRows)
private def box27704_12_gram54_run32 : Option (Grid 12) := box27704_12_gram54_run32Rows.map Grid.ofRows
private theorem box27704_12_gram54_run32_eq : (box27704_12_gram54_run0.bind (run row27704Orientation.signs 3 0x652152a8a297)) = box27704_12_gram54_run32 := by decide +kernel

private theorem box27704_12_gram54_run : box27704_12_gram52_right.bind (run row27704Orientation.signs 35 0x652152a8a297a27465b3854165215421a4908490974052b3b26361927092974261324281a081408184909180b29661949283a083908370826481408186218490918082308130) = box27704_12_gram54_run32 :=
  run_from_eq row27704Orientation.signs 32 3 0x652152a8a297a27465b3854165215421a4908490974052b3b26361927092974261324281a081408184909180b29661949283a083908370826481408186218490918082308130 box27704_12_gram54_run0_eq (box27704_12_gram54_run32_eq)

def box27704_12_gram54 : Tree 12 := .close 35 0x652152a8a297a27465b3854165215421a4908490974052b3b26361927092974261324281a081408184909180b29661949283a083908370826481408186218490918082308130
private theorem box27704_12_gram54_checked : box27704_12_gram54.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram54_run (by decide +kernel)

def box27704_12_gram52 : Tree 12 := .split 12 0x408184906194649242814081928391839083918082308130 0 8 (64015979835056) box27704_12_gram53 box27704_12_gram54
private theorem box27704_12_gram52_checked : box27704_12_gram52.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram52_run box27704_12_gram52_left_eq box27704_12_gram52_right_eq box27704_12_gram53_checked box27704_12_gram54_checked

def box27704_12_gram46 : Tree 12 := .split 0 0x0 0 8 (52894859058627) box27704_12_gram47 box27704_12_gram52
private theorem box27704_12_gram46_checked : box27704_12_gram46.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram46_run box27704_12_gram46_left_eq box27704_12_gram46_right_eq box27704_12_gram47_checked box27704_12_gram52_checked

private def box27704_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram45_right.bind (run row27704Orientation.signs 9 0x65b361b3b132652152b39083b263b2818230))).map Grid.toRows)
private def box27704_12_gram55_run0 : Option (Grid 12) := box27704_12_gram55_run0Rows.map Grid.ofRows
private theorem box27704_12_gram55_run0_eq : (box27704_12_gram45_right.bind (run row27704Orientation.signs 9 0x65b361b3b132652152b39083b263b2818230)) = box27704_12_gram55_run0 := by decide +kernel

private theorem box27704_12_gram55_run : box27704_12_gram45_right.bind (run row27704Orientation.signs 9 0x65b361b3b132652152b39083b263b2818230) = box27704_12_gram55_run0 :=
  box27704_12_gram55_run0_eq

private def box27704_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram55_run0 0 0 0 8 (97379342164345) false).map Grid.toRows)
private def box27704_12_gram55_left : Option (Grid 12) := box27704_12_gram55_leftRows.map Grid.ofRows
private theorem box27704_12_gram55_left_eq : splitChild? row27704Orientation.signs box27704_12_gram55_run0 0 0 0 8 (97379342164345) false = box27704_12_gram55_left := by decide +kernel

private def box27704_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram55_run0 0 0 0 8 (97379342164345) true).map Grid.toRows)
private def box27704_12_gram55_right : Option (Grid 12) := box27704_12_gram55_rightRows.map Grid.ofRows
private theorem box27704_12_gram55_right_eq : splitChild? row27704Orientation.signs box27704_12_gram55_run0 0 0 0 8 (97379342164345) true = box27704_12_gram55_right := by decide +kernel

private def box27704_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram55_left.bind (run row27704Orientation.signs 28 0x9740408154217092849097407092408152618490974070926132619492839083708297426481428140818741923186218490918082308130))).map Grid.toRows)
private def box27704_12_gram56_run0 : Option (Grid 12) := box27704_12_gram56_run0Rows.map Grid.ofRows
private theorem box27704_12_gram56_run0_eq : (box27704_12_gram55_left.bind (run row27704Orientation.signs 28 0x9740408154217092849097407092408152618490974070926132619492839083708297426481428140818741923186218490918082308130)) = box27704_12_gram56_run0 := by decide +kernel

private theorem box27704_12_gram56_run : box27704_12_gram55_left.bind (run row27704Orientation.signs 28 0x9740408154217092849097407092408152618490974070926132619492839083708297426481428140818741923186218490918082308130) = box27704_12_gram56_run0 :=
  box27704_12_gram56_run0_eq

private def box27704_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram56_run0 0 0 0 8 (86258221387915) false).map Grid.toRows)
private def box27704_12_gram56_left : Option (Grid 12) := box27704_12_gram56_leftRows.map Grid.ofRows
private theorem box27704_12_gram56_left_eq : splitChild? row27704Orientation.signs box27704_12_gram56_run0 0 0 0 8 (86258221387915) false = box27704_12_gram56_left := by decide +kernel

private def box27704_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram56_run0 0 0 0 8 (86258221387915) true).map Grid.toRows)
private def box27704_12_gram56_right : Option (Grid 12) := box27704_12_gram56_rightRows.map Grid.ofRows
private theorem box27704_12_gram56_right_eq : splitChild? row27704Orientation.signs box27704_12_gram56_run0 0 0 0 8 (86258221387915) true = box27704_12_gram56_right := by decide +kernel

private def box27704_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram56_left.bind (run row27704Orientation.signs 16 0x52a8a297a2878541542187908490974092839083709242814081849082308130))).map Grid.toRows)
private def box27704_12_gram57_run0 : Option (Grid 12) := box27704_12_gram57_run0Rows.map Grid.ofRows
private theorem box27704_12_gram57_run0_eq : (box27704_12_gram56_left.bind (run row27704Orientation.signs 16 0x52a8a297a2878541542187908490974092839083709242814081849082308130)) = box27704_12_gram57_run0 := by decide +kernel

private theorem box27704_12_gram57_run : box27704_12_gram56_left.bind (run row27704Orientation.signs 16 0x52a8a297a2878541542187908490974092839083709242814081849082308130) = box27704_12_gram57_run0 :=
  box27704_12_gram57_run0_eq

def box27704_12_gram57 : Tree 12 := .close 16 0x52a8a297a2878541542187908490974092839083709242814081849082308130
private theorem box27704_12_gram57_checked : box27704_12_gram57.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram57_run (by decide +kernel)

private def box27704_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram56_right.bind (run row27704Orientation.signs 21 0xa732a251a190a3809180a2707320521070a950a9a097a193a08390837092a08295419521918082308130))).map Grid.toRows)
private def box27704_12_gram58_run0 : Option (Grid 12) := box27704_12_gram58_run0Rows.map Grid.ofRows
private theorem box27704_12_gram58_run0_eq : (box27704_12_gram56_right.bind (run row27704Orientation.signs 21 0xa732a251a190a3809180a2707320521070a950a9a097a193a08390837092a08295419521918082308130)) = box27704_12_gram58_run0 := by decide +kernel

private theorem box27704_12_gram58_run : box27704_12_gram56_right.bind (run row27704Orientation.signs 21 0xa732a251a190a3809180a2707320521070a950a9a097a193a08390837092a08295419521918082308130) = box27704_12_gram58_run0 :=
  box27704_12_gram58_run0_eq

def box27704_12_gram58 : Tree 12 := .close 21 0xa732a251a190a3809180a2707320521070a950a9a097a193a08390837092a08295419521918082308130
private theorem box27704_12_gram58_checked : box27704_12_gram58.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram58_run (by decide +kernel)

def box27704_12_gram56 : Tree 12 := .split 28 0x9740408154217092849097407092408152618490974070926132619492839083708297426481428140818741923186218490918082308130 0 8 (86258221387915) box27704_12_gram57 box27704_12_gram58
private theorem box27704_12_gram56_checked : box27704_12_gram56.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram56_run box27704_12_gram56_left_eq box27704_12_gram56_right_eq box27704_12_gram57_checked box27704_12_gram58_checked

private def box27704_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram55_right.bind (run row27704Orientation.signs 32 0xa074a0837092a37297a0a490a290a9709720732070a9a098a97097407092a082a290974070929740a08270829742874184909283a0839083718242814081874182308130))).map Grid.toRows)
private def box27704_12_gram59_run0 : Option (Grid 12) := box27704_12_gram59_run0Rows.map Grid.ofRows
private theorem box27704_12_gram59_run0_eq : (box27704_12_gram55_right.bind (run row27704Orientation.signs 32 0xa074a0837092a37297a0a490a290a9709720732070a9a098a97097407092a082a290974070929740a08270829742874184909283a0839083718242814081874182308130)) = box27704_12_gram59_run0 := by decide +kernel

private def box27704_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram59_run0.bind (run row27704Orientation.signs 2 0xa074a083))).map Grid.toRows)
private def box27704_12_gram59_run32 : Option (Grid 12) := box27704_12_gram59_run32Rows.map Grid.ofRows
private theorem box27704_12_gram59_run32_eq : (box27704_12_gram59_run0.bind (run row27704Orientation.signs 2 0xa074a083)) = box27704_12_gram59_run32 := by decide +kernel

private theorem box27704_12_gram59_run : box27704_12_gram55_right.bind (run row27704Orientation.signs 34 0xa074a0837092a37297a0a490a290a9709720732070a9a098a97097407092a082a290974070929740a08270829742874184909283a0839083718242814081874182308130) = box27704_12_gram59_run32 :=
  run_from_eq row27704Orientation.signs 32 2 0xa074a0837092a37297a0a490a290a9709720732070a9a098a97097407092a082a290974070929740a08270829742874184909283a0839083718242814081874182308130 box27704_12_gram59_run0_eq (box27704_12_gram59_run32_eq)

def box27704_12_gram59 : Tree 12 := .close 34 0xa074a0837092a37297a0a490a290a9709720732070a9a098a97097407092a082a290974070929740a08270829742874184909283a0839083718242814081874182308130
private theorem box27704_12_gram59_checked : box27704_12_gram59.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram59_run (by decide +kernel)

def box27704_12_gram55 : Tree 12 := .split 9 0x65b361b3b132652152b39083b263b2818230 0 8 (97379342164345) box27704_12_gram56 box27704_12_gram59
private theorem box27704_12_gram55_checked : box27704_12_gram55.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram55_run box27704_12_gram55_left_eq box27704_12_gram55_right_eq box27704_12_gram56_checked box27704_12_gram59_checked

def box27704_12_gram45 : Tree 12 := .split 12 0x523132106132213032102130321021303210213032102130 0 8 (75137100611486) box27704_12_gram46 box27704_12_gram55
theorem box27704_12_gram45_checked : box27704_12_gram45.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram45_run box27704_12_gram45_left_eq box27704_12_gram45_right_eq box27704_12_gram46_checked box27704_12_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

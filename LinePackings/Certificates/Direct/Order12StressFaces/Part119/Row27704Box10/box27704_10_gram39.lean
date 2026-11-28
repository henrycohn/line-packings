module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box10.Bounds

/-! # Gram checks for row 27704 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram1_right.bind (run row27704Orientation.signs 15 0x3210523121303210b0212130321061322130321021303210213032102130))).map Grid.toRows)
private def box27704_10_gram39_run0 : Option (Grid 12) := box27704_10_gram39_run0Rows.map Grid.ofRows
private theorem box27704_10_gram39_run0_eq : (box27704_10_gram1_right.bind (run row27704Orientation.signs 15 0x3210523121303210b0212130321061322130321021303210213032102130)) = box27704_10_gram39_run0 := by decide +kernel

private theorem box27704_10_gram39_run : box27704_10_gram1_right.bind (run row27704Orientation.signs 15 0x3210523121303210b0212130321061322130321021303210213032102130) = box27704_10_gram39_run0 :=
  box27704_10_gram39_run0_eq

private def box27704_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram39_run0 0 0 0 8 (73411554828950) false).map Grid.toRows)
private def box27704_10_gram39_left : Option (Grid 12) := box27704_10_gram39_leftRows.map Grid.ofRows
private theorem box27704_10_gram39_left_eq : splitChild? row27704Orientation.signs box27704_10_gram39_run0 0 0 0 8 (73411554828950) false = box27704_10_gram39_left := by decide +kernel

private def box27704_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram39_run0 0 0 0 8 (73411554828950) true).map Grid.toRows)
private def box27704_10_gram39_right : Option (Grid 12) := box27704_10_gram39_rightRows.map Grid.ofRows
private theorem box27704_10_gram39_right_eq : splitChild? row27704Orientation.signs box27704_10_gram39_run0 0 0 0 8 (73411554828950) true = box27704_10_gram39_right := by decide +kernel

private theorem box27704_10_gram40_run : box27704_10_gram39_left.bind (run row27704Orientation.signs 0 0x0) = box27704_10_gram39_left :=
  run_from_zero row27704Orientation.signs 0 box27704_10_gram39_left

private def box27704_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram39_left 0 0 0 8 (51004867614646) false).map Grid.toRows)
private def box27704_10_gram40_left : Option (Grid 12) := box27704_10_gram40_leftRows.map Grid.ofRows
private theorem box27704_10_gram40_left_eq : splitChild? row27704Orientation.signs box27704_10_gram39_left 0 0 0 8 (51004867614646) false = box27704_10_gram40_left := by decide +kernel

private def box27704_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram39_left 0 0 0 8 (51004867614646) true).map Grid.toRows)
private def box27704_10_gram40_right : Option (Grid 12) := box27704_10_gram40_rightRows.map Grid.ofRows
private theorem box27704_10_gram40_right_eq : splitChild? row27704Orientation.signs box27704_10_gram39_left 0 0 0 8 (51004867614646) true = box27704_10_gram40_right := by decide +kernel

private def box27704_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram40_left.bind (run row27704Orientation.signs 6 0x40818490a287908340818230))).map Grid.toRows)
private def box27704_10_gram41_run0 : Option (Grid 12) := box27704_10_gram41_run0Rows.map Grid.ofRows
private theorem box27704_10_gram41_run0_eq : (box27704_10_gram40_left.bind (run row27704Orientation.signs 6 0x40818490a287908340818230)) = box27704_10_gram41_run0 := by decide +kernel

private theorem box27704_10_gram41_run : box27704_10_gram40_left.bind (run row27704Orientation.signs 6 0x40818490a287908340818230) = box27704_10_gram41_run0 :=
  box27704_10_gram41_run0_eq

private def box27704_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram41_run0 0 0 0 8 (39801524007494) false).map Grid.toRows)
private def box27704_10_gram41_left : Option (Grid 12) := box27704_10_gram41_leftRows.map Grid.ofRows
private theorem box27704_10_gram41_left_eq : splitChild? row27704Orientation.signs box27704_10_gram41_run0 0 0 0 8 (39801524007494) false = box27704_10_gram41_left := by decide +kernel

private def box27704_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram41_run0 0 0 0 8 (39801524007494) true).map Grid.toRows)
private def box27704_10_gram41_right : Option (Grid 12) := box27704_10_gram41_rightRows.map Grid.ofRows
private theorem box27704_10_gram41_right_eq : splitChild? row27704Orientation.signs box27704_10_gram41_run0 0 0 0 8 (39801524007494) true = box27704_10_gram41_right := by decide +kernel

private def box27704_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram41_left.bind (run row27704Orientation.signs 32 0x842042a7a480a2b8a0b5b084b482a082b481b451ba2150215480a1b5a27452635043b182ba2185215021a4804380a27452b3b263a182a0824281a08154318490a4804380a287b296b19391839083a182a0824381a081408184909280918082308130))).map Grid.toRows)
private def box27704_10_gram42_run0 : Option (Grid 12) := box27704_10_gram42_run0Rows.map Grid.ofRows
private theorem box27704_10_gram42_run0_eq : (box27704_10_gram41_left.bind (run row27704Orientation.signs 32 0x842042a7a480a2b8a0b5b084b482a082b481b451ba2150215480a1b5a27452635043b182ba2185215021a4804380a27452b3b263a182a0824281a08154318490a4804380a287b296b19391839083a182a0824381a081408184909280918082308130)) = box27704_10_gram42_run0 := by decide +kernel

private def box27704_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram42_run0.bind (run row27704Orientation.signs 17 0x842042a7a480a2b8a0b5b084b482a082b481b451ba2150215480a1b5a27452635043))).map Grid.toRows)
private def box27704_10_gram42_run32 : Option (Grid 12) := box27704_10_gram42_run32Rows.map Grid.ofRows
private theorem box27704_10_gram42_run32_eq : (box27704_10_gram42_run0.bind (run row27704Orientation.signs 17 0x842042a7a480a2b8a0b5b084b482a082b481b451ba2150215480a1b5a27452635043)) = box27704_10_gram42_run32 := by decide +kernel

private theorem box27704_10_gram42_run : box27704_10_gram41_left.bind (run row27704Orientation.signs 49 0x842042a7a480a2b8a0b5b084b482a082b481b451ba2150215480a1b5a27452635043b182ba2185215021a4804380a27452b3b263a182a0824281a08154318490a4804380a287b296b19391839083a182a0824381a081408184909280918082308130) = box27704_10_gram42_run32 :=
  run_from_eq row27704Orientation.signs 32 17 0x842042a7a480a2b8a0b5b084b482a082b481b451ba2150215480a1b5a27452635043b182ba2185215021a4804380a27452b3b263a182a0824281a08154318490a4804380a287b296b19391839083a182a0824381a081408184909280918082308130 box27704_10_gram42_run0_eq (box27704_10_gram42_run32_eq)

def box27704_10_gram42 : Tree 12 := .close 49 0x842042a7a480a2b8a0b5b084b482a082b481b451ba2150215480a1b5a27452635043b182ba2185215021a4804380a27452b3b263a182a0824281a08154318490a4804380a287b296b19391839083a182a0824381a081408184909280918082308130
private theorem box27704_10_gram42_checked : box27704_10_gram42.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram42_run (by decide +kernel)

private def box27704_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram41_right.bind (run row27704Orientation.signs 32 0xa472a251a48052a8a0b5b084a2745263b482a182a082ba32b4518541b4215421532150218490a480428052a8a2745263a382b182b13242814081854154218490a48052b38193b263a082408184909180a287b296928390838742428182308130))).map Grid.toRows)
private def box27704_10_gram43_run0 : Option (Grid 12) := box27704_10_gram43_run0Rows.map Grid.ofRows
private theorem box27704_10_gram43_run0_eq : (box27704_10_gram41_right.bind (run row27704Orientation.signs 32 0xa472a251a48052a8a0b5b084a2745263b482a182a082ba32b4518541b4215421532150218490a480428052a8a2745263a382b182b13242814081854154218490a48052b38193b263a082408184909180a287b296928390838742428182308130)) = box27704_10_gram43_run0 := by decide +kernel

private def box27704_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram43_run0.bind (run row27704Orientation.signs 16 0xa472a251a48052a8a0b5b084a2745263b482a182a082ba32b4518541b4215421))).map Grid.toRows)
private def box27704_10_gram43_run32 : Option (Grid 12) := box27704_10_gram43_run32Rows.map Grid.ofRows
private theorem box27704_10_gram43_run32_eq : (box27704_10_gram43_run0.bind (run row27704Orientation.signs 16 0xa472a251a48052a8a0b5b084a2745263b482a182a082ba32b4518541b4215421)) = box27704_10_gram43_run32 := by decide +kernel

private theorem box27704_10_gram43_run : box27704_10_gram41_right.bind (run row27704Orientation.signs 48 0xa472a251a48052a8a0b5b084a2745263b482a182a082ba32b4518541b4215421532150218490a480428052a8a2745263a382b182b13242814081854154218490a48052b38193b263a082408184909180a287b296928390838742428182308130) = box27704_10_gram43_run32 :=
  run_from_eq row27704Orientation.signs 32 16 0xa472a251a48052a8a0b5b084a2745263b482a182a082ba32b4518541b4215421532150218490a480428052a8a2745263a382b182b13242814081854154218490a48052b38193b263a082408184909180a287b296928390838742428182308130 box27704_10_gram43_run0_eq (box27704_10_gram43_run32_eq)

def box27704_10_gram43 : Tree 12 := .close 48 0xa472a251a48052a8a0b5b084a2745263b482a182a082ba32b4518541b4215421532150218490a480428052a8a2745263a382b182b13242814081854154218490a48052b38193b263a082408184909180a287b296928390838742428182308130
private theorem box27704_10_gram43_checked : box27704_10_gram43.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram43_run (by decide +kernel)

def box27704_10_gram41 : Tree 12 := .split 6 0x40818490a287908340818230 0 8 (39801524007494) box27704_10_gram42 box27704_10_gram43
private theorem box27704_10_gram41_checked : box27704_10_gram41.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram41_run box27704_10_gram41_left_eq box27704_10_gram41_right_eq box27704_10_gram42_checked box27704_10_gram43_checked

private def box27704_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram40_right.bind (run row27704Orientation.signs 20 0xa2745263649242814081a490849052b3b26340818490b2969283a0839083a0814081849082308130))).map Grid.toRows)
private def box27704_10_gram44_run0 : Option (Grid 12) := box27704_10_gram44_run0Rows.map Grid.ofRows
private theorem box27704_10_gram44_run0_eq : (box27704_10_gram40_right.bind (run row27704Orientation.signs 20 0xa2745263649242814081a490849052b3b26340818490b2969283a0839083a0814081849082308130)) = box27704_10_gram44_run0 := by decide +kernel

private theorem box27704_10_gram44_run : box27704_10_gram40_right.bind (run row27704Orientation.signs 20 0xa2745263649242814081a490849052b3b26340818490b2969283a0839083a0814081849082308130) = box27704_10_gram44_run0 :=
  box27704_10_gram44_run0_eq

private def box27704_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram44_run0 0 0 0 8 (62208211221798) false).map Grid.toRows)
private def box27704_10_gram44_left : Option (Grid 12) := box27704_10_gram44_leftRows.map Grid.ofRows
private theorem box27704_10_gram44_left_eq : splitChild? row27704Orientation.signs box27704_10_gram44_run0 0 0 0 8 (62208211221798) false = box27704_10_gram44_left := by decide +kernel

private def box27704_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram44_run0 0 0 0 8 (62208211221798) true).map Grid.toRows)
private def box27704_10_gram44_right : Option (Grid 12) := box27704_10_gram44_rightRows.map Grid.ofRows
private theorem box27704_10_gram44_right_eq : splitChild? row27704Orientation.signs box27704_10_gram44_run0 0 0 0 8 (62208211221798) true = box27704_10_gram44_right := by decide +kernel

private def box27704_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram44_left.bind (run row27704Orientation.signs 32 0x52a8a297a28787a592835263759287429541854195215421532184904280974075a852a8a287709297428742704242814081874185419231542184904280918082308130))).map Grid.toRows)
private def box27704_10_gram45_run0 : Option (Grid 12) := box27704_10_gram45_run0Rows.map Grid.ofRows
private theorem box27704_10_gram45_run0_eq : (box27704_10_gram44_left.bind (run row27704Orientation.signs 32 0x52a8a297a28787a592835263759287429541854195215421532184904280974075a852a8a287709297428742704242814081874185419231542184904280918082308130)) = box27704_10_gram45_run0 := by decide +kernel

private def box27704_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram45_run0.bind (run row27704Orientation.signs 2 0x52a8a297))).map Grid.toRows)
private def box27704_10_gram45_run32 : Option (Grid 12) := box27704_10_gram45_run32Rows.map Grid.ofRows
private theorem box27704_10_gram45_run32_eq : (box27704_10_gram45_run0.bind (run row27704Orientation.signs 2 0x52a8a297)) = box27704_10_gram45_run32 := by decide +kernel

private theorem box27704_10_gram45_run : box27704_10_gram44_left.bind (run row27704Orientation.signs 34 0x52a8a297a28787a592835263759287429541854195215421532184904280974075a852a8a287709297428742704242814081874185419231542184904280918082308130) = box27704_10_gram45_run32 :=
  run_from_eq row27704Orientation.signs 32 2 0x52a8a297a28787a592835263759287429541854195215421532184904280974075a852a8a287709297428742704242814081874185419231542184904280918082308130 box27704_10_gram45_run0_eq (box27704_10_gram45_run32_eq)

def box27704_10_gram45 : Tree 12 := .close 34 0x52a8a297a28787a592835263759287429541854195215421532184904280974075a852a8a287709297428742704242814081874185419231542184904280918082308130
private theorem box27704_10_gram45_checked : box27704_10_gram45.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram45_run (by decide +kernel)

private def box27704_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram44_right.bind (run row27704Orientation.signs 22 0x652152a8a297a27497426132428185415421a4908490a48061949283a0839083a08240818490918082308130))).map Grid.toRows)
private def box27704_10_gram46_run0 : Option (Grid 12) := box27704_10_gram46_run0Rows.map Grid.ofRows
private theorem box27704_10_gram46_run0_eq : (box27704_10_gram44_right.bind (run row27704Orientation.signs 22 0x652152a8a297a27497426132428185415421a4908490a48061949283a0839083a08240818490918082308130)) = box27704_10_gram46_run0 := by decide +kernel

private theorem box27704_10_gram46_run : box27704_10_gram44_right.bind (run row27704Orientation.signs 22 0x652152a8a297a27497426132428185415421a4908490a48061949283a0839083a08240818490918082308130) = box27704_10_gram46_run0 :=
  box27704_10_gram46_run0_eq

def box27704_10_gram46 : Tree 12 := .close 22 0x652152a8a297a27497426132428185415421a4908490a48061949283a0839083a08240818490918082308130
private theorem box27704_10_gram46_checked : box27704_10_gram46.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram46_run (by decide +kernel)

def box27704_10_gram44 : Tree 12 := .split 20 0xa2745263649242814081a490849052b3b26340818490b2969283a0839083a0814081849082308130 0 8 (62208211221798) box27704_10_gram45 box27704_10_gram46
private theorem box27704_10_gram44_checked : box27704_10_gram44.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram44_run box27704_10_gram44_left_eq box27704_10_gram44_right_eq box27704_10_gram45_checked box27704_10_gram46_checked

def box27704_10_gram40 : Tree 12 := .split 0 0x0 0 8 (51004867614646) box27704_10_gram41 box27704_10_gram44
private theorem box27704_10_gram40_checked : box27704_10_gram40.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box27704_10_gram40_run box27704_10_gram40_left_eq box27704_10_gram40_right_eq box27704_10_gram41_checked box27704_10_gram44_checked

private def box27704_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram39_right.bind (run row27704Orientation.signs 7 0x61b29283a0839083b263b2818230))).map Grid.toRows)
private def box27704_10_gram47_run0 : Option (Grid 12) := box27704_10_gram47_run0Rows.map Grid.ofRows
private theorem box27704_10_gram47_run0_eq : (box27704_10_gram39_right.bind (run row27704Orientation.signs 7 0x61b29283a0839083b263b2818230)) = box27704_10_gram47_run0 := by decide +kernel

private theorem box27704_10_gram47_run : box27704_10_gram39_right.bind (run row27704Orientation.signs 7 0x61b29283a0839083b263b2818230) = box27704_10_gram47_run0 :=
  box27704_10_gram47_run0_eq

private def box27704_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram47_run0 0 0 0 8 (95818242043254) false).map Grid.toRows)
private def box27704_10_gram47_left : Option (Grid 12) := box27704_10_gram47_leftRows.map Grid.ofRows
private theorem box27704_10_gram47_left_eq : splitChild? row27704Orientation.signs box27704_10_gram47_run0 0 0 0 8 (95818242043254) false = box27704_10_gram47_left := by decide +kernel

private def box27704_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_10_gram47_run0 0 0 0 8 (95818242043254) true).map Grid.toRows)
private def box27704_10_gram47_right : Option (Grid 12) := box27704_10_gram47_rightRows.map Grid.ofRows
private theorem box27704_10_gram47_right_eq : splitChild? row27704Orientation.signs box27704_10_gram47_run0 0 0 0 8 (95818242043254) true = box27704_10_gram47_right := by decide +kernel

private def box27704_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram47_left.bind (run row27704Orientation.signs 32 0xa950952050a952a8a297a097a274a082a4909740a274a08295418541952154215021a490a2747092a082428140815261a49084909740a2747092613242814081a490849097406194928390837092a082708297426481428140818741923186218490918082308130))).map Grid.toRows)
private def box27704_10_gram48_run0 : Option (Grid 12) := box27704_10_gram48_run0Rows.map Grid.ofRows
private theorem box27704_10_gram48_run0_eq : (box27704_10_gram47_left.bind (run row27704Orientation.signs 32 0xa950952050a952a8a297a097a274a082a4909740a274a08295418541952154215021a490a2747092a082428140815261a49084909740a2747092613242814081a490849097406194928390837092a082708297426481428140818741923186218490918082308130)) = box27704_10_gram48_run0 := by decide +kernel

private def box27704_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram48_run0.bind (run row27704Orientation.signs 20 0xa950952050a952a8a297a097a274a082a4909740a274a08295418541952154215021a490a2747092))).map Grid.toRows)
private def box27704_10_gram48_run32 : Option (Grid 12) := box27704_10_gram48_run32Rows.map Grid.ofRows
private theorem box27704_10_gram48_run32_eq : (box27704_10_gram48_run0.bind (run row27704Orientation.signs 20 0xa950952050a952a8a297a097a274a082a4909740a274a08295418541952154215021a490a2747092)) = box27704_10_gram48_run32 := by decide +kernel

private theorem box27704_10_gram48_run : box27704_10_gram47_left.bind (run row27704Orientation.signs 52 0xa950952050a952a8a297a097a274a082a4909740a274a08295418541952154215021a490a2747092a082428140815261a49084909740a2747092613242814081a490849097406194928390837092a082708297426481428140818741923186218490918082308130) = box27704_10_gram48_run32 :=
  run_from_eq row27704Orientation.signs 32 20 0xa950952050a952a8a297a097a274a082a4909740a274a08295418541952154215021a490a2747092a082428140815261a49084909740a2747092613242814081a490849097406194928390837092a082708297426481428140818741923186218490918082308130 box27704_10_gram48_run0_eq (box27704_10_gram48_run32_eq)

def box27704_10_gram48 : Tree 12 := .close 52 0xa950952050a952a8a297a097a274a082a4909740a274a08295418541952154215021a490a2747092a082428140815261a49084909740a2747092613242814081a490849097406194928390837092a082708297426481428140818741923186218490918082308130
private theorem box27704_10_gram48_checked : box27704_10_gram48.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box27704_10_gram48_run (by decide +kernel)

private def box27704_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_10_gram47_right.bind (run row27704Orientation.signs 25 0xa970972070a9a0987092a97097407092a082a2909740a0827082974242814081874184909283a08390837182874182308130))).map Grid.toRows)
private def box27704_10_gram49_run0 : Option (Grid 12) := box27704_10_gram49_run0Rows.map Grid.ofRows
private theorem box27704_10_gram49_run0_eq : (box27704_10_gram47_right.bind (run row27704Orientation.signs 25 0xa970972070a9a0987092a97097407092a082a2909740a0827082974242814081874184909283a08390837182874182308130)) = box27704_10_gram49_run0 := by decide +kernel

private theorem box27704_10_gram49_run : box27704_10_gram47_right.bind (run row27704Orientation.signs 25 0xa970972070a9a0987092a97097407092a082a2909740a0827082974242814081874184909283a08390837182874182308130) = box27704_10_gram49_run0 :=
  box27704_10_gram49_run0_eq

def box27704_10_gram49 : Tree 12 := .close 25 0xa970972070a9a0987092a97097407092a082a2909740a0827082974242814081874184909283a08390837182874182308130
private theorem box27704_10_gram49_checked : box27704_10_gram49.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box27704_10_gram49_run (by decide +kernel)

def box27704_10_gram47 : Tree 12 := .split 7 0x61b29283a0839083b263b2818230 0 8 (95818242043254) box27704_10_gram48 box27704_10_gram49
private theorem box27704_10_gram47_checked : box27704_10_gram47.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram47_run box27704_10_gram47_left_eq box27704_10_gram47_right_eq box27704_10_gram48_checked box27704_10_gram49_checked

def box27704_10_gram39 : Tree 12 := .split 15 0x3210523121303210b0212130321061322130321021303210213032102130 0 8 (73411554828950) box27704_10_gram40 box27704_10_gram47
theorem box27704_10_gram39_checked : box27704_10_gram39.checkToFrom row27704Orientation.signs (fun _ => false) box27704_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_10_gram39_run box27704_10_gram39_left_eq box27704_10_gram39_right_eq box27704_10_gram40_checked box27704_10_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

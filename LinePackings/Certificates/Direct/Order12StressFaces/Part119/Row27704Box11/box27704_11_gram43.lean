module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box11.Bounds

/-! # Gram checks for row 27704 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram1_right.bind (run row27704Orientation.signs 13 0x5231b02132106132213032102130321021303210213032102130))).map Grid.toRows)
private def box27704_11_gram43_run0 : Option (Grid 12) := box27704_11_gram43_run0Rows.map Grid.ofRows
private theorem box27704_11_gram43_run0_eq : (box27704_11_gram1_right.bind (run row27704Orientation.signs 13 0x5231b02132106132213032102130321021303210213032102130)) = box27704_11_gram43_run0 := by decide +kernel

private theorem box27704_11_gram43_run : box27704_11_gram1_right.bind (run row27704Orientation.signs 13 0x5231b02132106132213032102130321021303210213032102130) = box27704_11_gram43_run0 :=
  box27704_11_gram43_run0_eq

private def box27704_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram43_run0 0 0 0 8 (74273345197498) false).map Grid.toRows)
private def box27704_11_gram43_left : Option (Grid 12) := box27704_11_gram43_leftRows.map Grid.ofRows
private theorem box27704_11_gram43_left_eq : splitChild? row27704Orientation.signs box27704_11_gram43_run0 0 0 0 8 (74273345197498) false = box27704_11_gram43_left := by decide +kernel

private def box27704_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram43_run0 0 0 0 8 (74273345197498) true).map Grid.toRows)
private def box27704_11_gram43_right : Option (Grid 12) := box27704_11_gram43_rightRows.map Grid.ofRows
private theorem box27704_11_gram43_right_eq : splitChild? row27704Orientation.signs box27704_11_gram43_run0 0 0 0 8 (74273345197498) true = box27704_11_gram43_right := by decide +kernel

private theorem box27704_11_gram44_run : box27704_11_gram43_left.bind (run row27704Orientation.signs 0 0x0) = box27704_11_gram43_left :=
  run_from_zero row27704Orientation.signs 0 box27704_11_gram43_left

private def box27704_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram43_left 0 0 0 8 (51948717060130) false).map Grid.toRows)
private def box27704_11_gram44_left : Option (Grid 12) := box27704_11_gram44_leftRows.map Grid.ofRows
private theorem box27704_11_gram44_left_eq : splitChild? row27704Orientation.signs box27704_11_gram43_left 0 0 0 8 (51948717060130) false = box27704_11_gram44_left := by decide +kernel

private def box27704_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram43_left 0 0 0 8 (51948717060130) true).map Grid.toRows)
private def box27704_11_gram44_right : Option (Grid 12) := box27704_11_gram44_rightRows.map Grid.ofRows
private theorem box27704_11_gram44_right_eq : splitChild? row27704Orientation.signs box27704_11_gram43_left 0 0 0 8 (51948717060130) true = box27704_11_gram44_right := by decide +kernel

private def box27704_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram44_left.bind (run row27704Orientation.signs 7 0x40818490a2879083a18240818230))).map Grid.toRows)
private def box27704_11_gram45_run0 : Option (Grid 12) := box27704_11_gram45_run0Rows.map Grid.ofRows
private theorem box27704_11_gram45_run0_eq : (box27704_11_gram44_left.bind (run row27704Orientation.signs 7 0x40818490a2879083a18240818230)) = box27704_11_gram45_run0 := by decide +kernel

private theorem box27704_11_gram45_run : box27704_11_gram44_left.bind (run row27704Orientation.signs 7 0x40818490a2879083a18240818230) = box27704_11_gram45_run0 :=
  box27704_11_gram45_run0_eq

private def box27704_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram45_run0 0 0 0 8 (40786402991446) false).map Grid.toRows)
private def box27704_11_gram45_left : Option (Grid 12) := box27704_11_gram45_leftRows.map Grid.ofRows
private theorem box27704_11_gram45_left_eq : splitChild? row27704Orientation.signs box27704_11_gram45_run0 0 0 0 8 (40786402991446) false = box27704_11_gram45_left := by decide +kernel

private def box27704_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram45_run0 0 0 0 8 (40786402991446) true).map Grid.toRows)
private def box27704_11_gram45_right : Option (Grid 12) := box27704_11_gram45_rightRows.map Grid.ofRows
private theorem box27704_11_gram45_right_eq : splitChild? row27704Orientation.signs box27704_11_gram45_run0 0 0 0 8 (40786402991446) true = box27704_11_gram45_right := by decide +kernel

private def box27704_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram45_left.bind (run row27704Orientation.signs 32 0x432042a7a261a480a6b8a0b5a165b084a082b451ba21a62186215021a6b8a1b5a27454b35263b482a6726132b481b451ba218621a4805480a1b561b5a27465b3b182a082ba21852165215021a4805210a27452b3b2635043a182a0825431a4804380b296a274a08276424281a08192318490a480a287b19391839083a182a082874243814281a08140818490918082308130))).map Grid.toRows)
private def box27704_11_gram46_run0 : Option (Grid 12) := box27704_11_gram46_run0Rows.map Grid.ofRows
private theorem box27704_11_gram46_run0_eq : (box27704_11_gram45_left.bind (run row27704Orientation.signs 32 0x432042a7a261a480a6b8a0b5a165b084a082b451ba21a62186215021a6b8a1b5a27454b35263b482a6726132b481b451ba218621a4805480a1b561b5a27465b3b182a082ba21852165215021a4805210a27452b3b2635043a182a0825431a4804380b296a274a08276424281a08192318490a480a287b19391839083a182a082874243814281a08140818490918082308130)) = box27704_11_gram46_run0 := by decide +kernel

private def box27704_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram46_run0.bind (run row27704Orientation.signs 32 0x432042a7a261a480a6b8a0b5a165b084a082b451ba21a62186215021a6b8a1b5a27454b35263b482a6726132b481b451ba218621a4805480a1b561b5a27465b3b182a082ba21852165215021a4805210a274))).map Grid.toRows)
private def box27704_11_gram46_run32 : Option (Grid 12) := box27704_11_gram46_run32Rows.map Grid.ofRows
private theorem box27704_11_gram46_run32_eq : (box27704_11_gram46_run0.bind (run row27704Orientation.signs 32 0x432042a7a261a480a6b8a0b5a165b084a082b451ba21a62186215021a6b8a1b5a27454b35263b482a6726132b481b451ba218621a4805480a1b561b5a27465b3b182a082ba21852165215021a4805210a274)) = box27704_11_gram46_run32 := by decide +kernel

private def box27704_11_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram46_run32.bind (run row27704Orientation.signs 9 0x432042a7a261a480a6b8a0b5a165b084a082))).map Grid.toRows)
private def box27704_11_gram46_run64 : Option (Grid 12) := box27704_11_gram46_run64Rows.map Grid.ofRows
private theorem box27704_11_gram46_run64_eq : (box27704_11_gram46_run32.bind (run row27704Orientation.signs 9 0x432042a7a261a480a6b8a0b5a165b084a082)) = box27704_11_gram46_run64 := by decide +kernel

private theorem box27704_11_gram46_run : box27704_11_gram45_left.bind (run row27704Orientation.signs 73 0x432042a7a261a480a6b8a0b5a165b084a082b451ba21a62186215021a6b8a1b5a27454b35263b482a6726132b481b451ba218621a4805480a1b561b5a27465b3b182a082ba21852165215021a4805210a27452b3b2635043a182a0825431a4804380b296a274a08276424281a08192318490a480a287b19391839083a182a082874243814281a08140818490918082308130) = box27704_11_gram46_run64 :=
  run_from_eq row27704Orientation.signs 32 41 0x432042a7a261a480a6b8a0b5a165b084a082b451ba21a62186215021a6b8a1b5a27454b35263b482a6726132b481b451ba218621a4805480a1b561b5a27465b3b182a082ba21852165215021a4805210a27452b3b2635043a182a0825431a4804380b296a274a08276424281a08192318490a480a287b19391839083a182a082874243814281a08140818490918082308130 box27704_11_gram46_run0_eq (run_from_eq row27704Orientation.signs 32 9 0x432042a7a261a480a6b8a0b5a165b084a082b451ba21a62186215021a6b8a1b5a27454b35263b482a6726132b481b451ba218621a4805480a1b561b5a27465b3b182a082ba21852165215021a4805210a274 box27704_11_gram46_run32_eq (box27704_11_gram46_run64_eq))

def box27704_11_gram46 : Tree 12 := .close 73 0x432042a7a261a480a6b8a0b5a165b084a082b451ba21a62186215021a6b8a1b5a27454b35263b482a6726132b481b451ba218621a4805480a1b561b5a27465b3b182a082ba21852165215021a4805210a27452b3b2635043a182a0825431a4804380b296a274a08276424281a08192318490a480a287b19391839083a182a082874243814281a08140818490918082308130
private theorem box27704_11_gram46_checked : box27704_11_gram46.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram46_run (by decide +kernel)

private def box27704_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram45_right.bind (run row27704Orientation.signs 32 0xa09550a4a084a082a4724281a251954195215421502152a8a1b5a27481935263a182ba3285215321a48052a8a27465b3a382b182a082428140818541652154218490a48042809180a28752b38193b263a08287424281408184909180a287b2969283908387424281408182308130))).map Grid.toRows)
private def box27704_11_gram47_run0 : Option (Grid 12) := box27704_11_gram47_run0Rows.map Grid.ofRows
private theorem box27704_11_gram47_run0_eq : (box27704_11_gram45_right.bind (run row27704Orientation.signs 32 0xa09550a4a084a082a4724281a251954195215421502152a8a1b5a27481935263a182ba3285215321a48052a8a27465b3a382b182a082428140818541652154218490a48042809180a28752b38193b263a08287424281408184909180a287b2969283908387424281408182308130)) = box27704_11_gram47_run0 := by decide +kernel

private def box27704_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram47_run0.bind (run row27704Orientation.signs 23 0xa09550a4a084a082a4724281a251954195215421502152a8a1b5a27481935263a182ba3285215321a48052a8a274))).map Grid.toRows)
private def box27704_11_gram47_run32 : Option (Grid 12) := box27704_11_gram47_run32Rows.map Grid.ofRows
private theorem box27704_11_gram47_run32_eq : (box27704_11_gram47_run0.bind (run row27704Orientation.signs 23 0xa09550a4a084a082a4724281a251954195215421502152a8a1b5a27481935263a182ba3285215321a48052a8a274)) = box27704_11_gram47_run32 := by decide +kernel

private theorem box27704_11_gram47_run : box27704_11_gram45_right.bind (run row27704Orientation.signs 55 0xa09550a4a084a082a4724281a251954195215421502152a8a1b5a27481935263a182ba3285215321a48052a8a27465b3a382b182a082428140818541652154218490a48042809180a28752b38193b263a08287424281408184909180a287b2969283908387424281408182308130) = box27704_11_gram47_run32 :=
  run_from_eq row27704Orientation.signs 32 23 0xa09550a4a084a082a4724281a251954195215421502152a8a1b5a27481935263a182ba3285215321a48052a8a27465b3a382b182a082428140818541652154218490a48042809180a28752b38193b263a08287424281408184909180a287b2969283908387424281408182308130 box27704_11_gram47_run0_eq (box27704_11_gram47_run32_eq)

def box27704_11_gram47 : Tree 12 := .close 55 0xa09550a4a084a082a4724281a251954195215421502152a8a1b5a27481935263a182ba3285215321a48052a8a27465b3a382b182a082428140818541652154218490a48042809180a28752b38193b263a08287424281408184909180a287b2969283908387424281408182308130
private theorem box27704_11_gram47_checked : box27704_11_gram47.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram47_run (by decide +kernel)

def box27704_11_gram45 : Tree 12 := .split 7 0x40818490a2879083a18240818230 0 8 (40786402991446) box27704_11_gram46 box27704_11_gram47
private theorem box27704_11_gram45_checked : box27704_11_gram45.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram45_run box27704_11_gram45_left_eq box27704_11_gram45_right_eq box27704_11_gram46_checked box27704_11_gram47_checked

private def box27704_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram44_right.bind (run row27704Orientation.signs 10 0x65b34081652152b3b263b296b982928390838230))).map Grid.toRows)
private def box27704_11_gram48_run0 : Option (Grid 12) := box27704_11_gram48_run0Rows.map Grid.ofRows
private theorem box27704_11_gram48_run0_eq : (box27704_11_gram44_right.bind (run row27704Orientation.signs 10 0x65b34081652152b3b263b296b982928390838230)) = box27704_11_gram48_run0 := by decide +kernel

private theorem box27704_11_gram48_run : box27704_11_gram44_right.bind (run row27704Orientation.signs 10 0x65b34081652152b3b263b296b982928390838230) = box27704_11_gram48_run0 :=
  box27704_11_gram48_run0_eq

private def box27704_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram48_run0 0 0 0 8 (63111031128814) false).map Grid.toRows)
private def box27704_11_gram48_left : Option (Grid 12) := box27704_11_gram48_leftRows.map Grid.ofRows
private theorem box27704_11_gram48_left_eq : splitChild? row27704Orientation.signs box27704_11_gram48_run0 0 0 0 8 (63111031128814) false = box27704_11_gram48_left := by decide +kernel

private def box27704_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram48_run0 0 0 0 8 (63111031128814) true).map Grid.toRows)
private def box27704_11_gram48_right : Option (Grid 12) := box27704_11_gram48_rightRows.map Grid.ofRows
private theorem box27704_11_gram48_right_eq : splitChild? row27704Orientation.signs box27704_11_gram48_run0 0 0 0 8 (63111031128814) true = box27704_11_gram48_right := by decide +kernel

private def box27704_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram48_left.bind (run row27704Orientation.signs 32 0x52a8a297a274526185415421a4908490428021809740823052637092a0826132408184903210a2876194928390836492974287424281702184909180218082308130))).map Grid.toRows)
private def box27704_11_gram49_run0 : Option (Grid 12) := box27704_11_gram49_run0Rows.map Grid.ofRows
private theorem box27704_11_gram49_run0_eq : (box27704_11_gram48_left.bind (run row27704Orientation.signs 32 0x52a8a297a274526185415421a4908490428021809740823052637092a0826132408184903210a2876194928390836492974287424281702184909180218082308130)) = box27704_11_gram49_run0 := by decide +kernel

private def box27704_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram49_run0.bind (run row27704Orientation.signs 1 0x52a8))).map Grid.toRows)
private def box27704_11_gram49_run32 : Option (Grid 12) := box27704_11_gram49_run32Rows.map Grid.ofRows
private theorem box27704_11_gram49_run32_eq : (box27704_11_gram49_run0.bind (run row27704Orientation.signs 1 0x52a8)) = box27704_11_gram49_run32 := by decide +kernel

private theorem box27704_11_gram49_run : box27704_11_gram48_left.bind (run row27704Orientation.signs 33 0x52a8a297a274526185415421a4908490428021809740823052637092a0826132408184903210a2876194928390836492974287424281702184909180218082308130) = box27704_11_gram49_run32 :=
  run_from_eq row27704Orientation.signs 32 1 0x52a8a297a274526185415421a4908490428021809740823052637092a0826132408184903210a2876194928390836492974287424281702184909180218082308130 box27704_11_gram49_run0_eq (box27704_11_gram49_run32_eq)

def box27704_11_gram49 : Tree 12 := .close 33 0x52a8a297a274526185415421a4908490428021809740823052637092a0826132408184903210a2876194928390836492974287424281702184909180218082308130
private theorem box27704_11_gram49_checked : box27704_11_gram49.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram49_run (by decide +kernel)

private def box27704_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram48_right.bind (run row27704Orientation.signs 22 0x52a8a2978541542142809740a274709297424081a49084909283a083908370824281a0814081849082308130))).map Grid.toRows)
private def box27704_11_gram50_run0 : Option (Grid 12) := box27704_11_gram50_run0Rows.map Grid.ofRows
private theorem box27704_11_gram50_run0_eq : (box27704_11_gram48_right.bind (run row27704Orientation.signs 22 0x52a8a2978541542142809740a274709297424081a49084909283a083908370824281a0814081849082308130)) = box27704_11_gram50_run0 := by decide +kernel

private theorem box27704_11_gram50_run : box27704_11_gram48_right.bind (run row27704Orientation.signs 22 0x52a8a2978541542142809740a274709297424081a49084909283a083908370824281a0814081849082308130) = box27704_11_gram50_run0 :=
  box27704_11_gram50_run0_eq

def box27704_11_gram50 : Tree 12 := .close 22 0x52a8a2978541542142809740a274709297424081a49084909283a083908370824281a0814081849082308130
private theorem box27704_11_gram50_checked : box27704_11_gram50.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram50_run (by decide +kernel)

def box27704_11_gram48 : Tree 12 := .split 10 0x65b34081652152b3b263b296b982928390838230 0 8 (63111031128814) box27704_11_gram49 box27704_11_gram50
private theorem box27704_11_gram48_checked : box27704_11_gram48.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram48_run box27704_11_gram48_left_eq box27704_11_gram48_right_eq box27704_11_gram49_checked box27704_11_gram50_checked

def box27704_11_gram44 : Tree 12 := .split 0 0x0 0 8 (51948717060130) box27704_11_gram45 box27704_11_gram48
private theorem box27704_11_gram44_checked : box27704_11_gram44.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram44_run box27704_11_gram44_left_eq box27704_11_gram44_right_eq box27704_11_gram45_checked box27704_11_gram48_checked

private def box27704_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram43_right.bind (run row27704Orientation.signs 8 0x65b361b2652152b39083b263b2818230))).map Grid.toRows)
private def box27704_11_gram51_run0 : Option (Grid 12) := box27704_11_gram51_run0Rows.map Grid.ofRows
private theorem box27704_11_gram51_run0_eq : (box27704_11_gram43_right.bind (run row27704Orientation.signs 8 0x65b361b2652152b39083b263b2818230)) = box27704_11_gram51_run0 := by decide +kernel

private theorem box27704_11_gram51_run : box27704_11_gram43_right.bind (run row27704Orientation.signs 8 0x65b361b2652152b39083b263b2818230) = box27704_11_gram51_run0 :=
  box27704_11_gram51_run0_eq

private def box27704_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram51_run0 0 0 0 8 (96597973334866) false).map Grid.toRows)
private def box27704_11_gram51_left : Option (Grid 12) := box27704_11_gram51_leftRows.map Grid.ofRows
private theorem box27704_11_gram51_left_eq : splitChild? row27704Orientation.signs box27704_11_gram51_run0 0 0 0 8 (96597973334866) false = box27704_11_gram51_left := by decide +kernel

private def box27704_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram51_run0 0 0 0 8 (96597973334866) true).map Grid.toRows)
private def box27704_11_gram51_right : Option (Grid 12) := box27704_11_gram51_rightRows.map Grid.ofRows
private theorem box27704_11_gram51_right_eq : splitChild? row27704Orientation.signs box27704_11_gram51_run0 0 0 0 8 (96597973334866) true = box27704_11_gram51_right := by decide +kernel

private def box27704_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram51_left.bind (run row27704Orientation.signs 31 0x9740719270924081542150218490974070925261974070926132408184909180619492839083708297426481428140818741923186218490918082308130))).map Grid.toRows)
private def box27704_11_gram52_run0 : Option (Grid 12) := box27704_11_gram52_run0Rows.map Grid.ofRows
private theorem box27704_11_gram52_run0_eq : (box27704_11_gram51_left.bind (run row27704Orientation.signs 31 0x9740719270924081542150218490974070925261974070926132408184909180619492839083708297426481428140818741923186218490918082308130)) = box27704_11_gram52_run0 := by decide +kernel

private theorem box27704_11_gram52_run : box27704_11_gram51_left.bind (run row27704Orientation.signs 31 0x9740719270924081542150218490974070925261974070926132408184909180619492839083708297426481428140818741923186218490918082308130) = box27704_11_gram52_run0 :=
  box27704_11_gram52_run0_eq

private def box27704_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram52_run0 0 0 0 8 (85435659266182) false).map Grid.toRows)
private def box27704_11_gram52_left : Option (Grid 12) := box27704_11_gram52_leftRows.map Grid.ofRows
private theorem box27704_11_gram52_left_eq : splitChild? row27704Orientation.signs box27704_11_gram52_run0 0 0 0 8 (85435659266182) false = box27704_11_gram52_left := by decide +kernel

private def box27704_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram52_run0 0 0 0 8 (85435659266182) true).map Grid.toRows)
private def box27704_11_gram52_right : Option (Grid 12) := box27704_11_gram52_rightRows.map Grid.ofRows
private theorem box27704_11_gram52_right_eq : splitChild? row27704Orientation.signs box27704_11_gram52_run0 0 0 0 8 (85435659266182) true = box27704_11_gram52_right := by decide +kernel

private def box27704_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram52_left.bind (run row27704Orientation.signs 12 0x52a8a297a287928387418541542187908490428082308130))).map Grid.toRows)
private def box27704_11_gram53_run0 : Option (Grid 12) := box27704_11_gram53_run0Rows.map Grid.ofRows
private theorem box27704_11_gram53_run0_eq : (box27704_11_gram52_left.bind (run row27704Orientation.signs 12 0x52a8a297a287928387418541542187908490428082308130)) = box27704_11_gram53_run0 := by decide +kernel

private theorem box27704_11_gram53_run : box27704_11_gram52_left.bind (run row27704Orientation.signs 12 0x52a8a297a287928387418541542187908490428082308130) = box27704_11_gram53_run0 :=
  box27704_11_gram53_run0_eq

def box27704_11_gram53 : Tree 12 := .close 12 0x52a8a297a287928387418541542187908490428082308130
private theorem box27704_11_gram53_checked : box27704_11_gram53.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram53_run (by decide +kernel)

private def box27704_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram52_right.bind (run row27704Orientation.signs 12 0xa950951050a9a097a0839083a08295419521918082308130))).map Grid.toRows)
private def box27704_11_gram54_run0 : Option (Grid 12) := box27704_11_gram54_run0Rows.map Grid.ofRows
private theorem box27704_11_gram54_run0_eq : (box27704_11_gram52_right.bind (run row27704Orientation.signs 12 0xa950951050a9a097a0839083a08295419521918082308130)) = box27704_11_gram54_run0 := by decide +kernel

private theorem box27704_11_gram54_run : box27704_11_gram52_right.bind (run row27704Orientation.signs 12 0xa950951050a9a097a0839083a08295419521918082308130) = box27704_11_gram54_run0 :=
  box27704_11_gram54_run0_eq

def box27704_11_gram54 : Tree 12 := .close 12 0xa950951050a9a097a0839083a08295419521918082308130
private theorem box27704_11_gram54_checked : box27704_11_gram54.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram54_run (by decide +kernel)

def box27704_11_gram52 : Tree 12 := .split 31 0x9740719270924081542150218490974070925261974070926132408184909180619492839083708297426481428140818741923186218490918082308130 0 8 (85435659266182) box27704_11_gram53 box27704_11_gram54
private theorem box27704_11_gram52_checked : box27704_11_gram52.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram52_run box27704_11_gram52_left_eq box27704_11_gram52_right_eq box27704_11_gram53_checked box27704_11_gram54_checked

private def box27704_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram51_right.bind (run row27704Orientation.signs 20 0xa970972070a9a098a97097407092974070929740a08270829742428187419283a083908382308130))).map Grid.toRows)
private def box27704_11_gram55_run0 : Option (Grid 12) := box27704_11_gram55_run0Rows.map Grid.ofRows
private theorem box27704_11_gram55_run0_eq : (box27704_11_gram51_right.bind (run row27704Orientation.signs 20 0xa970972070a9a098a97097407092974070929740a08270829742428187419283a083908382308130)) = box27704_11_gram55_run0 := by decide +kernel

private theorem box27704_11_gram55_run : box27704_11_gram51_right.bind (run row27704Orientation.signs 20 0xa970972070a9a098a97097407092974070929740a08270829742428187419283a083908382308130) = box27704_11_gram55_run0 :=
  box27704_11_gram55_run0_eq

def box27704_11_gram55 : Tree 12 := .close 20 0xa970972070a9a098a97097407092974070929740a08270829742428187419283a083908382308130
private theorem box27704_11_gram55_checked : box27704_11_gram55.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram55_run (by decide +kernel)

def box27704_11_gram51 : Tree 12 := .split 8 0x65b361b2652152b39083b263b2818230 0 8 (96597973334866) box27704_11_gram52 box27704_11_gram55
private theorem box27704_11_gram51_checked : box27704_11_gram51.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram51_run box27704_11_gram51_left_eq box27704_11_gram51_right_eq box27704_11_gram52_checked box27704_11_gram55_checked

def box27704_11_gram43 : Tree 12 := .split 13 0x5231b02132106132213032102130321021303210213032102130 0 8 (74273345197498) box27704_11_gram44 box27704_11_gram51
theorem box27704_11_gram43_checked : box27704_11_gram43.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram43_run box27704_11_gram43_left_eq box27704_11_gram43_right_eq box27704_11_gram44_checked box27704_11_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

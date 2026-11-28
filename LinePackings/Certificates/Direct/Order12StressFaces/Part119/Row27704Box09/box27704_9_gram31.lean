module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box09.Bounds

/-! # Gram checks for row 27704 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram1_right.bind (run row27704Orientation.signs 12 0x5231b0213210213032102130321021303210213032102130))).map Grid.toRows)
private def box27704_9_gram31_run0 : Option (Grid 12) := box27704_9_gram31_run0Rows.map Grid.ofRows
private theorem box27704_9_gram31_run0_eq : (box27704_9_gram1_right.bind (run row27704Orientation.signs 12 0x5231b0213210213032102130321021303210213032102130)) = box27704_9_gram31_run0 := by decide +kernel

private theorem box27704_9_gram31_run : box27704_9_gram1_right.bind (run row27704Orientation.signs 12 0x5231b0213210213032102130321021303210213032102130) = box27704_9_gram31_run0 :=
  box27704_9_gram31_run0_eq

private def box27704_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram31_run0 0 0 0 8 (72551732516032) false).map Grid.toRows)
private def box27704_9_gram31_left : Option (Grid 12) := box27704_9_gram31_leftRows.map Grid.ofRows
private theorem box27704_9_gram31_left_eq : splitChild? row27704Orientation.signs box27704_9_gram31_run0 0 0 0 8 (72551732516032) false = box27704_9_gram31_left := by decide +kernel

private def box27704_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram31_run0 0 0 0 8 (72551732516032) true).map Grid.toRows)
private def box27704_9_gram31_right : Option (Grid 12) := box27704_9_gram31_rightRows.map Grid.ofRows
private theorem box27704_9_gram31_right_eq : splitChild? row27704Orientation.signs box27704_9_gram31_run0 0 0 0 8 (72551732516032) true = box27704_9_gram31_right := by decide +kernel

private theorem box27704_9_gram32_run : box27704_9_gram31_left.bind (run row27704Orientation.signs 0 0x0) = box27704_9_gram31_left :=
  run_from_zero row27704Orientation.signs 0 box27704_9_gram31_left

private def box27704_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram31_left 0 0 0 8 (50063314234064) false).map Grid.toRows)
private def box27704_9_gram32_left : Option (Grid 12) := box27704_9_gram32_leftRows.map Grid.ofRows
private theorem box27704_9_gram32_left_eq : splitChild? row27704Orientation.signs box27704_9_gram31_left 0 0 0 8 (50063314234064) false = box27704_9_gram32_left := by decide +kernel

private def box27704_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram31_left 0 0 0 8 (50063314234064) true).map Grid.toRows)
private def box27704_9_gram32_right : Option (Grid 12) := box27704_9_gram32_rightRows.map Grid.ofRows
private theorem box27704_9_gram32_right_eq : splitChild? row27704Orientation.signs box27704_9_gram31_left 0 0 0 8 (50063314234064) true = box27704_9_gram32_right := by decide +kernel

private def box27704_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram32_left.bind (run row27704Orientation.signs 3 0x908340818490))).map Grid.toRows)
private def box27704_9_gram33_run0 : Option (Grid 12) := box27704_9_gram33_run0Rows.map Grid.ofRows
private theorem box27704_9_gram33_run0_eq : (box27704_9_gram32_left.bind (run row27704Orientation.signs 3 0x908340818490)) = box27704_9_gram33_run0 := by decide +kernel

private theorem box27704_9_gram33_run : box27704_9_gram32_left.bind (run row27704Orientation.signs 3 0x908340818490) = box27704_9_gram33_run0 :=
  box27704_9_gram33_run0_eq

private def box27704_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram33_run0 0 0 0 8 (38819105093080) false).map Grid.toRows)
private def box27704_9_gram33_left : Option (Grid 12) := box27704_9_gram33_leftRows.map Grid.ofRows
private theorem box27704_9_gram33_left_eq : splitChild? row27704Orientation.signs box27704_9_gram33_run0 0 0 0 8 (38819105093080) false = box27704_9_gram33_left := by decide +kernel

private def box27704_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram33_run0 0 0 0 8 (38819105093080) true).map Grid.toRows)
private def box27704_9_gram33_right : Option (Grid 12) := box27704_9_gram33_rightRows.map Grid.ofRows
private theorem box27704_9_gram33_right_eq : splitChild? row27704Orientation.signs box27704_9_gram33_run0 0 0 0 8 (38819105093080) true = box27704_9_gram33_right := by decide +kernel

private def box27704_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram33_left.bind (run row27704Orientation.signs 32 0xa274a472a281a480a1b5a0b5b084b453a082b451ba2150215480a1b5a27452635043b482b182ba2185215021a480a27452b3b463b2636453b481428154318490a4804380b296b19391839083a182a0824381a081408192318490918082308130))).map Grid.toRows)
private def box27704_9_gram34_run0 : Option (Grid 12) := box27704_9_gram34_run0Rows.map Grid.ofRows
private theorem box27704_9_gram34_run0_eq : (box27704_9_gram33_left.bind (run row27704Orientation.signs 32 0xa274a472a281a480a1b5a0b5b084b453a082b451ba2150215480a1b5a27452635043b482b182ba2185215021a480a27452b3b463b2636453b481428154318490a4804380b296b19391839083a182a0824381a081408192318490918082308130)) = box27704_9_gram34_run0 := by decide +kernel

private def box27704_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram34_run0.bind (run row27704Orientation.signs 16 0xa274a472a281a480a1b5a0b5b084b453a082b451ba2150215480a1b5a2745263))).map Grid.toRows)
private def box27704_9_gram34_run32 : Option (Grid 12) := box27704_9_gram34_run32Rows.map Grid.ofRows
private theorem box27704_9_gram34_run32_eq : (box27704_9_gram34_run0.bind (run row27704Orientation.signs 16 0xa274a472a281a480a1b5a0b5b084b453a082b451ba2150215480a1b5a2745263)) = box27704_9_gram34_run32 := by decide +kernel

private theorem box27704_9_gram34_run : box27704_9_gram33_left.bind (run row27704Orientation.signs 48 0xa274a472a281a480a1b5a0b5b084b453a082b451ba2150215480a1b5a27452635043b482b182ba2185215021a480a27452b3b463b2636453b481428154318490a4804380b296b19391839083a182a0824381a081408192318490918082308130) = box27704_9_gram34_run32 :=
  run_from_eq row27704Orientation.signs 32 16 0xa274a472a281a480a1b5a0b5b084b453a082b451ba2150215480a1b5a27452635043b482b182ba2185215021a480a27452b3b463b2636453b481428154318490a4804380b296b19391839083a182a0824381a081408192318490918082308130 box27704_9_gram34_run0_eq (box27704_9_gram34_run32_eq)

def box27704_9_gram34 : Tree 12 := .close 48 0xa274a472a281a480a1b5a0b5b084b453a082b451ba2150215480a1b5a27452635043b482b182ba2185215021a480a27452b3b463b2636453b481428154318490a4804380b296b19391839083a182a0824381a081408192318490918082308130
private theorem box27704_9_gram34_checked : box27704_9_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram34_run (by decide +kernel)

private def box27704_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram33_right.bind (run row27704Orientation.signs 27 0xb25152a8a297a274b1829742428185415421a480428052b38193b263a08284909180a287b29692839083874242814081849082308130))).map Grid.toRows)
private def box27704_9_gram35_run0 : Option (Grid 12) := box27704_9_gram35_run0Rows.map Grid.ofRows
private theorem box27704_9_gram35_run0_eq : (box27704_9_gram33_right.bind (run row27704Orientation.signs 27 0xb25152a8a297a274b1829742428185415421a480428052b38193b263a08284909180a287b29692839083874242814081849082308130)) = box27704_9_gram35_run0 := by decide +kernel

private theorem box27704_9_gram35_run : box27704_9_gram33_right.bind (run row27704Orientation.signs 27 0xb25152a8a297a274b1829742428185415421a480428052b38193b263a08284909180a287b29692839083874242814081849082308130) = box27704_9_gram35_run0 :=
  box27704_9_gram35_run0_eq

def box27704_9_gram35 : Tree 12 := .close 27 0xb25152a8a297a274b1829742428185415421a480428052b38193b263a08284909180a287b29692839083874242814081849082308130
private theorem box27704_9_gram35_checked : box27704_9_gram35.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram35_run (by decide +kernel)

def box27704_9_gram33 : Tree 12 := .split 3 0x908340818490 0 8 (38819105093080) box27704_9_gram34 box27704_9_gram35
private theorem box27704_9_gram33_checked : box27704_9_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram33_run box27704_9_gram33_left_eq box27704_9_gram33_right_eq box27704_9_gram34_checked box27704_9_gram35_checked

private def box27704_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram32_right.bind (run row27704Orientation.signs 30 0x4081a4908490a0814081819384909180a1b5ba81408181935263b1328490918052b38193b263408184909180b2969283a08390834081849082308130))).map Grid.toRows)
private def box27704_9_gram36_run0 : Option (Grid 12) := box27704_9_gram36_run0Rows.map Grid.ofRows
private theorem box27704_9_gram36_run0_eq : (box27704_9_gram32_right.bind (run row27704Orientation.signs 30 0x4081a4908490a0814081819384909180a1b5ba81408181935263b1328490918052b38193b263408184909180b2969283a08390834081849082308130)) = box27704_9_gram36_run0 := by decide +kernel

private theorem box27704_9_gram36_run : box27704_9_gram32_right.bind (run row27704Orientation.signs 30 0x4081a4908490a0814081819384909180a1b5ba81408181935263b1328490918052b38193b263408184909180b2969283a08390834081849082308130) = box27704_9_gram36_run0 :=
  box27704_9_gram36_run0_eq

private def box27704_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram36_run0 0 0 0 8 (61307523375048) false).map Grid.toRows)
private def box27704_9_gram36_left : Option (Grid 12) := box27704_9_gram36_leftRows.map Grid.ofRows
private theorem box27704_9_gram36_left_eq : splitChild? row27704Orientation.signs box27704_9_gram36_run0 0 0 0 8 (61307523375048) false = box27704_9_gram36_left := by decide +kernel

private def box27704_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram36_run0 0 0 0 8 (61307523375048) true).map Grid.toRows)
private def box27704_9_gram36_right : Option (Grid 12) := box27704_9_gram36_rightRows.map Grid.ofRows
private theorem box27704_9_gram36_right_eq : splitChild? row27704Orientation.signs box27704_9_gram36_run0 0 0 0 8 (61307523375048) true = box27704_9_gram36_right := by decide +kernel

private def box27704_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram36_left.bind (run row27704Orientation.signs 25 0x428787a575929541854195215421849042809180218075a852a8a28792839742874242814081854154218490428082308130))).map Grid.toRows)
private def box27704_9_gram37_run0 : Option (Grid 12) := box27704_9_gram37_run0Rows.map Grid.ofRows
private theorem box27704_9_gram37_run0_eq : (box27704_9_gram36_left.bind (run row27704Orientation.signs 25 0x428787a575929541854195215421849042809180218075a852a8a28792839742874242814081854154218490428082308130)) = box27704_9_gram37_run0 := by decide +kernel

private theorem box27704_9_gram37_run : box27704_9_gram36_left.bind (run row27704Orientation.signs 25 0x428787a575929541854195215421849042809180218075a852a8a28792839742874242814081854154218490428082308130) = box27704_9_gram37_run0 :=
  box27704_9_gram37_run0_eq

def box27704_9_gram37 : Tree 12 := .close 25 0x428787a575929541854195215421849042809180218075a852a8a28792839742874242814081854154218490428082308130
private theorem box27704_9_gram37_checked : box27704_9_gram37.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram37_run (by decide +kernel)

private def box27704_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram36_right.bind (run row27704Orientation.signs 28 0x428787a5759297428742428195418541952154218490918075a852a8a274928390838742428140818741854154218490a480428082308130))).map Grid.toRows)
private def box27704_9_gram38_run0 : Option (Grid 12) := box27704_9_gram38_run0Rows.map Grid.ofRows
private theorem box27704_9_gram38_run0_eq : (box27704_9_gram36_right.bind (run row27704Orientation.signs 28 0x428787a5759297428742428195418541952154218490918075a852a8a274928390838742428140818741854154218490a480428082308130)) = box27704_9_gram38_run0 := by decide +kernel

private theorem box27704_9_gram38_run : box27704_9_gram36_right.bind (run row27704Orientation.signs 28 0x428787a5759297428742428195418541952154218490918075a852a8a274928390838742428140818741854154218490a480428082308130) = box27704_9_gram38_run0 :=
  box27704_9_gram38_run0_eq

def box27704_9_gram38 : Tree 12 := .close 28 0x428787a5759297428742428195418541952154218490918075a852a8a274928390838742428140818741854154218490a480428082308130
private theorem box27704_9_gram38_checked : box27704_9_gram38.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram38_run (by decide +kernel)

def box27704_9_gram36 : Tree 12 := .split 30 0x4081a4908490a0814081819384909180a1b5ba81408181935263b1328490918052b38193b263408184909180b2969283a08390834081849082308130 0 8 (61307523375048) box27704_9_gram37 box27704_9_gram38
private theorem box27704_9_gram36_checked : box27704_9_gram36.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram36_run box27704_9_gram36_left_eq box27704_9_gram36_right_eq box27704_9_gram37_checked box27704_9_gram38_checked

def box27704_9_gram32 : Tree 12 := .split 0 0x0 0 8 (50063314234064) box27704_9_gram33 box27704_9_gram36
private theorem box27704_9_gram32_checked : box27704_9_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram32_run box27704_9_gram32_left_eq box27704_9_gram32_right_eq box27704_9_gram33_checked box27704_9_gram36_checked

private def box27704_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram31_right.bind (run row27704Orientation.signs 7 0x52b39283a0839083b263b2818230))).map Grid.toRows)
private def box27704_9_gram39_run0 : Option (Grid 12) := box27704_9_gram39_run0Rows.map Grid.ofRows
private theorem box27704_9_gram39_run0_eq : (box27704_9_gram31_right.bind (run row27704Orientation.signs 7 0x52b39283a0839083b263b2818230)) = box27704_9_gram39_run0 := by decide +kernel

private theorem box27704_9_gram39_run : box27704_9_gram31_right.bind (run row27704Orientation.signs 7 0x52b39283a0839083b263b2818230) = box27704_9_gram39_run0 :=
  box27704_9_gram39_run0_eq

private def box27704_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram39_run0 0 0 0 8 (95040150798000) false).map Grid.toRows)
private def box27704_9_gram39_left : Option (Grid 12) := box27704_9_gram39_leftRows.map Grid.ofRows
private theorem box27704_9_gram39_left_eq : splitChild? row27704Orientation.signs box27704_9_gram39_run0 0 0 0 8 (95040150798000) false = box27704_9_gram39_left := by decide +kernel

private def box27704_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram39_run0 0 0 0 8 (95040150798000) true).map Grid.toRows)
private def box27704_9_gram39_right : Option (Grid 12) := box27704_9_gram39_rightRows.map Grid.ofRows
private theorem box27704_9_gram39_right_eq : splitChild? row27704Orientation.signs box27704_9_gram39_run0 0 0 0 8 (95040150798000) true = box27704_9_gram39_right := by decide +kernel

private def box27704_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram39_left.bind (run row27704Orientation.signs 32 0xa072a251a180a120521070a950a9a0977092a0829740a27470924281408195415421a490849091809740928390837092a082708297424281408192318490918082308130))).map Grid.toRows)
private def box27704_9_gram40_run0 : Option (Grid 12) := box27704_9_gram40_run0Rows.map Grid.ofRows
private theorem box27704_9_gram40_run0_eq : (box27704_9_gram39_left.bind (run row27704Orientation.signs 32 0xa072a251a180a120521070a950a9a0977092a0829740a27470924281408195415421a490849091809740928390837092a082708297424281408192318490918082308130)) = box27704_9_gram40_run0 := by decide +kernel

private def box27704_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram40_run0.bind (run row27704Orientation.signs 2 0xa072a251))).map Grid.toRows)
private def box27704_9_gram40_run32 : Option (Grid 12) := box27704_9_gram40_run32Rows.map Grid.ofRows
private theorem box27704_9_gram40_run32_eq : (box27704_9_gram40_run0.bind (run row27704Orientation.signs 2 0xa072a251)) = box27704_9_gram40_run32 := by decide +kernel

private theorem box27704_9_gram40_run : box27704_9_gram39_left.bind (run row27704Orientation.signs 34 0xa072a251a180a120521070a950a9a0977092a0829740a27470924281408195415421a490849091809740928390837092a082708297424281408192318490918082308130) = box27704_9_gram40_run32 :=
  run_from_eq row27704Orientation.signs 32 2 0xa072a251a180a120521070a950a9a0977092a0829740a27470924281408195415421a490849091809740928390837092a082708297424281408192318490918082308130 box27704_9_gram40_run0_eq (box27704_9_gram40_run32_eq)

def box27704_9_gram40 : Tree 12 := .close 34 0xa072a251a180a120521070a950a9a0977092a0829740a27470924281408195415421a490849091809740928390837092a082708297424281408192318490918082308130
private theorem box27704_9_gram40_checked : box27704_9_gram40.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram40_run (by decide +kernel)

private def box27704_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram39_right.bind (run row27704Orientation.signs 29 0x972070a992a7a297a097a274a092a490a9709740a2747092a082974042a770829742428140818741a4908490a2909283a0839083a08282308130))).map Grid.toRows)
private def box27704_9_gram41_run0 : Option (Grid 12) := box27704_9_gram41_run0Rows.map Grid.ofRows
private theorem box27704_9_gram41_run0_eq : (box27704_9_gram39_right.bind (run row27704Orientation.signs 29 0x972070a992a7a297a097a274a092a490a9709740a2747092a082974042a770829742428140818741a4908490a2909283a0839083a08282308130)) = box27704_9_gram41_run0 := by decide +kernel

private theorem box27704_9_gram41_run : box27704_9_gram39_right.bind (run row27704Orientation.signs 29 0x972070a992a7a297a097a274a092a490a9709740a2747092a082974042a770829742428140818741a4908490a2909283a0839083a08282308130) = box27704_9_gram41_run0 :=
  box27704_9_gram41_run0_eq

def box27704_9_gram41 : Tree 12 := .close 29 0x972070a992a7a297a097a274a092a490a9709740a2747092a082974042a770829742428140818741a4908490a2909283a0839083a08282308130
private theorem box27704_9_gram41_checked : box27704_9_gram41.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram41_run (by decide +kernel)

def box27704_9_gram39 : Tree 12 := .split 7 0x52b39283a0839083b263b2818230 0 8 (95040150798000) box27704_9_gram40 box27704_9_gram41
private theorem box27704_9_gram39_checked : box27704_9_gram39.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram39_run box27704_9_gram39_left_eq box27704_9_gram39_right_eq box27704_9_gram40_checked box27704_9_gram41_checked

def box27704_9_gram31 : Tree 12 := .split 12 0x5231b0213210213032102130321021303210213032102130 0 8 (72551732516032) box27704_9_gram32 box27704_9_gram39
theorem box27704_9_gram31_checked : box27704_9_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram31_run box27704_9_gram31_left_eq box27704_9_gram31_right_eq box27704_9_gram32_checked box27704_9_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram92_right.bind (run row12133Orientation.signs 2 0xb4984081))).map Grid.toRows)
private def box12133_15_gram144_run0 : Option (Grid 12) := box12133_15_gram144_run0Rows.map Grid.ofRows
private theorem box12133_15_gram144_run0_eq : (box12133_15_gram92_right.bind (run row12133Orientation.signs 2 0xb4984081)) = box12133_15_gram144_run0 := by decide +kernel

private theorem box12133_15_gram144_run : box12133_15_gram92_right.bind (run row12133Orientation.signs 2 0xb4984081) = box12133_15_gram144_run0 :=
  box12133_15_gram144_run0_eq

private def box12133_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram144_run0 0 0 1 10 (52354182665581) false).map Grid.toRows)
private def box12133_15_gram144_left : Option (Grid 12) := box12133_15_gram144_leftRows.map Grid.ofRows
private theorem box12133_15_gram144_left_eq : splitChild? row12133Orientation.signs box12133_15_gram144_run0 0 0 1 10 (52354182665581) false = box12133_15_gram144_left := by decide +kernel

private def box12133_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram144_run0 0 0 1 10 (52354182665581) true).map Grid.toRows)
private def box12133_15_gram144_right : Option (Grid 12) := box12133_15_gram144_rightRows.map Grid.ofRows
private theorem box12133_15_gram144_right_eq : splitChild? row12133Orientation.signs box12133_15_gram144_run0 0 0 1 10 (52354182665581) true = box12133_15_gram144_right := by decide +kernel

private def box12133_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram144_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_15_gram145_run0 : Option (Grid 12) := box12133_15_gram145_run0Rows.map Grid.ofRows
private theorem box12133_15_gram145_run0_eq : (box12133_15_gram144_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_15_gram145_run0 := by decide +kernel

private theorem box12133_15_gram145_run : box12133_15_gram144_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_15_gram145_run0 :=
  box12133_15_gram145_run0_eq

private def box12133_15_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram145_run0 0 0 1 8 (143719492372233) false).map Grid.toRows)
private def box12133_15_gram145_left : Option (Grid 12) := box12133_15_gram145_leftRows.map Grid.ofRows
private theorem box12133_15_gram145_left_eq : splitChild? row12133Orientation.signs box12133_15_gram145_run0 0 0 1 8 (143719492372233) false = box12133_15_gram145_left := by decide +kernel

private def box12133_15_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram145_run0 0 0 1 8 (143719492372233) true).map Grid.toRows)
private def box12133_15_gram145_right : Option (Grid 12) := box12133_15_gram145_rightRows.map Grid.ofRows
private theorem box12133_15_gram145_right_eq : splitChild? row12133Orientation.signs box12133_15_gram145_run0 0 0 1 8 (143719492372233) true = box12133_15_gram145_right := by decide +kernel

private def box12133_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram145_left.bind (run row12133Orientation.signs 32 0xb07670b3703272b1b2a1ba21b7213240214021304320321021b772b642b3b24360a2b7a13240a210421042a5ba85a2b1b5a1ba7154a0a8502130ba845183ba41a041b7315380a850324042105398b198b38493849184b08450a24381a0814081a8418031))).map Grid.toRows)
private def box12133_15_gram146_run0 : Option (Grid 12) := box12133_15_gram146_run0Rows.map Grid.ofRows
private theorem box12133_15_gram146_run0_eq : (box12133_15_gram145_left.bind (run row12133Orientation.signs 32 0xb07670b3703272b1b2a1ba21b7213240214021304320321021b772b642b3b24360a2b7a13240a210421042a5ba85a2b1b5a1ba7154a0a8502130ba845183ba41a041b7315380a850324042105398b198b38493849184b08450a24381a0814081a8418031)) = box12133_15_gram146_run0 := by decide +kernel

private def box12133_15_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram146_run0.bind (run row12133Orientation.signs 18 0xb07670b3703272b1b2a1ba21b7213240214021304320321021b772b642b3b24360a2b7a1))).map Grid.toRows)
private def box12133_15_gram146_run32 : Option (Grid 12) := box12133_15_gram146_run32Rows.map Grid.ofRows
private theorem box12133_15_gram146_run32_eq : (box12133_15_gram146_run0.bind (run row12133Orientation.signs 18 0xb07670b3703272b1b2a1ba21b7213240214021304320321021b772b642b3b24360a2b7a1)) = box12133_15_gram146_run32 := by decide +kernel

private theorem box12133_15_gram146_run : box12133_15_gram145_left.bind (run row12133Orientation.signs 50 0xb07670b3703272b1b2a1ba21b7213240214021304320321021b772b642b3b24360a2b7a13240a210421042a5ba85a2b1b5a1ba7154a0a8502130ba845183ba41a041b7315380a850324042105398b198b38493849184b08450a24381a0814081a8418031) = box12133_15_gram146_run32 :=
  run_from_eq row12133Orientation.signs 32 18 0xb07670b3703272b1b2a1ba21b7213240214021304320321021b772b642b3b24360a2b7a13240a210421042a5ba85a2b1b5a1ba7154a0a8502130ba845183ba41a041b7315380a850324042105398b198b38493849184b08450a24381a0814081a8418031 box12133_15_gram146_run0_eq (box12133_15_gram146_run32_eq)

def box12133_15_gram146 : Tree 12 := .close 50 0xb07670b3703272b1b2a1ba21b7213240214021304320321021b772b642b3b24360a2b7a13240a210421042a5ba85a2b1b5a1ba7154a0a8502130ba845183ba41a041b7315380a850324042105398b198b38493849184b08450a24381a0814081a8418031
private theorem box12133_15_gram146_checked : box12133_15_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram145_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram146_run (by decide +kernel)

private def box12133_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram145_right.bind (run row12133Orientation.signs 5 0x90839384438140818031))).map Grid.toRows)
private def box12133_15_gram147_run0 : Option (Grid 12) := box12133_15_gram147_run0Rows.map Grid.ofRows
private theorem box12133_15_gram147_run0_eq : (box12133_15_gram145_right.bind (run row12133Orientation.signs 5 0x90839384438140818031)) = box12133_15_gram147_run0 := by decide +kernel

private theorem box12133_15_gram147_run : box12133_15_gram145_right.bind (run row12133Orientation.signs 5 0x90839384438140818031) = box12133_15_gram147_run0 :=
  box12133_15_gram147_run0_eq

private def box12133_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram147_run0 0 0 4 8 (85995434658944) false).map Grid.toRows)
private def box12133_15_gram147_left : Option (Grid 12) := box12133_15_gram147_leftRows.map Grid.ofRows
private theorem box12133_15_gram147_left_eq : splitChild? row12133Orientation.signs box12133_15_gram147_run0 0 0 4 8 (85995434658944) false = box12133_15_gram147_left := by decide +kernel

private def box12133_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram147_run0 0 0 4 8 (85995434658944) true).map Grid.toRows)
private def box12133_15_gram147_right : Option (Grid 12) := box12133_15_gram147_rightRows.map Grid.ofRows
private theorem box12133_15_gram147_right_eq : splitChild? row12133Orientation.signs box12133_15_gram147_run0 0 0 4 8 (85995434658944) true = box12133_15_gram147_right := by decide +kernel

private def box12133_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram147_left.bind (run row12133Orientation.signs 20 0xb2434210213032404210213032404210b384b1845183ba71b731b4985398b198ba84938491844381))).map Grid.toRows)
private def box12133_15_gram148_run0 : Option (Grid 12) := box12133_15_gram148_run0Rows.map Grid.ofRows
private theorem box12133_15_gram148_run0_eq : (box12133_15_gram147_left.bind (run row12133Orientation.signs 20 0xb2434210213032404210213032404210b384b1845183ba71b731b4985398b198ba84938491844381)) = box12133_15_gram148_run0 := by decide +kernel

private theorem box12133_15_gram148_run : box12133_15_gram147_left.bind (run row12133Orientation.signs 20 0xb2434210213032404210213032404210b384b1845183ba71b731b4985398b198ba84938491844381) = box12133_15_gram148_run0 :=
  box12133_15_gram148_run0_eq

private def box12133_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram148_run0 0 0 1 10 (41115277309591) false).map Grid.toRows)
private def box12133_15_gram148_left : Option (Grid 12) := box12133_15_gram148_leftRows.map Grid.ofRows
private theorem box12133_15_gram148_left_eq : splitChild? row12133Orientation.signs box12133_15_gram148_run0 0 0 1 10 (41115277309591) false = box12133_15_gram148_left := by decide +kernel

private def box12133_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram148_run0 0 0 1 10 (41115277309591) true).map Grid.toRows)
private def box12133_15_gram148_right : Option (Grid 12) := box12133_15_gram148_rightRows.map Grid.ofRows
private theorem box12133_15_gram148_right_eq : splitChild? row12133Orientation.signs box12133_15_gram148_run0 0 0 1 10 (41115277309591) true = box12133_15_gram148_right := by decide +kernel

private def box12133_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram148_left.bind (run row12133Orientation.signs 20 0xb076b0846072b7a140a1a08772b6ba85708387a1a871b27172b687b474b1b7a1b5a174a1ba41a841))).map Grid.toRows)
private def box12133_15_gram149_run0 : Option (Grid 12) := box12133_15_gram149_run0Rows.map Grid.ofRows
private theorem box12133_15_gram149_run0_eq : (box12133_15_gram148_left.bind (run row12133Orientation.signs 20 0xb076b0846072b7a140a1a08772b6ba85708387a1a871b27172b687b474b1b7a1b5a174a1ba41a841)) = box12133_15_gram149_run0 := by decide +kernel

private theorem box12133_15_gram149_run : box12133_15_gram148_left.bind (run row12133Orientation.signs 20 0xb076b0846072b7a140a1a08772b6ba85708387a1a871b27172b687b474b1b7a1b5a174a1ba41a841) = box12133_15_gram149_run0 :=
  box12133_15_gram149_run0_eq

def box12133_15_gram149 : Tree 12 := .close 20 0xb076b0846072b7a140a1a08772b6ba85708387a1a871b27172b687b474b1b7a1b5a174a1ba41a841
private theorem box12133_15_gram149_checked : box12133_15_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram148_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram149_run (by decide +kernel)

private def box12133_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram148_right.bind (run row12133Orientation.signs 11 0x51a454b8b5a151a4324054b8b5a1ba85b5a1ba85a841))).map Grid.toRows)
private def box12133_15_gram150_run0 : Option (Grid 12) := box12133_15_gram150_run0Rows.map Grid.ofRows
private theorem box12133_15_gram150_run0_eq : (box12133_15_gram148_right.bind (run row12133Orientation.signs 11 0x51a454b8b5a151a4324054b8b5a1ba85b5a1ba85a841)) = box12133_15_gram150_run0 := by decide +kernel

private theorem box12133_15_gram150_run : box12133_15_gram148_right.bind (run row12133Orientation.signs 11 0x51a454b8b5a151a4324054b8b5a1ba85b5a1ba85a841) = box12133_15_gram150_run0 :=
  box12133_15_gram150_run0_eq

private def box12133_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram150_run0 0 0 1 8 (154716053251767) false).map Grid.toRows)
private def box12133_15_gram150_left : Option (Grid 12) := box12133_15_gram150_leftRows.map Grid.ofRows
private theorem box12133_15_gram150_left_eq : splitChild? row12133Orientation.signs box12133_15_gram150_run0 0 0 1 8 (154716053251767) false = box12133_15_gram150_left := by decide +kernel

private def box12133_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram150_run0 0 0 1 8 (154716053251767) true).map Grid.toRows)
private def box12133_15_gram150_right : Option (Grid 12) := box12133_15_gram150_rightRows.map Grid.ofRows
private theorem box12133_15_gram150_right_eq : splitChild? row12133Orientation.signs box12133_15_gram150_run0 0 0 1 8 (154716053251767) true = box12133_15_gram150_right := by decide +kernel

private def box12133_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram150_left.bind (run row12133Orientation.signs 13 0x40b8b07670b360b3b7a1b198ba859184b084b5a14081a8418031))).map Grid.toRows)
private def box12133_15_gram151_run0 : Option (Grid 12) := box12133_15_gram151_run0Rows.map Grid.ofRows
private theorem box12133_15_gram151_run0_eq : (box12133_15_gram150_left.bind (run row12133Orientation.signs 13 0x40b8b07670b360b3b7a1b198ba859184b084b5a14081a8418031)) = box12133_15_gram151_run0 := by decide +kernel

private theorem box12133_15_gram151_run : box12133_15_gram150_left.bind (run row12133Orientation.signs 13 0x40b8b07670b360b3b7a1b198ba859184b084b5a14081a8418031) = box12133_15_gram151_run0 :=
  box12133_15_gram151_run0_eq

def box12133_15_gram151 : Tree 12 := .close 13 0x40b8b07670b360b3b7a1b198ba859184b084b5a14081a8418031
private theorem box12133_15_gram151_checked : box12133_15_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram150_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram151_run (by decide +kernel)

private def box12133_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram150_right.bind (run row12133Orientation.signs 28 0x703272b132b121402130321021b772b642b371b370b3b243b7a1b73132404210b198ba85b3849184b084b5a142a143814081a84180312130))).map Grid.toRows)
private def box12133_15_gram152_run0 : Option (Grid 12) := box12133_15_gram152_run0Rows.map Grid.ofRows
private theorem box12133_15_gram152_run0_eq : (box12133_15_gram150_right.bind (run row12133Orientation.signs 28 0x703272b132b121402130321021b772b642b371b370b3b243b7a1b73132404210b198ba85b3849184b084b5a142a143814081a84180312130)) = box12133_15_gram152_run0 := by decide +kernel

private theorem box12133_15_gram152_run : box12133_15_gram150_right.bind (run row12133Orientation.signs 28 0x703272b132b121402130321021b772b642b371b370b3b243b7a1b73132404210b198ba85b3849184b084b5a142a143814081a84180312130) = box12133_15_gram152_run0 :=
  box12133_15_gram152_run0_eq

def box12133_15_gram152 : Tree 12 := .close 28 0x703272b132b121402130321021b772b642b371b370b3b243b7a1b73132404210b198ba85b3849184b084b5a142a143814081a84180312130
private theorem box12133_15_gram152_checked : box12133_15_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram150_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram152_run (by decide +kernel)

def box12133_15_gram150 : Tree 12 := .split 11 0x51a454b8b5a151a4324054b8b5a1ba85b5a1ba85a841 1 8 (154716053251767) box12133_15_gram151 box12133_15_gram152
private theorem box12133_15_gram150_checked : box12133_15_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram148_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram150_run box12133_15_gram150_left_eq box12133_15_gram150_right_eq box12133_15_gram151_checked box12133_15_gram152_checked

def box12133_15_gram148 : Tree 12 := .split 20 0xb2434210213032404210213032404210b384b1845183ba71b731b4985398b198ba84938491844381 1 10 (41115277309591) box12133_15_gram149 box12133_15_gram150
private theorem box12133_15_gram148_checked : box12133_15_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram147_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram148_run box12133_15_gram148_left_eq box12133_15_gram148_right_eq box12133_15_gram149_checked box12133_15_gram150_checked

private def box12133_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram147_right.bind (run row12133Orientation.signs 32 0x703272b132b12130b120321021b772b6b07660b37083b7a187a1a871b271ba51213072b687b4b384b08471b35183b24374b1b7a1ba71ba41b731538032404210b4985398b1985098ba84b38493849184908443814081a841))).map Grid.toRows)
private def box12133_15_gram153_run0 : Option (Grid 12) := box12133_15_gram153_run0Rows.map Grid.ofRows
private theorem box12133_15_gram153_run0_eq : (box12133_15_gram147_right.bind (run row12133Orientation.signs 32 0x703272b132b12130b120321021b772b6b07660b37083b7a187a1a871b271ba51213072b687b4b384b08471b35183b24374b1b7a1ba71ba41b731538032404210b4985398b1985098ba84b38493849184908443814081a841)) = box12133_15_gram153_run0 := by decide +kernel

private def box12133_15_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram153_run0.bind (run row12133Orientation.signs 12 0x703272b132b12130b120321021b772b6b07660b37083b7a1))).map Grid.toRows)
private def box12133_15_gram153_run32 : Option (Grid 12) := box12133_15_gram153_run32Rows.map Grid.ofRows
private theorem box12133_15_gram153_run32_eq : (box12133_15_gram153_run0.bind (run row12133Orientation.signs 12 0x703272b132b12130b120321021b772b6b07660b37083b7a1)) = box12133_15_gram153_run32 := by decide +kernel

private theorem box12133_15_gram153_run : box12133_15_gram147_right.bind (run row12133Orientation.signs 44 0x703272b132b12130b120321021b772b6b07660b37083b7a187a1a871b271ba51213072b687b4b384b08471b35183b24374b1b7a1ba71ba41b731538032404210b4985398b1985098ba84b38493849184908443814081a841) = box12133_15_gram153_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0x703272b132b12130b120321021b772b6b07660b37083b7a187a1a871b271ba51213072b687b4b384b08471b35183b24374b1b7a1ba71ba41b731538032404210b4985398b1985098ba84b38493849184908443814081a841 box12133_15_gram153_run0_eq (box12133_15_gram153_run32_eq)

def box12133_15_gram153 : Tree 12 := .close 44 0x703272b132b12130b120321021b772b6b07660b37083b7a187a1a871b271ba51213072b687b4b384b08471b35183b24374b1b7a1ba71ba41b731538032404210b4985398b1985098ba84b38493849184908443814081a841
private theorem box12133_15_gram153_checked : box12133_15_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram147_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram153_run (by decide +kernel)

def box12133_15_gram147 : Tree 12 := .split 5 0x90839384438140818031 4 8 (85995434658944) box12133_15_gram148 box12133_15_gram153
private theorem box12133_15_gram147_checked : box12133_15_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram145_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram147_run box12133_15_gram147_left_eq box12133_15_gram147_right_eq box12133_15_gram148_checked box12133_15_gram153_checked

def box12133_15_gram145 : Tree 12 := .split 2 0x42a1a041 1 8 (143719492372233) box12133_15_gram146 box12133_15_gram147
private theorem box12133_15_gram145_checked : box12133_15_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram144_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram145_run box12133_15_gram145_left_eq box12133_15_gram145_right_eq box12133_15_gram146_checked box12133_15_gram147_checked

private def box12133_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram144_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_15_gram154_run0 : Option (Grid 12) := box12133_15_gram154_run0Rows.map Grid.ofRows
private theorem box12133_15_gram154_run0_eq : (box12133_15_gram144_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_15_gram154_run0 := by decide +kernel

private theorem box12133_15_gram154_run : box12133_15_gram144_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_15_gram154_run0 :=
  box12133_15_gram154_run0_eq

private def box12133_15_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram154_run0 0 0 1 8 (143719492372233) false).map Grid.toRows)
private def box12133_15_gram154_left : Option (Grid 12) := box12133_15_gram154_leftRows.map Grid.ofRows
private theorem box12133_15_gram154_left_eq : splitChild? row12133Orientation.signs box12133_15_gram154_run0 0 0 1 8 (143719492372233) false = box12133_15_gram154_left := by decide +kernel

private def box12133_15_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram154_run0 0 0 1 8 (143719492372233) true).map Grid.toRows)
private def box12133_15_gram154_right : Option (Grid 12) := box12133_15_gram154_rightRows.map Grid.ofRows
private theorem box12133_15_gram154_right_eq : splitChild? row12133Orientation.signs box12133_15_gram154_run0 0 0 1 8 (143719492372233) true = box12133_15_gram154_right := by decide +kernel

private def box12133_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram154_left.bind (run row12133Orientation.signs 8 0x32404210213032404210438140818031))).map Grid.toRows)
private def box12133_15_gram155_run0 : Option (Grid 12) := box12133_15_gram155_run0Rows.map Grid.ofRows
private theorem box12133_15_gram155_run0_eq : (box12133_15_gram154_left.bind (run row12133Orientation.signs 8 0x32404210213032404210438140818031)) = box12133_15_gram155_run0 := by decide +kernel

private theorem box12133_15_gram155_run : box12133_15_gram154_left.bind (run row12133Orientation.signs 8 0x32404210213032404210438140818031) = box12133_15_gram155_run0 :=
  box12133_15_gram155_run0_eq

private def box12133_15_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram155_run0 0 0 4 8 (85995434658944) false).map Grid.toRows)
private def box12133_15_gram155_left : Option (Grid 12) := box12133_15_gram155_leftRows.map Grid.ofRows
private theorem box12133_15_gram155_left_eq : splitChild? row12133Orientation.signs box12133_15_gram155_run0 0 0 4 8 (85995434658944) false = box12133_15_gram155_left := by decide +kernel

private def box12133_15_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram155_run0 0 0 4 8 (85995434658944) true).map Grid.toRows)
private def box12133_15_gram155_right : Option (Grid 12) := box12133_15_gram155_rightRows.map Grid.ofRows
private theorem box12133_15_gram155_right_eq : splitChild? row12133Orientation.signs box12133_15_gram155_run0 0 0 4 8 (85995434658944) true = box12133_15_gram155_right := by decide +kernel

private def box12133_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram155_left.bind (run row12133Orientation.signs 8 0x40b8b06260b3b243b498b384b0844381))).map Grid.toRows)
private def box12133_15_gram156_run0 : Option (Grid 12) := box12133_15_gram156_run0Rows.map Grid.ofRows
private theorem box12133_15_gram156_run0_eq : (box12133_15_gram155_left.bind (run row12133Orientation.signs 8 0x40b8b06260b3b243b498b384b0844381)) = box12133_15_gram156_run0 := by decide +kernel

private theorem box12133_15_gram156_run : box12133_15_gram155_left.bind (run row12133Orientation.signs 8 0x40b8b06260b3b243b498b384b0844381) = box12133_15_gram156_run0 :=
  box12133_15_gram156_run0_eq

def box12133_15_gram156 : Tree 12 := .close 8 0x40b8b06260b3b243b498b384b0844381
private theorem box12133_15_gram156_checked : box12133_15_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram155_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram156_run (by decide +kernel)

private def box12133_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram155_right.bind (run row12133Orientation.signs 16 0xa072a2b172b1ba71ba41b731b2404210b498b198ba849184b084b24340812130))).map Grid.toRows)
private def box12133_15_gram157_run0 : Option (Grid 12) := box12133_15_gram157_run0Rows.map Grid.ofRows
private theorem box12133_15_gram157_run0_eq : (box12133_15_gram155_right.bind (run row12133Orientation.signs 16 0xa072a2b172b1ba71ba41b731b2404210b498b198ba849184b084b24340812130)) = box12133_15_gram157_run0 := by decide +kernel

private theorem box12133_15_gram157_run : box12133_15_gram155_right.bind (run row12133Orientation.signs 16 0xa072a2b172b1ba71ba41b731b2404210b498b198ba849184b084b24340812130) = box12133_15_gram157_run0 :=
  box12133_15_gram157_run0_eq

def box12133_15_gram157 : Tree 12 := .close 16 0xa072a2b172b1ba71ba41b731b2404210b498b198ba849184b084b24340812130
private theorem box12133_15_gram157_checked : box12133_15_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram155_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram157_run (by decide +kernel)

def box12133_15_gram155 : Tree 12 := .split 8 0x32404210213032404210438140818031 4 8 (85995434658944) box12133_15_gram156 box12133_15_gram157
private theorem box12133_15_gram155_checked : box12133_15_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram154_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram155_run box12133_15_gram155_left_eq box12133_15_gram155_right_eq box12133_15_gram156_checked box12133_15_gram157_checked

private def box12133_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram154_right.bind (run row12133Orientation.signs 7 0x9031421093849184438140818031))).map Grid.toRows)
private def box12133_15_gram158_run0 : Option (Grid 12) := box12133_15_gram158_run0Rows.map Grid.ofRows
private theorem box12133_15_gram158_run0_eq : (box12133_15_gram154_right.bind (run row12133Orientation.signs 7 0x9031421093849184438140818031)) = box12133_15_gram158_run0 := by decide +kernel

private theorem box12133_15_gram158_run : box12133_15_gram154_right.bind (run row12133Orientation.signs 7 0x9031421093849184438140818031) = box12133_15_gram158_run0 :=
  box12133_15_gram158_run0_eq

private def box12133_15_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram158_run0 0 0 4 8 (85995434658944) false).map Grid.toRows)
private def box12133_15_gram158_left : Option (Grid 12) := box12133_15_gram158_leftRows.map Grid.ofRows
private theorem box12133_15_gram158_left_eq : splitChild? row12133Orientation.signs box12133_15_gram158_run0 0 0 4 8 (85995434658944) false = box12133_15_gram158_left := by decide +kernel

private def box12133_15_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram158_run0 0 0 4 8 (85995434658944) true).map Grid.toRows)
private def box12133_15_gram158_right : Option (Grid 12) := box12133_15_gram158_rightRows.map Grid.ofRows
private theorem box12133_15_gram158_right_eq : splitChild? row12133Orientation.signs box12133_15_gram158_run0 0 0 4 8 (85995434658944) true = box12133_15_gram158_right := by decide +kernel

private def box12133_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram158_left.bind (run row12133Orientation.signs 32 0x3240421042a551a4213054b8b5a1324042102130ba51324042a551a454b8b5a1ba8551a454b8b5a1ba8551a45183ba41b73154b8b184b580b4985398b198ba849384b0844381a841))).map Grid.toRows)
private def box12133_15_gram159_run0 : Option (Grid 12) := box12133_15_gram159_run0Rows.map Grid.ofRows
private theorem box12133_15_gram159_run0_eq : (box12133_15_gram158_left.bind (run row12133Orientation.signs 32 0x3240421042a551a4213054b8b5a1324042102130ba51324042a551a454b8b5a1ba8551a454b8b5a1ba8551a45183ba41b73154b8b184b580b4985398b198ba849384b0844381a841)) = box12133_15_gram159_run0 := by decide +kernel

private def box12133_15_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram159_run0.bind (run row12133Orientation.signs 4 0x3240421042a551a4))).map Grid.toRows)
private def box12133_15_gram159_run32 : Option (Grid 12) := box12133_15_gram159_run32Rows.map Grid.ofRows
private theorem box12133_15_gram159_run32_eq : (box12133_15_gram159_run0.bind (run row12133Orientation.signs 4 0x3240421042a551a4)) = box12133_15_gram159_run32 := by decide +kernel

private theorem box12133_15_gram159_run : box12133_15_gram158_left.bind (run row12133Orientation.signs 36 0x3240421042a551a4213054b8b5a1324042102130ba51324042a551a454b8b5a1ba8551a454b8b5a1ba8551a45183ba41b73154b8b184b580b4985398b198ba849384b0844381a841) = box12133_15_gram159_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x3240421042a551a4213054b8b5a1324042102130ba51324042a551a454b8b5a1ba8551a454b8b5a1ba8551a45183ba41b73154b8b184b580b4985398b198ba849384b0844381a841 box12133_15_gram159_run0_eq (box12133_15_gram159_run32_eq)

private def box12133_15_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram159_run32 0 0 1 10 (63593088021571) false).map Grid.toRows)
private def box12133_15_gram159_left : Option (Grid 12) := box12133_15_gram159_leftRows.map Grid.ofRows
private theorem box12133_15_gram159_left_eq : splitChild? row12133Orientation.signs box12133_15_gram159_run32 0 0 1 10 (63593088021571) false = box12133_15_gram159_left := by decide +kernel

private def box12133_15_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram159_run32 0 0 1 10 (63593088021571) true).map Grid.toRows)
private def box12133_15_gram159_right : Option (Grid 12) := box12133_15_gram159_rightRows.map Grid.ofRows
private theorem box12133_15_gram159_right_eq : splitChild? row12133Orientation.signs box12133_15_gram159_run32 0 0 1 10 (63593088021571) true = box12133_15_gram159_right := by decide +kernel

private def box12133_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram159_left.bind (run row12133Orientation.signs 32 0x21a772b621a5a1b251a2a2b1b2a1a251b7212130321021ba72b651a4b2a1a2512130321021ba54b8ba8551a4b7a1b5a1a251213054b851a4b5a13240421054b8ba85b5a1ba51ba41a8412130))).map Grid.toRows)
private def box12133_15_gram160_run0 : Option (Grid 12) := box12133_15_gram160_run0Rows.map Grid.ofRows
private theorem box12133_15_gram160_run0_eq : (box12133_15_gram159_left.bind (run row12133Orientation.signs 32 0x21a772b621a5a1b251a2a2b1b2a1a251b7212130321021ba72b651a4b2a1a2512130321021ba54b8ba8551a4b7a1b5a1a251213054b851a4b5a13240421054b8ba85b5a1ba51ba41a8412130)) = box12133_15_gram160_run0 := by decide +kernel

private def box12133_15_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram160_run0.bind (run row12133Orientation.signs 6 0x21a772b621a5a1b251a2a2b1))).map Grid.toRows)
private def box12133_15_gram160_run32 : Option (Grid 12) := box12133_15_gram160_run32Rows.map Grid.ofRows
private theorem box12133_15_gram160_run32_eq : (box12133_15_gram160_run0.bind (run row12133Orientation.signs 6 0x21a772b621a5a1b251a2a2b1)) = box12133_15_gram160_run32 := by decide +kernel

private theorem box12133_15_gram160_run : box12133_15_gram159_left.bind (run row12133Orientation.signs 38 0x21a772b621a5a1b251a2a2b1b2a1a251b7212130321021ba72b651a4b2a1a2512130321021ba54b8ba8551a4b7a1b5a1a251213054b851a4b5a13240421054b8ba85b5a1ba51ba41a8412130) = box12133_15_gram160_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0x21a772b621a5a1b251a2a2b1b2a1a251b7212130321021ba72b651a4b2a1a2512130321021ba54b8ba8551a4b7a1b5a1a251213054b851a4b5a13240421054b8ba85b5a1ba51ba41a8412130 box12133_15_gram160_run0_eq (box12133_15_gram160_run32_eq)

def box12133_15_gram160 : Tree 12 := .close 38 0x21a772b621a5a1b251a2a2b1b2a1a251b7212130321021ba72b651a4b2a1a2512130321021ba54b8ba8551a4b7a1b5a1a251213054b851a4b5a13240421054b8ba85b5a1ba51ba41a8412130
private theorem box12133_15_gram160_checked : box12133_15_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram159_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram160_run (by decide +kernel)

private def box12133_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram159_right.bind (run row12133Orientation.signs 18 0xb3212130321021bab1a4b1a2a2512130321021baba8551a4b5a1b2a1a251ba41a8412130))).map Grid.toRows)
private def box12133_15_gram161_run0 : Option (Grid 12) := box12133_15_gram161_run0Rows.map Grid.ofRows
private theorem box12133_15_gram161_run0_eq : (box12133_15_gram159_right.bind (run row12133Orientation.signs 18 0xb3212130321021bab1a4b1a2a2512130321021baba8551a4b5a1b2a1a251ba41a8412130)) = box12133_15_gram161_run0 := by decide +kernel

private theorem box12133_15_gram161_run : box12133_15_gram159_right.bind (run row12133Orientation.signs 18 0xb3212130321021bab1a4b1a2a2512130321021baba8551a4b5a1b2a1a251ba41a8412130) = box12133_15_gram161_run0 :=
  box12133_15_gram161_run0_eq

def box12133_15_gram161 : Tree 12 := .close 18 0xb3212130321021bab1a4b1a2a2512130321021baba8551a4b5a1b2a1a251ba41a8412130
private theorem box12133_15_gram161_checked : box12133_15_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram159_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram161_run (by decide +kernel)

def box12133_15_gram159 : Tree 12 := .split 36 0x3240421042a551a4213054b8b5a1324042102130ba51324042a551a454b8b5a1ba8551a454b8b5a1ba8551a45183ba41b73154b8b184b580b4985398b198ba849384b0844381a841 1 10 (63593088021571) box12133_15_gram160 box12133_15_gram161
private theorem box12133_15_gram159_checked : box12133_15_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram158_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram159_run box12133_15_gram159_left_eq box12133_15_gram159_right_eq box12133_15_gram160_checked box12133_15_gram161_checked

private def box12133_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram158_right.bind (run row12133Orientation.signs 32 0x213042b6b243ba513240421042b651a460b3b243213054b8b598519864a7b384b08474b1b7319580b5403240421064b954b8b498b198509891849084b04343814081))).map Grid.toRows)
private def box12133_15_gram162_run0 : Option (Grid 12) := box12133_15_gram162_run0Rows.map Grid.ofRows
private theorem box12133_15_gram162_run0_eq : (box12133_15_gram158_right.bind (run row12133Orientation.signs 32 0x213042b6b243ba513240421042b651a460b3b243213054b8b598519864a7b384b08474b1b7319580b5403240421064b954b8b498b198509891849084b04343814081)) = box12133_15_gram162_run0 := by decide +kernel

private def box12133_15_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram162_run0.bind (run row12133Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12133_15_gram162_run32 : Option (Grid 12) := box12133_15_gram162_run32Rows.map Grid.ofRows
private theorem box12133_15_gram162_run32_eq : (box12133_15_gram162_run0.bind (run row12133Orientation.signs 1 0x2130)) = box12133_15_gram162_run32 := by decide +kernel

private theorem box12133_15_gram162_run : box12133_15_gram158_right.bind (run row12133Orientation.signs 33 0x213042b6b243ba513240421042b651a460b3b243213054b8b598519864a7b384b08474b1b7319580b5403240421064b954b8b498b198509891849084b04343814081) = box12133_15_gram162_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x213042b6b243ba513240421042b651a460b3b243213054b8b598519864a7b384b08474b1b7319580b5403240421064b954b8b498b198509891849084b04343814081 box12133_15_gram162_run0_eq (box12133_15_gram162_run32_eq)

private def box12133_15_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram162_run32 0 0 1 10 (63593088021571) false).map Grid.toRows)
private def box12133_15_gram162_left : Option (Grid 12) := box12133_15_gram162_leftRows.map Grid.ofRows
private theorem box12133_15_gram162_left_eq : splitChild? row12133Orientation.signs box12133_15_gram162_run32 0 0 1 10 (63593088021571) false = box12133_15_gram162_left := by decide +kernel

private def box12133_15_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram162_run32 0 0 1 10 (63593088021571) true).map Grid.toRows)
private def box12133_15_gram162_right : Option (Grid 12) := box12133_15_gram162_rightRows.map Grid.ofRows
private theorem box12133_15_gram162_right_eq : splitChild? row12133Orientation.signs box12133_15_gram162_run32 0 0 1 10 (63593088021571) true = box12133_15_gram162_right := by decide +kernel

private def box12133_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram162_left.bind (run row12133Orientation.signs 17 0xb07670b3703272b1b2a1a251b7212130321021b772b6b7a1b2a1ba71ba51a251ba41))).map Grid.toRows)
private def box12133_15_gram163_run0 : Option (Grid 12) := box12133_15_gram163_run0Rows.map Grid.ofRows
private theorem box12133_15_gram163_run0_eq : (box12133_15_gram162_left.bind (run row12133Orientation.signs 17 0xb07670b3703272b1b2a1a251b7212130321021b772b6b7a1b2a1ba71ba51a251ba41)) = box12133_15_gram163_run0 := by decide +kernel

private theorem box12133_15_gram163_run : box12133_15_gram162_left.bind (run row12133Orientation.signs 17 0xb07670b3703272b1b2a1a251b7212130321021b772b6b7a1b2a1ba71ba51a251ba41) = box12133_15_gram163_run0 :=
  box12133_15_gram163_run0_eq

def box12133_15_gram163 : Tree 12 := .close 17 0xb07670b3703272b1b2a1a251b7212130321021b772b6b7a1b2a1ba71ba51a251ba41
private theorem box12133_15_gram163_checked : box12133_15_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram162_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram163_run (by decide +kernel)

private def box12133_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram162_right.bind (run row12133Orientation.signs 17 0xb3212130b120321021bab1a2b062a2b1b2a1a2512130ba8551a4ba41a84132404210))).map Grid.toRows)
private def box12133_15_gram164_run0 : Option (Grid 12) := box12133_15_gram164_run0Rows.map Grid.ofRows
private theorem box12133_15_gram164_run0_eq : (box12133_15_gram162_right.bind (run row12133Orientation.signs 17 0xb3212130b120321021bab1a2b062a2b1b2a1a2512130ba8551a4ba41a84132404210)) = box12133_15_gram164_run0 := by decide +kernel

private theorem box12133_15_gram164_run : box12133_15_gram162_right.bind (run row12133Orientation.signs 17 0xb3212130b120321021bab1a2b062a2b1b2a1a2512130ba8551a4ba41a84132404210) = box12133_15_gram164_run0 :=
  box12133_15_gram164_run0_eq

def box12133_15_gram164 : Tree 12 := .close 17 0xb3212130b120321021bab1a2b062a2b1b2a1a2512130ba8551a4ba41a84132404210
private theorem box12133_15_gram164_checked : box12133_15_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram162_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram164_run (by decide +kernel)

def box12133_15_gram162 : Tree 12 := .split 33 0x213042b6b243ba513240421042b651a460b3b243213054b8b598519864a7b384b08474b1b7319580b5403240421064b954b8b498b198509891849084b04343814081 1 10 (63593088021571) box12133_15_gram163 box12133_15_gram164
private theorem box12133_15_gram162_checked : box12133_15_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram158_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram162_run box12133_15_gram162_left_eq box12133_15_gram162_right_eq box12133_15_gram163_checked box12133_15_gram164_checked

def box12133_15_gram158 : Tree 12 := .split 7 0x9031421093849184438140818031 4 8 (85995434658944) box12133_15_gram159 box12133_15_gram162
private theorem box12133_15_gram158_checked : box12133_15_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram154_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram158_run box12133_15_gram158_left_eq box12133_15_gram158_right_eq box12133_15_gram159_checked box12133_15_gram162_checked

def box12133_15_gram154 : Tree 12 := .split 1 0x42a1 1 8 (143719492372233) box12133_15_gram155 box12133_15_gram158
private theorem box12133_15_gram154_checked : box12133_15_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram144_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram154_run box12133_15_gram154_left_eq box12133_15_gram154_right_eq box12133_15_gram155_checked box12133_15_gram158_checked

def box12133_15_gram144 : Tree 12 := .split 2 0xb4984081 1 10 (52354182665581) box12133_15_gram145 box12133_15_gram154
theorem box12133_15_gram144_checked : box12133_15_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram92_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram144_run box12133_15_gram144_left_eq box12133_15_gram144_right_eq box12133_15_gram145_checked box12133_15_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

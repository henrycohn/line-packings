module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram92_right.bind (run row12133Orientation.signs 2 0xb4984081))).map Grid.toRows)
private def box12133_14_gram140_run0 : Option (Grid 12) := box12133_14_gram140_run0Rows.map Grid.ofRows
private theorem box12133_14_gram140_run0_eq : (box12133_14_gram92_right.bind (run row12133Orientation.signs 2 0xb4984081)) = box12133_14_gram140_run0 := by decide +kernel

private theorem box12133_14_gram140_run : box12133_14_gram92_right.bind (run row12133Orientation.signs 2 0xb4984081) = box12133_14_gram140_run0 :=
  box12133_14_gram140_run0_eq

private def box12133_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram140_run0 0 0 1 10 (51347244694184) false).map Grid.toRows)
private def box12133_14_gram140_left : Option (Grid 12) := box12133_14_gram140_leftRows.map Grid.ofRows
private theorem box12133_14_gram140_left_eq : splitChild? row12133Orientation.signs box12133_14_gram140_run0 0 0 1 10 (51347244694184) false = box12133_14_gram140_left := by decide +kernel

private def box12133_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram140_run0 0 0 1 10 (51347244694184) true).map Grid.toRows)
private def box12133_14_gram140_right : Option (Grid 12) := box12133_14_gram140_rightRows.map Grid.ofRows
private theorem box12133_14_gram140_right_eq : splitChild? row12133Orientation.signs box12133_14_gram140_run0 0 0 1 10 (51347244694184) true = box12133_14_gram140_right := by decide +kernel

private def box12133_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram140_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_14_gram141_run0 : Option (Grid 12) := box12133_14_gram141_run0Rows.map Grid.ofRows
private theorem box12133_14_gram141_run0_eq : (box12133_14_gram140_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_14_gram141_run0 := by decide +kernel

private theorem box12133_14_gram141_run : box12133_14_gram140_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_14_gram141_run0 :=
  box12133_14_gram141_run0_eq

private def box12133_14_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram141_run0 0 0 1 8 (143099958150569) false).map Grid.toRows)
private def box12133_14_gram141_left : Option (Grid 12) := box12133_14_gram141_leftRows.map Grid.ofRows
private theorem box12133_14_gram141_left_eq : splitChild? row12133Orientation.signs box12133_14_gram141_run0 0 0 1 8 (143099958150569) false = box12133_14_gram141_left := by decide +kernel

private def box12133_14_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram141_run0 0 0 1 8 (143099958150569) true).map Grid.toRows)
private def box12133_14_gram141_right : Option (Grid 12) := box12133_14_gram141_rightRows.map Grid.ofRows
private theorem box12133_14_gram141_right_eq : splitChild? row12133Orientation.signs box12133_14_gram141_run0 0 0 1 8 (143099958150569) true = box12133_14_gram141_right := by decide +kernel

private def box12133_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram141_left.bind (run row12133Orientation.signs 30 0x40b8b07670b360a2b7212130321021b772b6a2b1b7a1b2a1ba712130a210ba84ba41a041b731a85032404210b1989184b0844381a0814081a8418031))).map Grid.toRows)
private def box12133_14_gram142_run0 : Option (Grid 12) := box12133_14_gram142_run0Rows.map Grid.ofRows
private theorem box12133_14_gram142_run0_eq : (box12133_14_gram141_left.bind (run row12133Orientation.signs 30 0x40b8b07670b360a2b7212130321021b772b6a2b1b7a1b2a1ba712130a210ba84ba41a041b731a85032404210b1989184b0844381a0814081a8418031)) = box12133_14_gram142_run0 := by decide +kernel

private theorem box12133_14_gram142_run : box12133_14_gram141_left.bind (run row12133Orientation.signs 30 0x40b8b07670b360a2b7212130321021b772b6a2b1b7a1b2a1ba712130a210ba84ba41a041b731a85032404210b1989184b0844381a0814081a8418031) = box12133_14_gram142_run0 :=
  box12133_14_gram142_run0_eq

def box12133_14_gram142 : Tree 12 := .close 30 0x40b8b07670b360a2b7212130321021b772b6a2b1b7a1b2a1ba712130a210ba84ba41a041b731a85032404210b1989184b0844381a0814081a8418031
private theorem box12133_14_gram142_checked : box12133_14_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram141_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram142_run (by decide +kernel)

private def box12133_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram141_right.bind (run row12133Orientation.signs 3 0x421040818031))).map Grid.toRows)
private def box12133_14_gram143_run0 : Option (Grid 12) := box12133_14_gram143_run0Rows.map Grid.ofRows
private theorem box12133_14_gram143_run0_eq : (box12133_14_gram141_right.bind (run row12133Orientation.signs 3 0x421040818031)) = box12133_14_gram143_run0 := by decide +kernel

private theorem box12133_14_gram143_run : box12133_14_gram141_right.bind (run row12133Orientation.signs 3 0x421040818031) = box12133_14_gram143_run0 :=
  box12133_14_gram143_run0_eq

private def box12133_14_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram143_run0 0 0 4 8 (85122668211204) false).map Grid.toRows)
private def box12133_14_gram143_left : Option (Grid 12) := box12133_14_gram143_leftRows.map Grid.ofRows
private theorem box12133_14_gram143_left_eq : splitChild? row12133Orientation.signs box12133_14_gram143_run0 0 0 4 8 (85122668211204) false = box12133_14_gram143_left := by decide +kernel

private def box12133_14_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram143_run0 0 0 4 8 (85122668211204) true).map Grid.toRows)
private def box12133_14_gram143_right : Option (Grid 12) := box12133_14_gram143_rightRows.map Grid.ofRows
private theorem box12133_14_gram143_right_eq : splitChild? row12133Orientation.signs box12133_14_gram143_run0 0 0 4 8 (85122668211204) true = box12133_14_gram143_right := by decide +kernel

private def box12133_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram143_left.bind (run row12133Orientation.signs 32 0xb243324042102130324042102130324042102130324042102130324042105183ba71ba41b731538021305098b384b18490313240b4985398b198ba84938491844381))).map Grid.toRows)
private def box12133_14_gram144_run0 : Option (Grid 12) := box12133_14_gram144_run0Rows.map Grid.ofRows
private theorem box12133_14_gram144_run0_eq : (box12133_14_gram143_left.bind (run row12133Orientation.signs 32 0xb243324042102130324042102130324042102130324042102130324042105183ba71ba41b731538021305098b384b18490313240b4985398b198ba84938491844381)) = box12133_14_gram144_run0 := by decide +kernel

private def box12133_14_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram144_run0.bind (run row12133Orientation.signs 1 0xb243))).map Grid.toRows)
private def box12133_14_gram144_run32 : Option (Grid 12) := box12133_14_gram144_run32Rows.map Grid.ofRows
private theorem box12133_14_gram144_run32_eq : (box12133_14_gram144_run0.bind (run row12133Orientation.signs 1 0xb243)) = box12133_14_gram144_run32 := by decide +kernel

private theorem box12133_14_gram144_run : box12133_14_gram143_left.bind (run row12133Orientation.signs 33 0xb243324042102130324042102130324042102130324042102130324042105183ba71ba41b731538021305098b384b18490313240b4985398b198ba84938491844381) = box12133_14_gram144_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb243324042102130324042102130324042102130324042102130324042105183ba71ba41b731538021305098b384b18490313240b4985398b198ba84938491844381 box12133_14_gram144_run0_eq (box12133_14_gram144_run32_eq)

private def box12133_14_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram144_run32 0 0 1 10 (40062803476447) false).map Grid.toRows)
private def box12133_14_gram144_left : Option (Grid 12) := box12133_14_gram144_leftRows.map Grid.ofRows
private theorem box12133_14_gram144_left_eq : splitChild? row12133Orientation.signs box12133_14_gram144_run32 0 0 1 10 (40062803476447) false = box12133_14_gram144_left := by decide +kernel

private def box12133_14_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram144_run32 0 0 1 10 (40062803476447) true).map Grid.toRows)
private def box12133_14_gram144_right : Option (Grid 12) := box12133_14_gram144_rightRows.map Grid.ofRows
private theorem box12133_14_gram144_right_eq : splitChild? row12133Orientation.signs box12133_14_gram144_run32 0 0 1 10 (40062803476447) true = box12133_14_gram144_right := by decide +kernel

private def box12133_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram144_left.bind (run row12133Orientation.signs 13 0xb076b084607272b6708387a1a871b27172b687b1b7a1ba41a841))).map Grid.toRows)
private def box12133_14_gram145_run0 : Option (Grid 12) := box12133_14_gram145_run0Rows.map Grid.ofRows
private theorem box12133_14_gram145_run0_eq : (box12133_14_gram144_left.bind (run row12133Orientation.signs 13 0xb076b084607272b6708387a1a871b27172b687b1b7a1ba41a841)) = box12133_14_gram145_run0 := by decide +kernel

private theorem box12133_14_gram145_run : box12133_14_gram144_left.bind (run row12133Orientation.signs 13 0xb076b084607272b6708387a1a871b27172b687b1b7a1ba41a841) = box12133_14_gram145_run0 :=
  box12133_14_gram145_run0_eq

def box12133_14_gram145 : Tree 12 := .close 13 0xb076b084607272b6708387a1a871b27172b687b1b7a1ba41a841
private theorem box12133_14_gram145_checked : box12133_14_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram144_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram145_run (by decide +kernel)

private def box12133_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram144_right.bind (run row12133Orientation.signs 32 0xb3212130321021b32140321021b772b642b3b271b7212130321021b772b6b2712130321021b772b6b271213072b6b2713240421072b6b271213072b6b243b7a132404210ba85b5a1a8412130))).map Grid.toRows)
private def box12133_14_gram146_run0 : Option (Grid 12) := box12133_14_gram146_run0Rows.map Grid.ofRows
private theorem box12133_14_gram146_run0_eq : (box12133_14_gram144_right.bind (run row12133Orientation.signs 32 0xb3212130321021b32140321021b772b642b3b271b7212130321021b772b6b2712130321021b772b6b271213072b6b2713240421072b6b271213072b6b243b7a132404210ba85b5a1a8412130)) = box12133_14_gram146_run0 := by decide +kernel

private def box12133_14_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram146_run0.bind (run row12133Orientation.signs 6 0xb3212130321021b321403210))).map Grid.toRows)
private def box12133_14_gram146_run32 : Option (Grid 12) := box12133_14_gram146_run32Rows.map Grid.ofRows
private theorem box12133_14_gram146_run32_eq : (box12133_14_gram146_run0.bind (run row12133Orientation.signs 6 0xb3212130321021b321403210)) = box12133_14_gram146_run32 := by decide +kernel

private theorem box12133_14_gram146_run : box12133_14_gram144_right.bind (run row12133Orientation.signs 38 0xb3212130321021b32140321021b772b642b3b271b7212130321021b772b6b2712130321021b772b6b271213072b6b2713240421072b6b271213072b6b243b7a132404210ba85b5a1a8412130) = box12133_14_gram146_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb3212130321021b32140321021b772b642b3b271b7212130321021b772b6b2712130321021b772b6b271213072b6b2713240421072b6b271213072b6b243b7a132404210ba85b5a1a8412130 box12133_14_gram146_run0_eq (box12133_14_gram146_run32_eq)

def box12133_14_gram146 : Tree 12 := .close 38 0xb3212130321021b32140321021b772b642b3b271b7212130321021b772b6b2712130321021b772b6b271213072b6b2713240421072b6b271213072b6b243b7a132404210ba85b5a1a8412130
private theorem box12133_14_gram146_checked : box12133_14_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram144_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram146_run (by decide +kernel)

def box12133_14_gram144 : Tree 12 := .split 33 0xb243324042102130324042102130324042102130324042102130324042105183ba71ba41b731538021305098b384b18490313240b4985398b198ba84938491844381 1 10 (40062803476447) box12133_14_gram145 box12133_14_gram146
private theorem box12133_14_gram144_checked : box12133_14_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram143_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram144_run box12133_14_gram144_left_eq box12133_14_gram144_right_eq box12133_14_gram145_checked box12133_14_gram146_checked

private def box12133_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram143_right.bind (run row12133Orientation.signs 32 0x40b8b076708360a2a2b187a1ba71a871b7212130a210321021b772b687b4b243b04374b1b7a1ba41a041b73132404210b498b198ba84b384918443814081a841))).map Grid.toRows)
private def box12133_14_gram147_run0 : Option (Grid 12) := box12133_14_gram147_run0Rows.map Grid.ofRows
private theorem box12133_14_gram147_run0_eq : (box12133_14_gram143_right.bind (run row12133Orientation.signs 32 0x40b8b076708360a2a2b187a1ba71a871b7212130a210321021b772b687b4b243b04374b1b7a1ba41a041b73132404210b498b198ba84b384918443814081a841)) = box12133_14_gram147_run0 := by decide +kernel

private theorem box12133_14_gram147_run : box12133_14_gram143_right.bind (run row12133Orientation.signs 32 0x40b8b076708360a2a2b187a1ba71a871b7212130a210321021b772b687b4b243b04374b1b7a1ba41a041b73132404210b498b198ba84b384918443814081a841) = box12133_14_gram147_run0 :=
  box12133_14_gram147_run0_eq

def box12133_14_gram147 : Tree 12 := .close 32 0x40b8b076708360a2a2b187a1ba71a871b7212130a210321021b772b687b4b243b04374b1b7a1ba41a041b73132404210b498b198ba84b384918443814081a841
private theorem box12133_14_gram147_checked : box12133_14_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram143_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram147_run (by decide +kernel)

def box12133_14_gram143 : Tree 12 := .split 3 0x421040818031 4 8 (85122668211204) box12133_14_gram144 box12133_14_gram147
private theorem box12133_14_gram143_checked : box12133_14_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram141_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram143_run box12133_14_gram143_left_eq box12133_14_gram143_right_eq box12133_14_gram144_checked box12133_14_gram147_checked

def box12133_14_gram141 : Tree 12 := .split 2 0x42a1a041 1 8 (143099958150569) box12133_14_gram142 box12133_14_gram143
private theorem box12133_14_gram141_checked : box12133_14_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram140_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram141_run box12133_14_gram141_left_eq box12133_14_gram141_right_eq box12133_14_gram142_checked box12133_14_gram143_checked

private def box12133_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram140_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_14_gram148_run0 : Option (Grid 12) := box12133_14_gram148_run0Rows.map Grid.ofRows
private theorem box12133_14_gram148_run0_eq : (box12133_14_gram140_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_14_gram148_run0 := by decide +kernel

private theorem box12133_14_gram148_run : box12133_14_gram140_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_14_gram148_run0 :=
  box12133_14_gram148_run0_eq

private def box12133_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram148_run0 0 0 1 8 (143099958150569) false).map Grid.toRows)
private def box12133_14_gram148_left : Option (Grid 12) := box12133_14_gram148_leftRows.map Grid.ofRows
private theorem box12133_14_gram148_left_eq : splitChild? row12133Orientation.signs box12133_14_gram148_run0 0 0 1 8 (143099958150569) false = box12133_14_gram148_left := by decide +kernel

private def box12133_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram148_run0 0 0 1 8 (143099958150569) true).map Grid.toRows)
private def box12133_14_gram148_right : Option (Grid 12) := box12133_14_gram148_rightRows.map Grid.ofRows
private theorem box12133_14_gram148_right_eq : splitChild? row12133Orientation.signs box12133_14_gram148_run0 0 0 1 8 (143099958150569) true = box12133_14_gram148_right := by decide +kernel

private def box12133_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram148_left.bind (run row12133Orientation.signs 12 0x3240421042a12130b5803240421090b4b084438140818031))).map Grid.toRows)
private def box12133_14_gram149_run0 : Option (Grid 12) := box12133_14_gram149_run0Rows.map Grid.ofRows
private theorem box12133_14_gram149_run0_eq : (box12133_14_gram148_left.bind (run row12133Orientation.signs 12 0x3240421042a12130b5803240421090b4b084438140818031)) = box12133_14_gram149_run0 := by decide +kernel

private theorem box12133_14_gram149_run : box12133_14_gram148_left.bind (run row12133Orientation.signs 12 0x3240421042a12130b5803240421090b4b084438140818031) = box12133_14_gram149_run0 :=
  box12133_14_gram149_run0_eq

private def box12133_14_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram149_run0 0 0 4 8 (85122668211204) false).map Grid.toRows)
private def box12133_14_gram149_left : Option (Grid 12) := box12133_14_gram149_leftRows.map Grid.ofRows
private theorem box12133_14_gram149_left_eq : splitChild? row12133Orientation.signs box12133_14_gram149_run0 0 0 4 8 (85122668211204) false = box12133_14_gram149_left := by decide +kernel

private def box12133_14_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram149_run0 0 0 4 8 (85122668211204) true).map Grid.toRows)
private def box12133_14_gram149_right : Option (Grid 12) := box12133_14_gram149_rightRows.map Grid.ofRows
private theorem box12133_14_gram149_right_eq : splitChild? row12133Orientation.signs box12133_14_gram149_run0 0 0 4 8 (85122668211204) true = box12133_14_gram149_right := by decide +kernel

private def box12133_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram149_left.bind (run row12133Orientation.signs 32 0x10b3b062b132603232b1b2313240214021304320321042b882a542a521a5829551a4b384b184a2b1ba71b731923195809280324054b8b498b1985198ba85ba849384b18491849084b2434381a8412130))).map Grid.toRows)
private def box12133_14_gram150_run0 : Option (Grid 12) := box12133_14_gram150_run0Rows.map Grid.ofRows
private theorem box12133_14_gram150_run0_eq : (box12133_14_gram149_left.bind (run row12133Orientation.signs 32 0x10b3b062b132603232b1b2313240214021304320321042b882a542a521a5829551a4b384b184a2b1ba71b731923195809280324054b8b498b1985198ba85ba849384b18491849084b2434381a8412130)) = box12133_14_gram150_run0 := by decide +kernel

private def box12133_14_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram150_run0.bind (run row12133Orientation.signs 8 0x10b3b062b132603232b1b23132402140))).map Grid.toRows)
private def box12133_14_gram150_run32 : Option (Grid 12) := box12133_14_gram150_run32Rows.map Grid.ofRows
private theorem box12133_14_gram150_run32_eq : (box12133_14_gram150_run0.bind (run row12133Orientation.signs 8 0x10b3b062b132603232b1b23132402140)) = box12133_14_gram150_run32 := by decide +kernel

private theorem box12133_14_gram150_run : box12133_14_gram149_left.bind (run row12133Orientation.signs 40 0x10b3b062b132603232b1b2313240214021304320321042b882a542a521a5829551a4b384b184a2b1ba71b731923195809280324054b8b498b1985198ba85ba849384b18491849084b2434381a8412130) = box12133_14_gram150_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0x10b3b062b132603232b1b2313240214021304320321042b882a542a521a5829551a4b384b184a2b1ba71b731923195809280324054b8b498b1985198ba85ba849384b18491849084b2434381a8412130 box12133_14_gram150_run0_eq (box12133_14_gram150_run32_eq)

def box12133_14_gram150 : Tree 12 := .close 40 0x10b3b062b132603232b1b2313240214021304320321042b882a542a521a5829551a4b384b184a2b1ba71b731923195809280324054b8b498b1985198ba85ba849384b18491849084b2434381a8412130
private theorem box12133_14_gram150_checked : box12133_14_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram149_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram150_run (by decide +kernel)

private def box12133_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram149_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba71ba41b731b198ba8491842130))).map Grid.toRows)
private def box12133_14_gram151_run0 : Option (Grid 12) := box12133_14_gram151_run0Rows.map Grid.ofRows
private theorem box12133_14_gram151_run0_eq : (box12133_14_gram149_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba71ba41b731b198ba8491842130)) = box12133_14_gram151_run0 := by decide +kernel

private theorem box12133_14_gram151_run : box12133_14_gram149_right.bind (run row12133Orientation.signs 11 0xa072a2b172b1b2a1ba71ba41b731b198ba8491842130) = box12133_14_gram151_run0 :=
  box12133_14_gram151_run0_eq

def box12133_14_gram151 : Tree 12 := .close 11 0xa072a2b172b1b2a1ba71ba41b731b198ba8491842130
private theorem box12133_14_gram151_checked : box12133_14_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram149_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram151_run (by decide +kernel)

def box12133_14_gram149 : Tree 12 := .split 12 0x3240421042a12130b5803240421090b4b084438140818031 4 8 (85122668211204) box12133_14_gram150 box12133_14_gram151
private theorem box12133_14_gram149_checked : box12133_14_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram148_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram149_run box12133_14_gram149_left_eq box12133_14_gram149_right_eq box12133_14_gram150_checked box12133_14_gram151_checked

private def box12133_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram148_right.bind (run row12133Orientation.signs 5 0x90839384438140818031))).map Grid.toRows)
private def box12133_14_gram152_run0 : Option (Grid 12) := box12133_14_gram152_run0Rows.map Grid.ofRows
private theorem box12133_14_gram152_run0_eq : (box12133_14_gram148_right.bind (run row12133Orientation.signs 5 0x90839384438140818031)) = box12133_14_gram152_run0 := by decide +kernel

private theorem box12133_14_gram152_run : box12133_14_gram148_right.bind (run row12133Orientation.signs 5 0x90839384438140818031) = box12133_14_gram152_run0 :=
  box12133_14_gram152_run0_eq

private def box12133_14_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram152_run0 0 0 4 8 (85122668211204) false).map Grid.toRows)
private def box12133_14_gram152_left : Option (Grid 12) := box12133_14_gram152_leftRows.map Grid.ofRows
private theorem box12133_14_gram152_left_eq : splitChild? row12133Orientation.signs box12133_14_gram152_run0 0 0 4 8 (85122668211204) false = box12133_14_gram152_left := by decide +kernel

private def box12133_14_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram152_run0 0 0 4 8 (85122668211204) true).map Grid.toRows)
private def box12133_14_gram152_right : Option (Grid 12) := box12133_14_gram152_rightRows.map Grid.ofRows
private theorem box12133_14_gram152_right_eq : splitChild? row12133Orientation.signs box12133_14_gram152_run0 0 0 4 8 (85122668211204) true = box12133_14_gram152_right := by decide +kernel

private def box12133_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram152_left.bind (run row12133Orientation.signs 32 0x54b8b5a13240421051a4213054b8b5a1ba513240421042a551a454b8b5a1ba5151a454b8b5a1ba8551a45183ba41b58054b8b384b184b084b580b4985398b198ba849384b0844381a841))).map Grid.toRows)
private def box12133_14_gram153_run0 : Option (Grid 12) := box12133_14_gram153_run0Rows.map Grid.ofRows
private theorem box12133_14_gram153_run0_eq : (box12133_14_gram152_left.bind (run row12133Orientation.signs 32 0x54b8b5a13240421051a4213054b8b5a1ba513240421042a551a454b8b5a1ba5151a454b8b5a1ba8551a45183ba41b58054b8b384b184b084b580b4985398b198ba849384b0844381a841)) = box12133_14_gram153_run0 := by decide +kernel

private def box12133_14_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram153_run0.bind (run row12133Orientation.signs 5 0x54b8b5a13240421051a4))).map Grid.toRows)
private def box12133_14_gram153_run32 : Option (Grid 12) := box12133_14_gram153_run32Rows.map Grid.ofRows
private theorem box12133_14_gram153_run32_eq : (box12133_14_gram153_run0.bind (run row12133Orientation.signs 5 0x54b8b5a13240421051a4)) = box12133_14_gram153_run32 := by decide +kernel

private theorem box12133_14_gram153_run : box12133_14_gram152_left.bind (run row12133Orientation.signs 37 0x54b8b5a13240421051a4213054b8b5a1ba513240421042a551a454b8b5a1ba5151a454b8b5a1ba8551a45183ba41b58054b8b384b184b084b580b4985398b198ba849384b0844381a841) = box12133_14_gram153_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0x54b8b5a13240421051a4213054b8b5a1ba513240421042a551a454b8b5a1ba5151a454b8b5a1ba8551a45183ba41b58054b8b384b184b084b580b4985398b198ba849384b0844381a841 box12133_14_gram153_run0_eq (box12133_14_gram153_run32_eq)

private def box12133_14_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram153_run32 0 0 1 10 (62631685911921) false).map Grid.toRows)
private def box12133_14_gram153_left : Option (Grid 12) := box12133_14_gram153_leftRows.map Grid.ofRows
private theorem box12133_14_gram153_left_eq : splitChild? row12133Orientation.signs box12133_14_gram153_run32 0 0 1 10 (62631685911921) false = box12133_14_gram153_left := by decide +kernel

private def box12133_14_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram153_run32 0 0 1 10 (62631685911921) true).map Grid.toRows)
private def box12133_14_gram153_right : Option (Grid 12) := box12133_14_gram153_rightRows.map Grid.ofRows
private theorem box12133_14_gram153_right_eq : splitChild? row12133Orientation.signs box12133_14_gram153_run32 0 0 1 10 (62631685911921) true = box12133_14_gram153_right := by decide +kernel

private def box12133_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram153_left.bind (run row12133Orientation.signs 19 0xb3212130321021a551a4b1a2a2b1b2a1a2512130321021ba54b8ba85b5a1a251ba41a8412130))).map Grid.toRows)
private def box12133_14_gram154_run0 : Option (Grid 12) := box12133_14_gram154_run0Rows.map Grid.ofRows
private theorem box12133_14_gram154_run0_eq : (box12133_14_gram153_left.bind (run row12133Orientation.signs 19 0xb3212130321021a551a4b1a2a2b1b2a1a2512130321021ba54b8ba85b5a1a251ba41a8412130)) = box12133_14_gram154_run0 := by decide +kernel

private theorem box12133_14_gram154_run : box12133_14_gram153_left.bind (run row12133Orientation.signs 19 0xb3212130321021a551a4b1a2a2b1b2a1a2512130321021ba54b8ba85b5a1a251ba41a8412130) = box12133_14_gram154_run0 :=
  box12133_14_gram154_run0_eq

def box12133_14_gram154 : Tree 12 := .close 19 0xb3212130321021a551a4b1a2a2b1b2a1a2512130321021ba54b8ba85b5a1a251ba41a8412130
private theorem box12133_14_gram154_checked : box12133_14_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram153_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram154_run (by decide +kernel)

private def box12133_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram153_right.bind (run row12133Orientation.signs 13 0xa2b1a2512130321021baba8551a4b5a1b2a1a251ba41a8412130))).map Grid.toRows)
private def box12133_14_gram155_run0 : Option (Grid 12) := box12133_14_gram155_run0Rows.map Grid.ofRows
private theorem box12133_14_gram155_run0_eq : (box12133_14_gram153_right.bind (run row12133Orientation.signs 13 0xa2b1a2512130321021baba8551a4b5a1b2a1a251ba41a8412130)) = box12133_14_gram155_run0 := by decide +kernel

private theorem box12133_14_gram155_run : box12133_14_gram153_right.bind (run row12133Orientation.signs 13 0xa2b1a2512130321021baba8551a4b5a1b2a1a251ba41a8412130) = box12133_14_gram155_run0 :=
  box12133_14_gram155_run0_eq

def box12133_14_gram155 : Tree 12 := .close 13 0xa2b1a2512130321021baba8551a4b5a1b2a1a251ba41a8412130
private theorem box12133_14_gram155_checked : box12133_14_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram153_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram155_run (by decide +kernel)

def box12133_14_gram153 : Tree 12 := .split 37 0x54b8b5a13240421051a4213054b8b5a1ba513240421042a551a454b8b5a1ba5151a454b8b5a1ba8551a45183ba41b58054b8b384b184b084b580b4985398b198ba849384b0844381a841 1 10 (62631685911921) box12133_14_gram154 box12133_14_gram155
private theorem box12133_14_gram153_checked : box12133_14_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram152_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram153_run box12133_14_gram153_left_eq box12133_14_gram153_right_eq box12133_14_gram154_checked box12133_14_gram155_checked

private def box12133_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram152_right.bind (run row12133Orientation.signs 32 0x40b8b0626032b23132102140213042b33240421042a5a2b12130ba513240421042b651a4b243213054b8b598519864a7b38474b1ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081))).map Grid.toRows)
private def box12133_14_gram156_run0 : Option (Grid 12) := box12133_14_gram156_run0Rows.map Grid.ofRows
private theorem box12133_14_gram156_run0_eq : (box12133_14_gram152_right.bind (run row12133Orientation.signs 32 0x40b8b0626032b23132102140213042b33240421042a5a2b12130ba513240421042b651a4b243213054b8b598519864a7b38474b1ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081)) = box12133_14_gram156_run0 := by decide +kernel

private def box12133_14_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram156_run0.bind (run row12133Orientation.signs 11 0x40b8b0626032b23132102140213042b33240421042a5))).map Grid.toRows)
private def box12133_14_gram156_run32 : Option (Grid 12) := box12133_14_gram156_run32Rows.map Grid.ofRows
private theorem box12133_14_gram156_run32_eq : (box12133_14_gram156_run0.bind (run row12133Orientation.signs 11 0x40b8b0626032b23132102140213042b33240421042a5)) = box12133_14_gram156_run32 := by decide +kernel

private theorem box12133_14_gram156_run : box12133_14_gram152_right.bind (run row12133Orientation.signs 43 0x40b8b0626032b23132102140213042b33240421042a5a2b12130ba513240421042b651a4b243213054b8b598519864a7b38474b1ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081) = box12133_14_gram156_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0x40b8b0626032b23132102140213042b33240421042a5a2b12130ba513240421042b651a4b243213054b8b598519864a7b38474b1ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081 box12133_14_gram156_run0_eq (box12133_14_gram156_run32_eq)

def box12133_14_gram156 : Tree 12 := .close 43 0x40b8b0626032b23132102140213042b33240421042a5a2b12130ba513240421042b651a4b243213054b8b598519864a7b38474b1ba41b7319580b5403240421064b954b8b498b1985098ba8491849084b04343814081
private theorem box12133_14_gram156_checked : box12133_14_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram152_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram156_run (by decide +kernel)

def box12133_14_gram152 : Tree 12 := .split 5 0x90839384438140818031 4 8 (85122668211204) box12133_14_gram153 box12133_14_gram156
private theorem box12133_14_gram152_checked : box12133_14_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram148_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram152_run box12133_14_gram152_left_eq box12133_14_gram152_right_eq box12133_14_gram153_checked box12133_14_gram156_checked

def box12133_14_gram148 : Tree 12 := .split 1 0x42a1 1 8 (143099958150569) box12133_14_gram149 box12133_14_gram152
private theorem box12133_14_gram148_checked : box12133_14_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram140_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram148_run box12133_14_gram148_left_eq box12133_14_gram148_right_eq box12133_14_gram149_checked box12133_14_gram152_checked

def box12133_14_gram140 : Tree 12 := .split 2 0xb4984081 1 10 (51347244694184) box12133_14_gram141 box12133_14_gram148
theorem box12133_14_gram140_checked : box12133_14_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram140_run box12133_14_gram140_left_eq box12133_14_gram140_right_eq box12133_14_gram141_checked box12133_14_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

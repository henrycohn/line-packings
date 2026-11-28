module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_14_gram140_run : box12112_14_gram139_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram139_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram139_left

private def box12112_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram139_left 0 0 2 3 (47725595521405) false).map Grid.toRows)
private def box12112_14_gram140_left : Option (Grid 12) := box12112_14_gram140_leftRows.map Grid.ofRows
private theorem box12112_14_gram140_left_eq : splitChild? row12112Orientation.signs box12112_14_gram139_left 0 0 2 3 (47725595521405) false = box12112_14_gram140_left := by decide +kernel

private def box12112_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram139_left 0 0 2 3 (47725595521405) true).map Grid.toRows)
private def box12112_14_gram140_right : Option (Grid 12) := box12112_14_gram140_rightRows.map Grid.ofRows
private theorem box12112_14_gram140_right_eq : splitChild? row12112Orientation.signs box12112_14_gram139_left 0 0 2 3 (47725595521405) true = box12112_14_gram140_right := by decide +kernel

private def box12112_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram140_left.bind (run row12112Orientation.signs 3 0x763272832130))).map Grid.toRows)
private def box12112_14_gram141_run0 : Option (Grid 12) := box12112_14_gram141_run0Rows.map Grid.ofRows
private theorem box12112_14_gram141_run0_eq : (box12112_14_gram140_left.bind (run row12112Orientation.signs 3 0x763272832130)) = box12112_14_gram141_run0 := by decide +kernel

private theorem box12112_14_gram141_run : box12112_14_gram140_left.bind (run row12112Orientation.signs 3 0x763272832130) = box12112_14_gram141_run0 :=
  box12112_14_gram141_run0_eq

private def box12112_14_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram141_run0 0 0 3 6 (-8825760515265) false).map Grid.toRows)
private def box12112_14_gram141_left : Option (Grid 12) := box12112_14_gram141_leftRows.map Grid.ofRows
private theorem box12112_14_gram141_left_eq : splitChild? row12112Orientation.signs box12112_14_gram141_run0 0 0 3 6 (-8825760515265) false = box12112_14_gram141_left := by decide +kernel

private def box12112_14_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram141_run0 0 0 3 6 (-8825760515265) true).map Grid.toRows)
private def box12112_14_gram141_right : Option (Grid 12) := box12112_14_gram141_rightRows.map Grid.ofRows
private theorem box12112_14_gram141_right_eq : splitChild? row12112Orientation.signs box12112_14_gram141_run0 0 0 3 6 (-8825760515265) true = box12112_14_gram141_right := by decide +kernel

private def box12112_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram141_left.bind (run row12112Orientation.signs 7 0x8673756351635162763265326132))).map Grid.toRows)
private def box12112_14_gram142_run0 : Option (Grid 12) := box12112_14_gram142_run0Rows.map Grid.ofRows
private theorem box12112_14_gram142_run0_eq : (box12112_14_gram141_left.bind (run row12112Orientation.signs 7 0x8673756351635162763265326132)) = box12112_14_gram142_run0 := by decide +kernel

private theorem box12112_14_gram142_run : box12112_14_gram141_left.bind (run row12112Orientation.signs 7 0x8673756351635162763265326132) = box12112_14_gram142_run0 :=
  box12112_14_gram142_run0_eq

private def box12112_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram142_run0 0 0 2 8 (-183382146069543) false).map Grid.toRows)
private def box12112_14_gram142_left : Option (Grid 12) := box12112_14_gram142_leftRows.map Grid.ofRows
private theorem box12112_14_gram142_left_eq : splitChild? row12112Orientation.signs box12112_14_gram142_run0 0 0 2 8 (-183382146069543) false = box12112_14_gram142_left := by decide +kernel

private def box12112_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram142_run0 0 0 2 8 (-183382146069543) true).map Grid.toRows)
private def box12112_14_gram142_right : Option (Grid 12) := box12112_14_gram142_rightRows.map Grid.ofRows
private theorem box12112_14_gram142_right_eq : splitChild? row12112Orientation.signs box12112_14_gram142_run0 0 0 2 8 (-183382146069543) true = box12112_14_gram142_right := by decide +kernel

private def box12112_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram142_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_14_gram143_run0 : Option (Grid 12) := box12112_14_gram143_run0Rows.map Grid.ofRows
private theorem box12112_14_gram143_run0_eq : (box12112_14_gram142_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_14_gram143_run0 := by decide +kernel

private theorem box12112_14_gram143_run : box12112_14_gram142_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_14_gram143_run0 :=
  box12112_14_gram143_run0_eq

def box12112_14_gram143 : Tree 12 := .close 1 0x8120
private theorem box12112_14_gram143_checked : box12112_14_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram142_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram143_run (by decide +kernel)

private def box12112_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram142_right.bind (run row12112Orientation.signs 2 0x7285a285))).map Grid.toRows)
private def box12112_14_gram144_run0 : Option (Grid 12) := box12112_14_gram144_run0Rows.map Grid.ofRows
private theorem box12112_14_gram144_run0_eq : (box12112_14_gram142_right.bind (run row12112Orientation.signs 2 0x7285a285)) = box12112_14_gram144_run0 := by decide +kernel

private theorem box12112_14_gram144_run : box12112_14_gram142_right.bind (run row12112Orientation.signs 2 0x7285a285) = box12112_14_gram144_run0 :=
  box12112_14_gram144_run0_eq

private def box12112_14_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram144_run0 0 0 2 3 (34436098497092) false).map Grid.toRows)
private def box12112_14_gram144_left : Option (Grid 12) := box12112_14_gram144_leftRows.map Grid.ofRows
private theorem box12112_14_gram144_left_eq : splitChild? row12112Orientation.signs box12112_14_gram144_run0 0 0 2 3 (34436098497092) false = box12112_14_gram144_left := by decide +kernel

private def box12112_14_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram144_run0 0 0 2 3 (34436098497092) true).map Grid.toRows)
private def box12112_14_gram144_right : Option (Grid 12) := box12112_14_gram144_rightRows.map Grid.ofRows
private theorem box12112_14_gram144_right_eq : splitChild? row12112Orientation.signs box12112_14_gram144_run0 0 0 2 3 (34436098497092) true = box12112_14_gram144_right := by decide +kernel

private def box12112_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram144_left.bind (run row12112Orientation.signs 8 0x71327285753292717283863251322130))).map Grid.toRows)
private def box12112_14_gram145_run0 : Option (Grid 12) := box12112_14_gram145_run0Rows.map Grid.ofRows
private theorem box12112_14_gram145_run0_eq : (box12112_14_gram144_left.bind (run row12112Orientation.signs 8 0x71327285753292717283863251322130)) = box12112_14_gram145_run0 := by decide +kernel

private theorem box12112_14_gram145_run : box12112_14_gram144_left.bind (run row12112Orientation.signs 8 0x71327285753292717283863251322130) = box12112_14_gram145_run0 :=
  box12112_14_gram145_run0_eq

private def box12112_14_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram145_run0 0 0 3 6 (-20791561235030) false).map Grid.toRows)
private def box12112_14_gram145_left : Option (Grid 12) := box12112_14_gram145_leftRows.map Grid.ofRows
private theorem box12112_14_gram145_left_eq : splitChild? row12112Orientation.signs box12112_14_gram145_run0 0 0 3 6 (-20791561235030) false = box12112_14_gram145_left := by decide +kernel

private def box12112_14_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram145_run0 0 0 3 6 (-20791561235030) true).map Grid.toRows)
private def box12112_14_gram145_right : Option (Grid 12) := box12112_14_gram145_rightRows.map Grid.ofRows
private theorem box12112_14_gram145_right_eq : splitChild? row12112Orientation.signs box12112_14_gram145_run0 0 0 3 6 (-20791561235030) true = box12112_14_gram145_right := by decide +kernel

private def box12112_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram145_left.bind (run row12112Orientation.signs 6 0x936250628632653261326032))).map Grid.toRows)
private def box12112_14_gram146_run0 : Option (Grid 12) := box12112_14_gram146_run0Rows.map Grid.ofRows
private theorem box12112_14_gram146_run0_eq : (box12112_14_gram145_left.bind (run row12112Orientation.signs 6 0x936250628632653261326032)) = box12112_14_gram146_run0 := by decide +kernel

private theorem box12112_14_gram146_run : box12112_14_gram145_left.bind (run row12112Orientation.signs 6 0x936250628632653261326032) = box12112_14_gram146_run0 :=
  box12112_14_gram146_run0_eq

private def box12112_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram146_run0 0 0 2 8 (-171793892884060) false).map Grid.toRows)
private def box12112_14_gram146_left : Option (Grid 12) := box12112_14_gram146_leftRows.map Grid.ofRows
private theorem box12112_14_gram146_left_eq : splitChild? row12112Orientation.signs box12112_14_gram146_run0 0 0 2 8 (-171793892884060) false = box12112_14_gram146_left := by decide +kernel

private def box12112_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram146_run0 0 0 2 8 (-171793892884060) true).map Grid.toRows)
private def box12112_14_gram146_right : Option (Grid 12) := box12112_14_gram146_rightRows.map Grid.ofRows
private theorem box12112_14_gram146_right_eq : splitChild? row12112Orientation.signs box12112_14_gram146_run0 0 0 2 8 (-171793892884060) true = box12112_14_gram146_right := by decide +kernel

private def box12112_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram146_left.bind (run row12112Orientation.signs 32 0x328772a442a374834263a253a37264914361a25164314231a721a32184906480a3204398a3b76197b38791767695936590659783516321639582b372a172713284914391408192719071a251a051405190316031a7216197819692869176a2857285a8759365a1947163516321638653a7b29582a1727532653271327032849192716197927691767285768375837283918353825082b8628152863281328032))).map Grid.toRows)
private def box12112_14_gram147_run0 : Option (Grid 12) := box12112_14_gram147_run0Rows.map Grid.ofRows
private theorem box12112_14_gram147_run0_eq : (box12112_14_gram146_left.bind (run row12112Orientation.signs 32 0x328772a442a374834263a253a37264914361a25164314231a721a32184906480a3204398a3b76197b38791767695936590659783516321639582b372a172713284914391408192719071a251a051405190316031a7216197819692869176a2857285a8759365a1947163516321638653a7b29582a1727532653271327032849192716197927691767285768375837283918353825082b8628152863281328032)) = box12112_14_gram147_run0 := by decide +kernel

private def box12112_14_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram147_run0.bind (run row12112Orientation.signs 32 0x328772a442a374834263a253a37264914361a25164314231a721a32184906480a3204398a3b76197b38791767695936590659783516321639582b372a172713284914391408192719071a251a051405190316031a7216197819692869176a285))).map Grid.toRows)
private def box12112_14_gram147_run32 : Option (Grid 12) := box12112_14_gram147_run32Rows.map Grid.ofRows
private theorem box12112_14_gram147_run32_eq : (box12112_14_gram147_run0.bind (run row12112Orientation.signs 32 0x328772a442a374834263a253a37264914361a25164314231a721a32184906480a3204398a3b76197b38791767695936590659783516321639582b372a172713284914391408192719071a251a051405190316031a7216197819692869176a285)) = box12112_14_gram147_run32 := by decide +kernel

private def box12112_14_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram147_run32.bind (run row12112Orientation.signs 16 0x328772a442a374834263a253a37264914361a25164314231a721a32184906480))).map Grid.toRows)
private def box12112_14_gram147_run64 : Option (Grid 12) := box12112_14_gram147_run64Rows.map Grid.ofRows
private theorem box12112_14_gram147_run64_eq : (box12112_14_gram147_run32.bind (run row12112Orientation.signs 16 0x328772a442a374834263a253a37264914361a25164314231a721a32184906480)) = box12112_14_gram147_run64 := by decide +kernel

private theorem box12112_14_gram147_run : box12112_14_gram146_left.bind (run row12112Orientation.signs 80 0x328772a442a374834263a253a37264914361a25164314231a721a32184906480a3204398a3b76197b38791767695936590659783516321639582b372a172713284914391408192719071a251a051405190316031a7216197819692869176a2857285a8759365a1947163516321638653a7b29582a1727532653271327032849192716197927691767285768375837283918353825082b8628152863281328032) = box12112_14_gram147_run64 :=
  run_from_eq row12112Orientation.signs 32 48 0x328772a442a374834263a253a37264914361a25164314231a721a32184906480a3204398a3b76197b38791767695936590659783516321639582b372a172713284914391408192719071a251a051405190316031a7216197819692869176a2857285a8759365a1947163516321638653a7b29582a1727532653271327032849192716197927691767285768375837283918353825082b8628152863281328032 box12112_14_gram147_run0_eq (run_from_eq row12112Orientation.signs 32 16 0x328772a442a374834263a253a37264914361a25164314231a721a32184906480a3204398a3b76197b38791767695936590659783516321639582b372a172713284914391408192719071a251a051405190316031a7216197819692869176a285 box12112_14_gram147_run32_eq (box12112_14_gram147_run64_eq))

def box12112_14_gram147 : Tree 12 := .close 80 0x328772a442a374834263a253a37264914361a25164314231a721a32184906480a3204398a3b76197b38791767695936590659783516321639582b372a172713284914391408192719071a251a051405190316031a7216197819692869176a2857285a8759365a1947163516321638653a7b29582a1727532653271327032849192716197927691767285768375837283918353825082b8628152863281328032
private theorem box12112_14_gram147_checked : box12112_14_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram146_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram147_run (by decide +kernel)

private def box12112_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram146_right.bind (run row12112Orientation.signs 4 0x9286728550828652))).map Grid.toRows)
private def box12112_14_gram148_run0 : Option (Grid 12) := box12112_14_gram148_run0Rows.map Grid.ofRows
private theorem box12112_14_gram148_run0_eq : (box12112_14_gram146_right.bind (run row12112Orientation.signs 4 0x9286728550828652)) = box12112_14_gram148_run0 := by decide +kernel

private theorem box12112_14_gram148_run : box12112_14_gram146_right.bind (run row12112Orientation.signs 4 0x9286728550828652) = box12112_14_gram148_run0 :=
  box12112_14_gram148_run0_eq

private def box12112_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram148_run0 0 0 2 3 (27791349984936) false).map Grid.toRows)
private def box12112_14_gram148_left : Option (Grid 12) := box12112_14_gram148_leftRows.map Grid.ofRows
private theorem box12112_14_gram148_left_eq : splitChild? row12112Orientation.signs box12112_14_gram148_run0 0 0 2 3 (27791349984936) false = box12112_14_gram148_left := by decide +kernel

private def box12112_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram148_run0 0 0 2 3 (27791349984936) true).map Grid.toRows)
private def box12112_14_gram148_right : Option (Grid 12) := box12112_14_gram148_rightRows.map Grid.ofRows
private theorem box12112_14_gram148_right_eq : splitChild? row12112Orientation.signs box12112_14_gram148_run0 0 0 2 3 (27791349984936) true = box12112_14_gram148_right := by decide +kernel

private def box12112_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram148_left.bind (run row12112Orientation.signs 12 0x7132b3767285763275327285728391728632753280322130))).map Grid.toRows)
private def box12112_14_gram149_run0 : Option (Grid 12) := box12112_14_gram149_run0Rows.map Grid.ofRows
private theorem box12112_14_gram149_run0_eq : (box12112_14_gram148_left.bind (run row12112Orientation.signs 12 0x7132b3767285763275327285728391728632753280322130)) = box12112_14_gram149_run0 := by decide +kernel

private theorem box12112_14_gram149_run : box12112_14_gram148_left.bind (run row12112Orientation.signs 12 0x7132b3767285763275327285728391728632753280322130) = box12112_14_gram149_run0 :=
  box12112_14_gram149_run0_eq

private def box12112_14_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram149_run0 0 0 3 6 (-26774461594913) false).map Grid.toRows)
private def box12112_14_gram149_left : Option (Grid 12) := box12112_14_gram149_leftRows.map Grid.ofRows
private theorem box12112_14_gram149_left_eq : splitChild? row12112Orientation.signs box12112_14_gram149_run0 0 0 3 6 (-26774461594913) false = box12112_14_gram149_left := by decide +kernel

private def box12112_14_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram149_run0 0 0 3 6 (-26774461594913) true).map Grid.toRows)
private def box12112_14_gram149_right : Option (Grid 12) := box12112_14_gram149_rightRows.map Grid.ofRows
private theorem box12112_14_gram149_right_eq : splitChild? row12112Orientation.signs box12112_14_gram149_run0 0 0 3 6 (-26774461594913) true = box12112_14_gram149_right := by decide +kernel

private def box12112_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram149_left.bind (run row12112Orientation.signs 32 0xa2b3a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b263b063b372b132b032b871b361a051a7216197a8b5b1a59783b863b563b263b16381635163b372b132b263b163b3729365b263b372b2639582b3726197a194b263a05292719286b37691767683506286327632653261326032))).map Grid.toRows)
private def box12112_14_gram150_run0 : Option (Grid 12) := box12112_14_gram150_run0Rows.map Grid.ofRows
private theorem box12112_14_gram150_run0_eq : (box12112_14_gram149_left.bind (run row12112Orientation.signs 32 0xa2b3a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b263b063b372b132b032b871b361a051a7216197a8b5b1a59783b863b563b263b16381635163b372b132b263b163b3729365b263b372b2639582b3726197a194b263a05292719286b37691767683506286327632653261326032)) = box12112_14_gram150_run0 := by decide +kernel

private def box12112_14_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram150_run0.bind (run row12112Orientation.signs 25 0xa2b3a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b263b063b372b132b032b871b361a051a7216197a8b5b1a59783))).map Grid.toRows)
private def box12112_14_gram150_run32 : Option (Grid 12) := box12112_14_gram150_run32Rows.map Grid.ofRows
private theorem box12112_14_gram150_run32_eq : (box12112_14_gram150_run0.bind (run row12112Orientation.signs 25 0xa2b3a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b263b063b372b132b032b871b361a051a7216197a8b5b1a59783)) = box12112_14_gram150_run32 := by decide +kernel

private theorem box12112_14_gram150_run : box12112_14_gram149_left.bind (run row12112Orientation.signs 57 0xa2b3a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b263b063b372b132b032b871b361a051a7216197a8b5b1a59783b863b563b263b16381635163b372b132b263b163b3729365b263b372b2639582b3726197a194b263a05292719286b37691767683506286327632653261326032) = box12112_14_gram150_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xa2b3a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b263b063b372b132b032b871b361a051a7216197a8b5b1a59783b863b563b263b16381635163b372b132b263b163b3729365b263b372b2639582b3726197a194b263a05292719286b37691767683506286327632653261326032 box12112_14_gram150_run0_eq (box12112_14_gram150_run32_eq)

def box12112_14_gram150 : Tree 12 := .close 57 0xa2b3a253a321a150a31051baa0b8a3b7a8b5b1a5a285b563b263b063b372b132b032b871b361a051a7216197a8b5b1a59783b863b563b263b16381635163b372b132b263b163b3729365b263b372b2639582b3726197a194b263a05292719286b37691767683506286327632653261326032
private theorem box12112_14_gram150_checked : box12112_14_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram149_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram150_run (by decide +kernel)

private def box12112_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram149_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b563b372a172b132b871b32151bab1a5a285a194b563b263b16381635163b372b1329176a8b5b863b563b263b163b372619791769783b263b3729365b2639582b372927192867683b2638652763265326132))).map Grid.toRows)
private def box12112_14_gram151_run0 : Option (Grid 12) := box12112_14_gram151_run0Rows.map Grid.ofRows
private theorem box12112_14_gram151_run0_eq : (box12112_14_gram149_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b563b372a172b132b871b32151bab1a5a285a194b563b263b16381635163b372b1329176a8b5b863b563b263b163b372619791769783b263b3729365b2639582b372927192867683b2638652763265326132)) = box12112_14_gram151_run0 := by decide +kernel

private def box12112_14_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram151_run0.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5b563b372a172b132b871b32151bab1a5a285))).map Grid.toRows)
private def box12112_14_gram151_run32 : Option (Grid 12) := box12112_14_gram151_run32Rows.map Grid.ofRows
private theorem box12112_14_gram151_run32_eq : (box12112_14_gram151_run0.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5b563b372a172b132b871b32151bab1a5a285)) = box12112_14_gram151_run32 := by decide +kernel

private theorem box12112_14_gram151_run : box12112_14_gram149_right.bind (run row12112Orientation.signs 45 0x51baa1b8a8b5b1a5b563b372a172b132b871b32151bab1a5a285a194b563b263b16381635163b372b1329176a8b5b863b563b263b163b372619791769783b263b3729365b2639582b372927192867683b2638652763265326132) = box12112_14_gram151_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x51baa1b8a8b5b1a5b563b372a172b132b871b32151bab1a5a285a194b563b263b16381635163b372b1329176a8b5b863b563b263b163b372619791769783b263b3729365b2639582b372927192867683b2638652763265326132 box12112_14_gram151_run0_eq (box12112_14_gram151_run32_eq)

def box12112_14_gram151 : Tree 12 := .close 45 0x51baa1b8a8b5b1a5b563b372a172b132b871b32151bab1a5a285a194b563b263b16381635163b372b1329176a8b5b863b563b263b163b372619791769783b263b3729365b2639582b372927192867683b2638652763265326132
private theorem box12112_14_gram151_checked : box12112_14_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram149_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram151_run (by decide +kernel)

def box12112_14_gram149 : Tree 12 := .split 12 0x7132b3767285763275327285728391728632753280322130 3 6 (-26774461594913) box12112_14_gram150 box12112_14_gram151
private theorem box12112_14_gram149_checked : box12112_14_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram148_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram149_run box12112_14_gram149_left_eq box12112_14_gram149_right_eq box12112_14_gram150_checked box12112_14_gram151_checked

private def box12112_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram148_right.bind (run row12112Orientation.signs 19 0x6184648381636132869184914391326161978196768391839362863281327132613292712130))).map Grid.toRows)
private def box12112_14_gram152_run0 : Option (Grid 12) := box12112_14_gram152_run0Rows.map Grid.ofRows
private theorem box12112_14_gram152_run0_eq : (box12112_14_gram148_right.bind (run row12112Orientation.signs 19 0x6184648381636132869184914391326161978196768391839362863281327132613292712130)) = box12112_14_gram152_run0 := by decide +kernel

private theorem box12112_14_gram152_run : box12112_14_gram148_right.bind (run row12112Orientation.signs 19 0x6184648381636132869184914391326161978196768391839362863281327132613292712130) = box12112_14_gram152_run0 :=
  box12112_14_gram152_run0_eq

def box12112_14_gram152 : Tree 12 := .close 19 0x6184648381636132869184914391326161978196768391839362863281327132613292712130
private theorem box12112_14_gram152_checked : box12112_14_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram148_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram152_run (by decide +kernel)

def box12112_14_gram148 : Tree 12 := .split 4 0x9286728550828652 2 3 (27791349984936) box12112_14_gram149 box12112_14_gram152
private theorem box12112_14_gram148_checked : box12112_14_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram146_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram148_run box12112_14_gram148_left_eq box12112_14_gram148_right_eq box12112_14_gram149_checked box12112_14_gram152_checked

def box12112_14_gram146 : Tree 12 := .split 6 0x936250628632653261326032 2 8 (-171793892884060) box12112_14_gram147 box12112_14_gram148
private theorem box12112_14_gram146_checked : box12112_14_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram145_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram146_run box12112_14_gram146_left_eq box12112_14_gram146_right_eq box12112_14_gram147_checked box12112_14_gram148_checked

private def box12112_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram145_right.bind (run row12112Orientation.signs 4 0x9362653261326032))).map Grid.toRows)
private def box12112_14_gram153_run0 : Option (Grid 12) := box12112_14_gram153_run0Rows.map Grid.ofRows
private theorem box12112_14_gram153_run0_eq : (box12112_14_gram145_right.bind (run row12112Orientation.signs 4 0x9362653261326032)) = box12112_14_gram153_run0 := by decide +kernel

private theorem box12112_14_gram153_run : box12112_14_gram145_right.bind (run row12112Orientation.signs 4 0x9362653261326032) = box12112_14_gram153_run0 :=
  box12112_14_gram153_run0_eq

private def box12112_14_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram153_run0 0 0 2 8 (-171793892884060) false).map Grid.toRows)
private def box12112_14_gram153_left : Option (Grid 12) := box12112_14_gram153_leftRows.map Grid.ofRows
private theorem box12112_14_gram153_left_eq : splitChild? row12112Orientation.signs box12112_14_gram153_run0 0 0 2 8 (-171793892884060) false = box12112_14_gram153_left := by decide +kernel

private def box12112_14_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram153_run0 0 0 2 8 (-171793892884060) true).map Grid.toRows)
private def box12112_14_gram153_right : Option (Grid 12) := box12112_14_gram153_rightRows.map Grid.ofRows
private theorem box12112_14_gram153_right_eq : splitChild? row12112Orientation.signs box12112_14_gram153_run0 0 0 2 8 (-171793892884060) true = box12112_14_gram153_right := by decide +kernel

private def box12112_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram153_left.bind (run row12112Orientation.signs 32 0x51baa1b7b5a4b1a4a194b5635463b163b372a172b4326432b1327132a9414231a721432142804398619754964296a19497839183b263b372a172648140819271a941a72184908196a2857285a8759365906597839183b26321639582a17275328132713284919271907140519031a7216197b38781969176a2857285a8759365b165a194b863816351632163a7b29582b3727632753265327132703292716197b3879286917672857683758372839183b863b263865353825082863281328032))).map Grid.toRows)
private def box12112_14_gram154_run0 : Option (Grid 12) := box12112_14_gram154_run0Rows.map Grid.ofRows
private theorem box12112_14_gram154_run0_eq : (box12112_14_gram153_left.bind (run row12112Orientation.signs 32 0x51baa1b7b5a4b1a4a194b5635463b163b372a172b4326432b1327132a9414231a721432142804398619754964296a19497839183b263b372a172648140819271a941a72184908196a2857285a8759365906597839183b26321639582a17275328132713284919271907140519031a7216197b38781969176a2857285a8759365b165a194b863816351632163a7b29582b3727632753265327132703292716197b3879286917672857683758372839183b863b263865353825082863281328032)) = box12112_14_gram154_run0 := by decide +kernel

private def box12112_14_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram154_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b5a4b1a4a194b5635463b163b372a172b4326432b1327132a9414231a721432142804398619754964296a19497839183b263b372a172648140819271a941a72184908196a2857285a8759365906597839183b26321639582a17275328132713284919271907140519031a7216197b38781969176a2857285a8759365))).map Grid.toRows)
private def box12112_14_gram154_run32 : Option (Grid 12) := box12112_14_gram154_run32Rows.map Grid.ofRows
private theorem box12112_14_gram154_run32_eq : (box12112_14_gram154_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b5a4b1a4a194b5635463b163b372a172b4326432b1327132a9414231a721432142804398619754964296a19497839183b263b372a172648140819271a941a72184908196a2857285a8759365906597839183b26321639582a17275328132713284919271907140519031a7216197b38781969176a2857285a8759365)) = box12112_14_gram154_run32 := by decide +kernel

private def box12112_14_gram154_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram154_run32.bind (run row12112Orientation.signs 32 0x51baa1b7b5a4b1a4a194b5635463b163b372a172b4326432b1327132a9414231a721432142804398619754964296a19497839183b263b372a172648140819271))).map Grid.toRows)
private def box12112_14_gram154_run64 : Option (Grid 12) := box12112_14_gram154_run64Rows.map Grid.ofRows
private theorem box12112_14_gram154_run64_eq : (box12112_14_gram154_run32.bind (run row12112Orientation.signs 32 0x51baa1b7b5a4b1a4a194b5635463b163b372a172b4326432b1327132a9414231a721432142804398619754964296a19497839183b263b372a172648140819271)) = box12112_14_gram154_run64 := by decide +kernel

private theorem box12112_14_gram154_run : box12112_14_gram153_left.bind (run row12112Orientation.signs 96 0x51baa1b7b5a4b1a4a194b5635463b163b372a172b4326432b1327132a9414231a721432142804398619754964296a19497839183b263b372a172648140819271a941a72184908196a2857285a8759365906597839183b26321639582a17275328132713284919271907140519031a7216197b38781969176a2857285a8759365b165a194b863816351632163a7b29582b3727632753265327132703292716197b3879286917672857683758372839183b863b263865353825082863281328032) = box12112_14_gram154_run64 :=
  run_from_eq row12112Orientation.signs 32 64 0x51baa1b7b5a4b1a4a194b5635463b163b372a172b4326432b1327132a9414231a721432142804398619754964296a19497839183b263b372a172648140819271a941a72184908196a2857285a8759365906597839183b26321639582a17275328132713284919271907140519031a7216197b38781969176a2857285a8759365b165a194b863816351632163a7b29582b3727632753265327132703292716197b3879286917672857683758372839183b863b263865353825082863281328032 box12112_14_gram154_run0_eq (run_from_eq row12112Orientation.signs 32 32 0x51baa1b7b5a4b1a4a194b5635463b163b372a172b4326432b1327132a9414231a721432142804398619754964296a19497839183b263b372a172648140819271a941a72184908196a2857285a8759365906597839183b26321639582a17275328132713284919271907140519031a7216197b38781969176a2857285a8759365 box12112_14_gram154_run32_eq (box12112_14_gram154_run64_eq))

def box12112_14_gram154 : Tree 12 := .close 96 0x51baa1b7b5a4b1a4a194b5635463b163b372a172b4326432b1327132a9414231a721432142804398619754964296a19497839183b263b372a172648140819271a941a72184908196a2857285a8759365906597839183b26321639582a17275328132713284919271907140519031a7216197b38781969176a2857285a8759365b165a194b863816351632163a7b29582b3727632753265327132703292716197b3879286917672857683758372839183b863b263865353825082863281328032
private theorem box12112_14_gram154_checked : box12112_14_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram153_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram154_run (by decide +kernel)

private def box12112_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram153_right.bind (run row12112Orientation.signs 9 0xb37676327285753292867285768350828652))).map Grid.toRows)
private def box12112_14_gram155_run0 : Option (Grid 12) := box12112_14_gram155_run0Rows.map Grid.ofRows
private theorem box12112_14_gram155_run0_eq : (box12112_14_gram153_right.bind (run row12112Orientation.signs 9 0xb37676327285753292867285768350828652)) = box12112_14_gram155_run0 := by decide +kernel

private theorem box12112_14_gram155_run : box12112_14_gram153_right.bind (run row12112Orientation.signs 9 0xb37676327285753292867285768350828652) = box12112_14_gram155_run0 :=
  box12112_14_gram155_run0_eq

private def box12112_14_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram155_run0 0 0 2 3 (27791349984936) false).map Grid.toRows)
private def box12112_14_gram155_left : Option (Grid 12) := box12112_14_gram155_leftRows.map Grid.ofRows
private theorem box12112_14_gram155_left_eq : splitChild? row12112Orientation.signs box12112_14_gram155_run0 0 0 2 3 (27791349984936) false = box12112_14_gram155_left := by decide +kernel

private def box12112_14_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram155_run0 0 0 2 3 (27791349984936) true).map Grid.toRows)
private def box12112_14_gram155_right : Option (Grid 12) := box12112_14_gram155_rightRows.map Grid.ofRows
private theorem box12112_14_gram155_right_eq : splitChild? row12112Orientation.signs box12112_14_gram155_run0 0 0 2 3 (27791349984936) true = box12112_14_gram155_right := by decide +kernel

private def box12112_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram155_left.bind (run row12112Orientation.signs 32 0x63416431432143104296645343b2b432927142514051431054bab563b263b3729172b432713242514051431054bab563b263b372405154bab563b263b372b263b3727285b263b37275324210928672857283b26351635062865275326532613251322130))).map Grid.toRows)
private def box12112_14_gram156_run0 : Option (Grid 12) := box12112_14_gram156_run0Rows.map Grid.ofRows
private theorem box12112_14_gram156_run0_eq : (box12112_14_gram155_left.bind (run row12112Orientation.signs 32 0x63416431432143104296645343b2b432927142514051431054bab563b263b3729172b432713242514051431054bab563b263b372405154bab563b263b372b263b3727285b263b37275324210928672857283b26351635062865275326532613251322130)) = box12112_14_gram156_run0 := by decide +kernel

private def box12112_14_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram156_run0.bind (run row12112Orientation.signs 18 0x63416431432143104296645343b2b432927142514051431054bab563b263b3729172b432))).map Grid.toRows)
private def box12112_14_gram156_run32 : Option (Grid 12) := box12112_14_gram156_run32Rows.map Grid.ofRows
private theorem box12112_14_gram156_run32_eq : (box12112_14_gram156_run0.bind (run row12112Orientation.signs 18 0x63416431432143104296645343b2b432927142514051431054bab563b263b3729172b432)) = box12112_14_gram156_run32 := by decide +kernel

private theorem box12112_14_gram156_run : box12112_14_gram155_left.bind (run row12112Orientation.signs 50 0x63416431432143104296645343b2b432927142514051431054bab563b263b3729172b432713242514051431054bab563b263b372405154bab563b263b372b263b3727285b263b37275324210928672857283b26351635062865275326532613251322130) = box12112_14_gram156_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x63416431432143104296645343b2b432927142514051431054bab563b263b3729172b432713242514051431054bab563b263b372405154bab563b263b372b263b3727285b263b37275324210928672857283b26351635062865275326532613251322130 box12112_14_gram156_run0_eq (box12112_14_gram156_run32_eq)

def box12112_14_gram156 : Tree 12 := .close 50 0x63416431432143104296645343b2b432927142514051431054bab563b263b3729172b432713242514051431054bab563b263b372405154bab563b263b372b263b3727285b263b37275324210928672857283b26351635062865275326532613251322130
private theorem box12112_14_gram156_checked : box12112_14_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram155_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram156_run (by decide +kernel)

private def box12112_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram155_right.bind (run row12112Orientation.signs 32 0x964164314321648043986198429681969286648391839362869184914391408192716197819692869783768372839183936286528632653281327132613292712130))).map Grid.toRows)
private def box12112_14_gram157_run0 : Option (Grid 12) := box12112_14_gram157_run0Rows.map Grid.ofRows
private theorem box12112_14_gram157_run0_eq : (box12112_14_gram155_right.bind (run row12112Orientation.signs 32 0x964164314321648043986198429681969286648391839362869184914391408192716197819692869783768372839183936286528632653281327132613292712130)) = box12112_14_gram157_run0 := by decide +kernel

private def box12112_14_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram157_run0.bind (run row12112Orientation.signs 1 0x9641))).map Grid.toRows)
private def box12112_14_gram157_run32 : Option (Grid 12) := box12112_14_gram157_run32Rows.map Grid.ofRows
private theorem box12112_14_gram157_run32_eq : (box12112_14_gram157_run0.bind (run row12112Orientation.signs 1 0x9641)) = box12112_14_gram157_run32 := by decide +kernel

private theorem box12112_14_gram157_run : box12112_14_gram155_right.bind (run row12112Orientation.signs 33 0x964164314321648043986198429681969286648391839362869184914391408192716197819692869783768372839183936286528632653281327132613292712130) = box12112_14_gram157_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x964164314321648043986198429681969286648391839362869184914391408192716197819692869783768372839183936286528632653281327132613292712130 box12112_14_gram157_run0_eq (box12112_14_gram157_run32_eq)

def box12112_14_gram157 : Tree 12 := .close 33 0x964164314321648043986198429681969286648391839362869184914391408192716197819692869783768372839183936286528632653281327132613292712130
private theorem box12112_14_gram157_checked : box12112_14_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram155_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram157_run (by decide +kernel)

def box12112_14_gram155 : Tree 12 := .split 9 0xb37676327285753292867285768350828652 2 3 (27791349984936) box12112_14_gram156 box12112_14_gram157
private theorem box12112_14_gram155_checked : box12112_14_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram153_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram155_run box12112_14_gram155_left_eq box12112_14_gram155_right_eq box12112_14_gram156_checked box12112_14_gram157_checked

def box12112_14_gram153 : Tree 12 := .split 4 0x9362653261326032 2 8 (-171793892884060) box12112_14_gram154 box12112_14_gram155
private theorem box12112_14_gram153_checked : box12112_14_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram145_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram153_run box12112_14_gram153_left_eq box12112_14_gram153_right_eq box12112_14_gram154_checked box12112_14_gram155_checked

def box12112_14_gram145 : Tree 12 := .split 8 0x71327285753292717283863251322130 3 6 (-20791561235030) box12112_14_gram146 box12112_14_gram153
private theorem box12112_14_gram145_checked : box12112_14_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram144_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram145_run box12112_14_gram145_left_eq box12112_14_gram145_right_eq box12112_14_gram146_checked box12112_14_gram153_checked

private def box12112_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram144_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130))).map Grid.toRows)
private def box12112_14_gram158_run0 : Option (Grid 12) := box12112_14_gram158_run0Rows.map Grid.ofRows
private theorem box12112_14_gram158_run0_eq : (box12112_14_gram144_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130)) = box12112_14_gram158_run0 := by decide +kernel

private theorem box12112_14_gram158_run : box12112_14_gram144_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130) = box12112_14_gram158_run0 :=
  box12112_14_gram158_run0_eq

def box12112_14_gram158 : Tree 12 := .close 11 0x61988196918393628152863281326132513292712130
private theorem box12112_14_gram158_checked : box12112_14_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram144_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram158_run (by decide +kernel)

def box12112_14_gram144 : Tree 12 := .split 2 0x7285a285 2 3 (34436098497092) box12112_14_gram145 box12112_14_gram158
private theorem box12112_14_gram144_checked : box12112_14_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram142_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram144_run box12112_14_gram144_left_eq box12112_14_gram144_right_eq box12112_14_gram145_checked box12112_14_gram158_checked

def box12112_14_gram142 : Tree 12 := .split 7 0x8673756351635162763265326132 2 8 (-183382146069543) box12112_14_gram143 box12112_14_gram144
private theorem box12112_14_gram142_checked : box12112_14_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram141_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram142_run box12112_14_gram142_left_eq box12112_14_gram142_right_eq box12112_14_gram143_checked box12112_14_gram144_checked

private def box12112_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram141_right.bind (run row12112Orientation.signs 5 0x75635163516265326132))).map Grid.toRows)
private def box12112_14_gram159_run0 : Option (Grid 12) := box12112_14_gram159_run0Rows.map Grid.ofRows
private theorem box12112_14_gram159_run0_eq : (box12112_14_gram141_right.bind (run row12112Orientation.signs 5 0x75635163516265326132)) = box12112_14_gram159_run0 := by decide +kernel

private theorem box12112_14_gram159_run : box12112_14_gram141_right.bind (run row12112Orientation.signs 5 0x75635163516265326132) = box12112_14_gram159_run0 :=
  box12112_14_gram159_run0_eq

private def box12112_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram159_run0 0 0 2 8 (-183382146069543) false).map Grid.toRows)
private def box12112_14_gram159_left : Option (Grid 12) := box12112_14_gram159_leftRows.map Grid.ofRows
private theorem box12112_14_gram159_left_eq : splitChild? row12112Orientation.signs box12112_14_gram159_run0 0 0 2 8 (-183382146069543) false = box12112_14_gram159_left := by decide +kernel

private def box12112_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram159_run0 0 0 2 8 (-183382146069543) true).map Grid.toRows)
private def box12112_14_gram159_right : Option (Grid 12) := box12112_14_gram159_rightRows.map Grid.ofRows
private theorem box12112_14_gram159_right_eq : splitChild? row12112Orientation.signs box12112_14_gram159_run0 0 0 2 8 (-183382146069543) true = box12112_14_gram159_right := by decide +kernel

private def box12112_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram159_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_14_gram160_run0 : Option (Grid 12) := box12112_14_gram160_run0Rows.map Grid.ofRows
private theorem box12112_14_gram160_run0_eq : (box12112_14_gram159_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_14_gram160_run0 := by decide +kernel

private theorem box12112_14_gram160_run : box12112_14_gram159_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_14_gram160_run0 :=
  box12112_14_gram160_run0_eq

def box12112_14_gram160 : Tree 12 := .close 1 0x8120
private theorem box12112_14_gram160_checked : box12112_14_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram159_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram160_run (by decide +kernel)

private def box12112_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram159_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_14_gram161_run0 : Option (Grid 12) := box12112_14_gram161_run0Rows.map Grid.ofRows
private theorem box12112_14_gram161_run0_eq : (box12112_14_gram159_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_14_gram161_run0 := by decide +kernel

private theorem box12112_14_gram161_run : box12112_14_gram159_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_14_gram161_run0 :=
  box12112_14_gram161_run0_eq

private def box12112_14_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram161_run0 0 0 2 3 (34436098497092) false).map Grid.toRows)
private def box12112_14_gram161_left : Option (Grid 12) := box12112_14_gram161_leftRows.map Grid.ofRows
private theorem box12112_14_gram161_left_eq : splitChild? row12112Orientation.signs box12112_14_gram161_run0 0 0 2 3 (34436098497092) false = box12112_14_gram161_left := by decide +kernel

private def box12112_14_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram161_run0 0 0 2 3 (34436098497092) true).map Grid.toRows)
private def box12112_14_gram161_right : Option (Grid 12) := box12112_14_gram161_rightRows.map Grid.ofRows
private theorem box12112_14_gram161_right_eq : splitChild? row12112Orientation.signs box12112_14_gram161_run0 0 0 2 3 (34436098497092) true = box12112_14_gram161_right := by decide +kernel

private def box12112_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram161_left.bind (run row12112Orientation.signs 4 0x4210728351322130))).map Grid.toRows)
private def box12112_14_gram162_run0 : Option (Grid 12) := box12112_14_gram162_run0Rows.map Grid.ofRows
private theorem box12112_14_gram162_run0_eq : (box12112_14_gram161_left.bind (run row12112Orientation.signs 4 0x4210728351322130)) = box12112_14_gram162_run0 := by decide +kernel

private theorem box12112_14_gram162_run : box12112_14_gram161_left.bind (run row12112Orientation.signs 4 0x4210728351322130) = box12112_14_gram162_run0 :=
  box12112_14_gram162_run0_eq

private def box12112_14_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram162_run0 0 0 3 6 (3140040204500) false).map Grid.toRows)
private def box12112_14_gram162_left : Option (Grid 12) := box12112_14_gram162_leftRows.map Grid.ofRows
private theorem box12112_14_gram162_left_eq : splitChild? row12112Orientation.signs box12112_14_gram162_run0 0 0 3 6 (3140040204500) false = box12112_14_gram162_left := by decide +kernel

private def box12112_14_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram162_run0 0 0 3 6 (3140040204500) true).map Grid.toRows)
private def box12112_14_gram162_right : Option (Grid 12) := box12112_14_gram162_rightRows.map Grid.ofRows
private theorem box12112_14_gram162_right_eq : splitChild? row12112Orientation.signs box12112_14_gram162_run0 0 0 3 6 (3140040204500) true = box12112_14_gram162_right := by decide +kernel

private def box12112_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram162_left.bind (run row12112Orientation.signs 8 0xb387b863516350628632653261326032))).map Grid.toRows)
private def box12112_14_gram163_run0 : Option (Grid 12) := box12112_14_gram163_run0Rows.map Grid.ofRows
private theorem box12112_14_gram163_run0_eq : (box12112_14_gram162_left.bind (run row12112Orientation.signs 8 0xb387b863516350628632653261326032)) = box12112_14_gram163_run0 := by decide +kernel

private theorem box12112_14_gram163_run : box12112_14_gram162_left.bind (run row12112Orientation.signs 8 0xb387b863516350628632653261326032) = box12112_14_gram163_run0 :=
  box12112_14_gram163_run0_eq

private def box12112_14_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram163_run0 0 0 2 8 (-171793892884060) false).map Grid.toRows)
private def box12112_14_gram163_left : Option (Grid 12) := box12112_14_gram163_leftRows.map Grid.ofRows
private theorem box12112_14_gram163_left_eq : splitChild? row12112Orientation.signs box12112_14_gram163_run0 0 0 2 8 (-171793892884060) false = box12112_14_gram163_left := by decide +kernel

private def box12112_14_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram163_run0 0 0 2 8 (-171793892884060) true).map Grid.toRows)
private def box12112_14_gram163_right : Option (Grid 12) := box12112_14_gram163_rightRows.map Grid.ofRows
private theorem box12112_14_gram163_right_eq : splitChild? row12112Orientation.signs box12112_14_gram163_run0 0 0 2 8 (-171793892884060) true = box12112_14_gram163_right := by decide +kernel

private def box12112_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram163_left.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2b372a251a051a321a1502150a31051baa0b8a3b7a0b7a8b5b1a5b863b563b263b163b063b372b172a172a051a721a285a875b2635163b372806271327032a7216197a2857285b165a1947563b2639172763265327132b38792867285768375837283b86386535382b08250828632))).map Grid.toRows)
private def box12112_14_gram164_run0 : Option (Grid 12) := box12112_14_gram164_run0Rows.map Grid.ofRows
private theorem box12112_14_gram164_run0_eq : (box12112_14_gram163_left.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2b372a251a051a321a1502150a31051baa0b8a3b7a0b7a8b5b1a5b863b563b263b163b063b372b172a172a051a721a285a875b2635163b372806271327032a7216197a2857285b165a1947563b2639172763265327132b38792867285768375837283b86386535382b08250828632)) = box12112_14_gram164_run0 := by decide +kernel

private def box12112_14_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram164_run0.bind (run row12112Orientation.signs 27 0x10a3a063a653a3b2b372a251a051a321a1502150a31051baa0b8a3b7a0b7a8b5b1a5b863b563b263b163b063b372b172a172a051a721))).map Grid.toRows)
private def box12112_14_gram164_run32 : Option (Grid 12) := box12112_14_gram164_run32Rows.map Grid.ofRows
private theorem box12112_14_gram164_run32_eq : (box12112_14_gram164_run0.bind (run row12112Orientation.signs 27 0x10a3a063a653a3b2b372a251a051a321a1502150a31051baa0b8a3b7a0b7a8b5b1a5b863b563b263b163b063b372b172a172a051a721)) = box12112_14_gram164_run32 := by decide +kernel

private theorem box12112_14_gram164_run : box12112_14_gram163_left.bind (run row12112Orientation.signs 59 0x10a3a063a653a3b2b372a251a051a321a1502150a31051baa0b8a3b7a0b7a8b5b1a5b863b563b263b163b063b372b172a172a051a721a285a875b2635163b372806271327032a7216197a2857285b165a1947563b2639172763265327132b38792867285768375837283b86386535382b08250828632) = box12112_14_gram164_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x10a3a063a653a3b2b372a251a051a321a1502150a31051baa0b8a3b7a0b7a8b5b1a5b863b563b263b163b063b372b172a172a051a721a285a875b2635163b372806271327032a7216197a2857285b165a1947563b2639172763265327132b38792867285768375837283b86386535382b08250828632 box12112_14_gram164_run0_eq (box12112_14_gram164_run32_eq)

def box12112_14_gram164 : Tree 12 := .close 59 0x10a3a063a653a3b2b372a251a051a321a1502150a31051baa0b8a3b7a0b7a8b5b1a5b863b563b263b163b063b372b172a172a051a721a285a875b2635163b372806271327032a7216197a2857285b165a1947563b2639172763265327132b38792867285768375837283b86386535382b08250828632
private theorem box12112_14_gram164_checked : box12112_14_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram163_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram164_run (by decide +kernel)

private def box12112_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram163_right.bind (run row12112Orientation.signs 24 0x54bab563b263b372b263b372b263b372b263b3727285b263b37275327285b263b37275327285b16575327285b2635082))).map Grid.toRows)
private def box12112_14_gram165_run0 : Option (Grid 12) := box12112_14_gram165_run0Rows.map Grid.ofRows
private theorem box12112_14_gram165_run0_eq : (box12112_14_gram163_right.bind (run row12112Orientation.signs 24 0x54bab563b263b372b263b372b263b372b263b3727285b263b37275327285b263b37275327285b16575327285b2635082)) = box12112_14_gram165_run0 := by decide +kernel

private theorem box12112_14_gram165_run : box12112_14_gram163_right.bind (run row12112Orientation.signs 24 0x54bab563b263b372b263b372b263b372b263b3727285b263b37275327285b263b37275327285b16575327285b2635082) = box12112_14_gram165_run0 :=
  box12112_14_gram165_run0_eq

private def box12112_14_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram165_run0 0 0 2 3 (27791349984936) false).map Grid.toRows)
private def box12112_14_gram165_left : Option (Grid 12) := box12112_14_gram165_leftRows.map Grid.ofRows
private theorem box12112_14_gram165_left_eq : splitChild? row12112Orientation.signs box12112_14_gram165_run0 0 0 2 3 (27791349984936) false = box12112_14_gram165_left := by decide +kernel

private def box12112_14_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram165_run0 0 0 2 3 (27791349984936) true).map Grid.toRows)
private def box12112_14_gram165_right : Option (Grid 12) := box12112_14_gram165_rightRows.map Grid.ofRows
private theorem box12112_14_gram165_right_eq : splitChild? row12112Orientation.signs box12112_14_gram165_run0 0 0 2 3 (27791349984936) true = box12112_14_gram165_right := by decide +kernel

private def box12112_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram165_left.bind (run row12112Orientation.signs 28 0xb1a4a154b432b1324231431054bab563b26343b2b372b432425140514310421054ba7285b563b2635163b372753265326132513240512130))).map Grid.toRows)
private def box12112_14_gram166_run0 : Option (Grid 12) := box12112_14_gram166_run0Rows.map Grid.ofRows
private theorem box12112_14_gram166_run0_eq : (box12112_14_gram165_left.bind (run row12112Orientation.signs 28 0xb1a4a154b432b1324231431054bab563b26343b2b372b432425140514310421054ba7285b563b2635163b372753265326132513240512130)) = box12112_14_gram166_run0 := by decide +kernel

private theorem box12112_14_gram166_run : box12112_14_gram165_left.bind (run row12112Orientation.signs 28 0xb1a4a154b432b1324231431054bab563b26343b2b372b432425140514310421054ba7285b563b2635163b372753265326132513240512130) = box12112_14_gram166_run0 :=
  box12112_14_gram166_run0_eq

def box12112_14_gram166 : Tree 12 := .close 28 0xb1a4a154b432b1324231431054bab563b26343b2b372b432425140514310421054ba7285b563b2635163b372753265326132513240512130
private theorem box12112_14_gram166_checked : box12112_14_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram165_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram166_run (by decide +kernel)

private def box12112_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram165_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_14_gram167_run0 : Option (Grid 12) := box12112_14_gram167_run0Rows.map Grid.ofRows
private theorem box12112_14_gram167_run0_eq : (box12112_14_gram165_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_14_gram167_run0 := by decide +kernel

private theorem box12112_14_gram167_run : box12112_14_gram165_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_14_gram167_run0 :=
  box12112_14_gram167_run0_eq

def box12112_14_gram167 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_14_gram167_checked : box12112_14_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram165_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram167_run (by decide +kernel)

def box12112_14_gram165 : Tree 12 := .split 24 0x54bab563b263b372b263b372b263b372b263b3727285b263b37275327285b263b37275327285b16575327285b2635082 2 3 (27791349984936) box12112_14_gram166 box12112_14_gram167
private theorem box12112_14_gram165_checked : box12112_14_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram163_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram165_run box12112_14_gram165_left_eq box12112_14_gram165_right_eq box12112_14_gram166_checked box12112_14_gram167_checked

def box12112_14_gram163 : Tree 12 := .split 8 0xb387b863516350628632653261326032 2 8 (-171793892884060) box12112_14_gram164 box12112_14_gram165
private theorem box12112_14_gram163_checked : box12112_14_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram162_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram163_run box12112_14_gram163_left_eq box12112_14_gram163_right_eq box12112_14_gram164_checked box12112_14_gram165_checked

private def box12112_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram162_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b165b263b372a05272857563b263865350627632653261326032))).map Grid.toRows)
private def box12112_14_gram168_run0 : Option (Grid 12) := box12112_14_gram168_run0Rows.map Grid.ofRows
private theorem box12112_14_gram168_run0_eq : (box12112_14_gram162_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b165b263b372a05272857563b263865350627632653261326032)) = box12112_14_gram168_run0 := by decide +kernel

private theorem box12112_14_gram168_run : box12112_14_gram162_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b165b263b372a05272857563b263865350627632653261326032) = box12112_14_gram168_run0 :=
  box12112_14_gram168_run0_eq

private def box12112_14_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram168_run0 0 0 2 8 (-171793892884060) false).map Grid.toRows)
private def box12112_14_gram168_left : Option (Grid 12) := box12112_14_gram168_leftRows.map Grid.ofRows
private theorem box12112_14_gram168_left_eq : splitChild? row12112Orientation.signs box12112_14_gram168_run0 0 0 2 8 (-171793892884060) false = box12112_14_gram168_left := by decide +kernel

private def box12112_14_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram168_run0 0 0 2 8 (-171793892884060) true).map Grid.toRows)
private def box12112_14_gram168_right : Option (Grid 12) := box12112_14_gram168_rightRows.map Grid.ofRows
private theorem box12112_14_gram168_right_eq : splitChild? row12112Orientation.signs box12112_14_gram168_run0 0 0 2 8 (-171793892884060) true = box12112_14_gram168_right := by decide +kernel

private def box12112_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram168_left.bind (run row12112Orientation.signs 32 0xa0515021a150215051baa0b8a8b5b1a5a194b863b5635163b063b3729172806260526532b1327132a150a0b89286a8b57285926575837283b563b2635163b063865395825382b0825082b3728062b8328632))).map Grid.toRows)
private def box12112_14_gram169_run0 : Option (Grid 12) := box12112_14_gram169_run0Rows.map Grid.ofRows
private theorem box12112_14_gram169_run0_eq : (box12112_14_gram168_left.bind (run row12112Orientation.signs 32 0xa0515021a150215051baa0b8a8b5b1a5a194b863b5635163b063b3729172806260526532b1327132a150a0b89286a8b57285926575837283b563b2635163b063865395825382b0825082b3728062b8328632)) = box12112_14_gram169_run0 := by decide +kernel

private def box12112_14_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram169_run0.bind (run row12112Orientation.signs 9 0xa0515021a150215051baa0b8a8b5b1a5a194))).map Grid.toRows)
private def box12112_14_gram169_run32 : Option (Grid 12) := box12112_14_gram169_run32Rows.map Grid.ofRows
private theorem box12112_14_gram169_run32_eq : (box12112_14_gram169_run0.bind (run row12112Orientation.signs 9 0xa0515021a150215051baa0b8a8b5b1a5a194)) = box12112_14_gram169_run32 := by decide +kernel

private theorem box12112_14_gram169_run : box12112_14_gram168_left.bind (run row12112Orientation.signs 41 0xa0515021a150215051baa0b8a8b5b1a5a194b863b5635163b063b3729172806260526532b1327132a150a0b89286a8b57285926575837283b563b2635163b063865395825382b0825082b3728062b8328632) = box12112_14_gram169_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xa0515021a150215051baa0b8a8b5b1a5a194b863b5635163b063b3729172806260526532b1327132a150a0b89286a8b57285926575837283b563b2635163b063865395825382b0825082b3728062b8328632 box12112_14_gram169_run0_eq (box12112_14_gram169_run32_eq)

def box12112_14_gram169 : Tree 12 := .close 41 0xa0515021a150215051baa0b8a8b5b1a5a194b863b5635163b063b3729172806260526532b1327132a150a0b89286a8b57285926575837283b563b2635163b063865395825382b0825082b3728062b8328632
private theorem box12112_14_gram169_checked : box12112_14_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram168_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram169_run (by decide +kernel)

private def box12112_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram168_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4636453b432431054bab432b13242314031431043b24251405154bab4324251431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372))).map Grid.toRows)
private def box12112_14_gram170_run0 : Option (Grid 12) := box12112_14_gram170_run0Rows.map Grid.ofRows
private theorem box12112_14_gram170_run0_eq : (box12112_14_gram168_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4636453b432431054bab432b13242314031431043b24251405154bab4324251431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372)) = box12112_14_gram170_run0 := by decide +kernel

private def box12112_14_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram170_run0.bind (run row12112Orientation.signs 2 0xb1a4a154))).map Grid.toRows)
private def box12112_14_gram170_run32 : Option (Grid 12) := box12112_14_gram170_run32Rows.map Grid.ofRows
private theorem box12112_14_gram170_run32_eq : (box12112_14_gram170_run0.bind (run row12112Orientation.signs 2 0xb1a4a154)) = box12112_14_gram170_run32 := by decide +kernel

private theorem box12112_14_gram170_run : box12112_14_gram168_right.bind (run row12112Orientation.signs 34 0xb1a4a154b4636453b432431054bab432b13242314031431043b24251405154bab4324251431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372) = box12112_14_gram170_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a4a154b4636453b432431054bab432b13242314031431043b24251405154bab4324251431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372 box12112_14_gram170_run0_eq (box12112_14_gram170_run32_eq)

def box12112_14_gram170 : Tree 12 := .close 34 0xb1a4a154b4636453b432431054bab432b13242314031431043b24251405154bab4324251431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372
private theorem box12112_14_gram170_checked : box12112_14_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram168_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram170_run (by decide +kernel)

def box12112_14_gram168 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b165b263b372a05272857563b263865350627632653261326032 2 8 (-171793892884060) box12112_14_gram169 box12112_14_gram170
private theorem box12112_14_gram168_checked : box12112_14_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram162_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram168_run box12112_14_gram168_left_eq box12112_14_gram168_right_eq box12112_14_gram169_checked box12112_14_gram170_checked

def box12112_14_gram162 : Tree 12 := .split 4 0x4210728351322130 3 6 (3140040204500) box12112_14_gram163 box12112_14_gram168
private theorem box12112_14_gram162_checked : box12112_14_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram161_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram162_run box12112_14_gram162_left_eq box12112_14_gram162_right_eq box12112_14_gram163_checked box12112_14_gram168_checked

private def box12112_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram161_right.bind (run row12112Orientation.signs 17 0x61946481819684916198819691838653936281528632653281326132513292712130))).map Grid.toRows)
private def box12112_14_gram171_run0 : Option (Grid 12) := box12112_14_gram171_run0Rows.map Grid.ofRows
private theorem box12112_14_gram171_run0_eq : (box12112_14_gram161_right.bind (run row12112Orientation.signs 17 0x61946481819684916198819691838653936281528632653281326132513292712130)) = box12112_14_gram171_run0 := by decide +kernel

private theorem box12112_14_gram171_run : box12112_14_gram161_right.bind (run row12112Orientation.signs 17 0x61946481819684916198819691838653936281528632653281326132513292712130) = box12112_14_gram171_run0 :=
  box12112_14_gram171_run0_eq

def box12112_14_gram171 : Tree 12 := .close 17 0x61946481819684916198819691838653936281528632653281326132513292712130
private theorem box12112_14_gram171_checked : box12112_14_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram161_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram171_run (by decide +kernel)

def box12112_14_gram161 : Tree 12 := .split 1 0x7285 2 3 (34436098497092) box12112_14_gram162 box12112_14_gram171
private theorem box12112_14_gram161_checked : box12112_14_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram159_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram161_run box12112_14_gram161_left_eq box12112_14_gram161_right_eq box12112_14_gram162_checked box12112_14_gram171_checked

def box12112_14_gram159 : Tree 12 := .split 5 0x75635163516265326132 2 8 (-183382146069543) box12112_14_gram160 box12112_14_gram161
private theorem box12112_14_gram159_checked : box12112_14_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram141_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram159_run box12112_14_gram159_left_eq box12112_14_gram159_right_eq box12112_14_gram160_checked box12112_14_gram161_checked

def box12112_14_gram141 : Tree 12 := .split 3 0x763272832130 3 6 (-8825760515265) box12112_14_gram142 box12112_14_gram159
private theorem box12112_14_gram141_checked : box12112_14_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram140_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram141_run box12112_14_gram141_left_eq box12112_14_gram141_right_eq box12112_14_gram142_checked box12112_14_gram159_checked

private def box12112_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram140_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_14_gram172_run0 : Option (Grid 12) := box12112_14_gram172_run0Rows.map Grid.ofRows
private theorem box12112_14_gram172_run0_eq : (box12112_14_gram140_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_14_gram172_run0 := by decide +kernel

private theorem box12112_14_gram172_run : box12112_14_gram140_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_14_gram172_run0 :=
  box12112_14_gram172_run0_eq

def box12112_14_gram172 : Tree 12 := .close 1 0x8032
private theorem box12112_14_gram172_checked : box12112_14_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram140_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram172_run (by decide +kernel)

def box12112_14_gram140 : Tree 12 := .split 0 0x0 2 3 (47725595521405) box12112_14_gram141 box12112_14_gram172
theorem box12112_14_gram140_checked : box12112_14_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram139_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram140_run box12112_14_gram140_left_eq box12112_14_gram140_right_eq box12112_14_gram141_checked box12112_14_gram172_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

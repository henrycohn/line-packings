module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_15_gram142_run : box12112_15_gram141_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram141_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram141_left

private def box12112_15_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram141_left 0 0 2 3 (47701517836434) false).map Grid.toRows)
private def box12112_15_gram142_left : Option (Grid 12) := box12112_15_gram142_leftRows.map Grid.ofRows
private theorem box12112_15_gram142_left_eq : splitChild? row12112Orientation.signs box12112_15_gram141_left 0 0 2 3 (47701517836434) false = box12112_15_gram142_left := by decide +kernel

private def box12112_15_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram141_left 0 0 2 3 (47701517836434) true).map Grid.toRows)
private def box12112_15_gram142_right : Option (Grid 12) := box12112_15_gram142_rightRows.map Grid.ofRows
private theorem box12112_15_gram142_right_eq : splitChild? row12112Orientation.signs box12112_15_gram141_left 0 0 2 3 (47701517836434) true = box12112_15_gram142_right := by decide +kernel

private def box12112_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram142_left.bind (run row12112Orientation.signs 3 0x763272832130))).map Grid.toRows)
private def box12112_15_gram143_run0 : Option (Grid 12) := box12112_15_gram143_run0Rows.map Grid.ofRows
private theorem box12112_15_gram143_run0_eq : (box12112_15_gram142_left.bind (run row12112Orientation.signs 3 0x763272832130)) = box12112_15_gram143_run0 := by decide +kernel

private theorem box12112_15_gram143_run : box12112_15_gram142_left.bind (run row12112Orientation.signs 3 0x763272832130) = box12112_15_gram143_run0 :=
  box12112_15_gram143_run0_eq

private def box12112_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram143_run0 0 0 3 6 (-8386604537509) false).map Grid.toRows)
private def box12112_15_gram143_left : Option (Grid 12) := box12112_15_gram143_leftRows.map Grid.ofRows
private theorem box12112_15_gram143_left_eq : splitChild? row12112Orientation.signs box12112_15_gram143_run0 0 0 3 6 (-8386604537509) false = box12112_15_gram143_left := by decide +kernel

private def box12112_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram143_run0 0 0 3 6 (-8386604537509) true).map Grid.toRows)
private def box12112_15_gram143_right : Option (Grid 12) := box12112_15_gram143_rightRows.map Grid.ofRows
private theorem box12112_15_gram143_right_eq : splitChild? row12112Orientation.signs box12112_15_gram143_run0 0 0 3 6 (-8386604537509) true = box12112_15_gram143_right := by decide +kernel

private def box12112_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram143_left.bind (run row12112Orientation.signs 7 0x7563867351635162763265326132))).map Grid.toRows)
private def box12112_15_gram144_run0 : Option (Grid 12) := box12112_15_gram144_run0Rows.map Grid.ofRows
private theorem box12112_15_gram144_run0_eq : (box12112_15_gram143_left.bind (run row12112Orientation.signs 7 0x7563867351635162763265326132)) = box12112_15_gram144_run0 := by decide +kernel

private theorem box12112_15_gram144_run : box12112_15_gram143_left.bind (run row12112Orientation.signs 7 0x7563867351635162763265326132) = box12112_15_gram144_run0 :=
  box12112_15_gram144_run0_eq

private def box12112_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram144_run0 0 0 2 8 (-183611521031369) false).map Grid.toRows)
private def box12112_15_gram144_left : Option (Grid 12) := box12112_15_gram144_leftRows.map Grid.ofRows
private theorem box12112_15_gram144_left_eq : splitChild? row12112Orientation.signs box12112_15_gram144_run0 0 0 2 8 (-183611521031369) false = box12112_15_gram144_left := by decide +kernel

private def box12112_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram144_run0 0 0 2 8 (-183611521031369) true).map Grid.toRows)
private def box12112_15_gram144_right : Option (Grid 12) := box12112_15_gram144_rightRows.map Grid.ofRows
private theorem box12112_15_gram144_right_eq : splitChild? row12112Orientation.signs box12112_15_gram144_run0 0 0 2 8 (-183611521031369) true = box12112_15_gram144_right := by decide +kernel

private def box12112_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram144_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_15_gram145_run0 : Option (Grid 12) := box12112_15_gram145_run0Rows.map Grid.ofRows
private theorem box12112_15_gram145_run0_eq : (box12112_15_gram144_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_15_gram145_run0 := by decide +kernel

private theorem box12112_15_gram145_run : box12112_15_gram144_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_15_gram145_run0 :=
  box12112_15_gram145_run0_eq

def box12112_15_gram145 : Tree 12 := .close 1 0x8120
private theorem box12112_15_gram145_checked : box12112_15_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram144_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram145_run (by decide +kernel)

private theorem box12112_15_gram146_run : box12112_15_gram144_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram144_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram144_right

private def box12112_15_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram144_right 0 0 2 3 (34695046664777) false).map Grid.toRows)
private def box12112_15_gram146_left : Option (Grid 12) := box12112_15_gram146_leftRows.map Grid.ofRows
private theorem box12112_15_gram146_left_eq : splitChild? row12112Orientation.signs box12112_15_gram144_right 0 0 2 3 (34695046664777) false = box12112_15_gram146_left := by decide +kernel

private def box12112_15_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram144_right 0 0 2 3 (34695046664777) true).map Grid.toRows)
private def box12112_15_gram146_right : Option (Grid 12) := box12112_15_gram146_rightRows.map Grid.ofRows
private theorem box12112_15_gram146_right_eq : splitChild? row12112Orientation.signs box12112_15_gram144_right 0 0 2 3 (34695046664777) true = box12112_15_gram146_right := by decide +kernel

private def box12112_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram146_left.bind (run row12112Orientation.signs 5 0x92717285728386322130))).map Grid.toRows)
private def box12112_15_gram147_run0 : Option (Grid 12) := box12112_15_gram147_run0Rows.map Grid.ofRows
private theorem box12112_15_gram147_run0_eq : (box12112_15_gram146_left.bind (run row12112Orientation.signs 5 0x92717285728386322130)) = box12112_15_gram147_run0 := by decide +kernel

private theorem box12112_15_gram147_run : box12112_15_gram146_left.bind (run row12112Orientation.signs 5 0x92717285728386322130) = box12112_15_gram147_run0 :=
  box12112_15_gram147_run0_eq

private def box12112_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram147_run0 0 0 3 6 (-20338269811481) false).map Grid.toRows)
private def box12112_15_gram147_left : Option (Grid 12) := box12112_15_gram147_leftRows.map Grid.ofRows
private theorem box12112_15_gram147_left_eq : splitChild? row12112Orientation.signs box12112_15_gram147_run0 0 0 3 6 (-20338269811481) false = box12112_15_gram147_left := by decide +kernel

private def box12112_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram147_run0 0 0 3 6 (-20338269811481) true).map Grid.toRows)
private def box12112_15_gram147_right : Option (Grid 12) := box12112_15_gram147_rightRows.map Grid.ofRows
private theorem box12112_15_gram147_right_eq : splitChild? row12112Orientation.signs box12112_15_gram147_run0 0 0 3 6 (-20338269811481) true = box12112_15_gram147_right := by decide +kernel

private def box12112_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram147_left.bind (run row12112Orientation.signs 2 0x93626132))).map Grid.toRows)
private def box12112_15_gram148_run0 : Option (Grid 12) := box12112_15_gram148_run0Rows.map Grid.ofRows
private theorem box12112_15_gram148_run0_eq : (box12112_15_gram147_left.bind (run row12112Orientation.signs 2 0x93626132)) = box12112_15_gram148_run0 := by decide +kernel

private theorem box12112_15_gram148_run : box12112_15_gram147_left.bind (run row12112Orientation.signs 2 0x93626132) = box12112_15_gram148_run0 :=
  box12112_15_gram148_run0_eq

private def box12112_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram148_run0 0 0 2 8 (-172045596350066) false).map Grid.toRows)
private def box12112_15_gram148_left : Option (Grid 12) := box12112_15_gram148_leftRows.map Grid.ofRows
private theorem box12112_15_gram148_left_eq : splitChild? row12112Orientation.signs box12112_15_gram148_run0 0 0 2 8 (-172045596350066) false = box12112_15_gram148_left := by decide +kernel

private def box12112_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram148_run0 0 0 2 8 (-172045596350066) true).map Grid.toRows)
private def box12112_15_gram148_right : Option (Grid 12) := box12112_15_gram148_rightRows.map Grid.ofRows
private theorem box12112_15_gram148_right_eq : splitChild? row12112Orientation.signs box12112_15_gram148_run0 0 0 2 8 (-172045596350066) true = box12112_15_gram148_right := by decide +kernel

private def box12112_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram148_left.bind (run row12112Orientation.signs 32 0x72a442a374834263a253a37274326481a2514231a721a3214321a3204398a3b79365748342639582b372a172643284914361a2514251a051a7214210819692869176a28592857285a19471635163216386537532653243916197b376917676837283918353825082863281328032))).map Grid.toRows)
private def box12112_15_gram149_run0 : Option (Grid 12) := box12112_15_gram149_run0Rows.map Grid.ofRows
private theorem box12112_15_gram149_run0_eq : (box12112_15_gram148_left.bind (run row12112Orientation.signs 32 0x72a442a374834263a253a37274326481a2514231a721a3214321a3204398a3b79365748342639582b372a172643284914361a2514251a051a7214210819692869176a28592857285a19471635163216386537532653243916197b376917676837283918353825082863281328032)) = box12112_15_gram149_run0 := by decide +kernel

private def box12112_15_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram149_run0.bind (run row12112Orientation.signs 23 0x72a442a374834263a253a37274326481a2514231a721a3214321a3204398a3b79365748342639582b372a1726432))).map Grid.toRows)
private def box12112_15_gram149_run32 : Option (Grid 12) := box12112_15_gram149_run32Rows.map Grid.ofRows
private theorem box12112_15_gram149_run32_eq : (box12112_15_gram149_run0.bind (run row12112Orientation.signs 23 0x72a442a374834263a253a37274326481a2514231a721a3214321a3204398a3b79365748342639582b372a1726432)) = box12112_15_gram149_run32 := by decide +kernel

private theorem box12112_15_gram149_run : box12112_15_gram148_left.bind (run row12112Orientation.signs 55 0x72a442a374834263a253a37274326481a2514231a721a3214321a3204398a3b79365748342639582b372a172643284914361a2514251a051a7214210819692869176a28592857285a19471635163216386537532653243916197b376917676837283918353825082863281328032) = box12112_15_gram149_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x72a442a374834263a253a37274326481a2514231a721a3214321a3204398a3b79365748342639582b372a172643284914361a2514251a051a7214210819692869176a28592857285a19471635163216386537532653243916197b376917676837283918353825082863281328032 box12112_15_gram149_run0_eq (box12112_15_gram149_run32_eq)

def box12112_15_gram149 : Tree 12 := .close 55 0x72a442a374834263a253a37274326481a2514231a721a3214321a3204398a3b79365748342639582b372a172643284914361a2514251a051a7214210819692869176a28592857285a19471635163216386537532653243916197b376917676837283918353825082863281328032
private theorem box12112_15_gram149_checked : box12112_15_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram148_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram149_run (by decide +kernel)

private def box12112_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram148_right.bind (run row12112Orientation.signs 3 0x728575325082))).map Grid.toRows)
private def box12112_15_gram150_run0 : Option (Grid 12) := box12112_15_gram150_run0Rows.map Grid.ofRows
private theorem box12112_15_gram150_run0_eq : (box12112_15_gram148_right.bind (run row12112Orientation.signs 3 0x728575325082)) = box12112_15_gram150_run0 := by decide +kernel

private theorem box12112_15_gram150_run : box12112_15_gram148_right.bind (run row12112Orientation.signs 3 0x728575325082) = box12112_15_gram150_run0 :=
  box12112_15_gram150_run0_eq

private def box12112_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram150_run0 0 0 2 3 (28191811078948) false).map Grid.toRows)
private def box12112_15_gram150_left : Option (Grid 12) := box12112_15_gram150_leftRows.map Grid.ofRows
private theorem box12112_15_gram150_left_eq : splitChild? row12112Orientation.signs box12112_15_gram150_run0 0 0 2 3 (28191811078948) false = box12112_15_gram150_left := by decide +kernel

private def box12112_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram150_run0 0 0 2 3 (28191811078948) true).map Grid.toRows)
private def box12112_15_gram150_right : Option (Grid 12) := box12112_15_gram150_rightRows.map Grid.ofRows
private theorem box12112_15_gram150_right_eq : splitChild? row12112Orientation.signs box12112_15_gram150_run0 0 0 2 3 (28191811078948) true = box12112_15_gram150_right := by decide +kernel

private def box12112_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram150_left.bind (run row12112Orientation.signs 14 0xb3767285763275327132728572839172865286327532653280322130))).map Grid.toRows)
private def box12112_15_gram151_run0 : Option (Grid 12) := box12112_15_gram151_run0Rows.map Grid.ofRows
private theorem box12112_15_gram151_run0_eq : (box12112_15_gram150_left.bind (run row12112Orientation.signs 14 0xb3767285763275327132728572839172865286327532653280322130)) = box12112_15_gram151_run0 := by decide +kernel

private theorem box12112_15_gram151_run : box12112_15_gram150_left.bind (run row12112Orientation.signs 14 0xb3767285763275327132728572839172865286327532653280322130) = box12112_15_gram151_run0 :=
  box12112_15_gram151_run0_eq

private def box12112_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram151_run0 0 0 3 6 (-26314102448467) false).map Grid.toRows)
private def box12112_15_gram151_left : Option (Grid 12) := box12112_15_gram151_leftRows.map Grid.ofRows
private theorem box12112_15_gram151_left_eq : splitChild? row12112Orientation.signs box12112_15_gram151_run0 0 0 3 6 (-26314102448467) false = box12112_15_gram151_left := by decide +kernel

private def box12112_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram151_run0 0 0 3 6 (-26314102448467) true).map Grid.toRows)
private def box12112_15_gram151_right : Option (Grid 12) := box12112_15_gram151_rightRows.map Grid.ofRows
private theorem box12112_15_gram151_right_eq : splitChild? row12112Orientation.signs box12112_15_gram151_run0 0 0 3 6 (-26314102448467) true = box12112_15_gram151_right := by decide +kernel

private def box12112_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram151_left.bind (run row12112Orientation.signs 32 0x543243616431432154ba619742969783b56343b2b372b4329271b36164514251645054ba619742969176b1a59365b563b26351639582b372b432b132713292716480431042104398b263b163b3724081b2632163b3728491b2638163b372619791769783b263b372713240314398619791769365a194b2639582927161979286b37691767683506286327632653261326032))).map Grid.toRows)
private def box12112_15_gram152_run0 : Option (Grid 12) := box12112_15_gram152_run0Rows.map Grid.ofRows
private theorem box12112_15_gram152_run0_eq : (box12112_15_gram151_left.bind (run row12112Orientation.signs 32 0x543243616431432154ba619742969783b56343b2b372b4329271b36164514251645054ba619742969176b1a59365b563b26351639582b372b432b132713292716480431042104398b263b163b3724081b2632163b3728491b2638163b372619791769783b263b372713240314398619791769365a194b2639582927161979286b37691767683506286327632653261326032)) = box12112_15_gram152_run0 := by decide +kernel

private def box12112_15_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram152_run0.bind (run row12112Orientation.signs 32 0x543243616431432154ba619742969783b56343b2b372b4329271b36164514251645054ba619742969176b1a59365b563b26351639582b372b432b132713292716480431042104398b263b163b3724081b263))).map Grid.toRows)
private def box12112_15_gram152_run32 : Option (Grid 12) := box12112_15_gram152_run32Rows.map Grid.ofRows
private theorem box12112_15_gram152_run32_eq : (box12112_15_gram152_run0.bind (run row12112Orientation.signs 32 0x543243616431432154ba619742969783b56343b2b372b4329271b36164514251645054ba619742969176b1a59365b563b26351639582b372b432b132713292716480431042104398b263b163b3724081b263)) = box12112_15_gram152_run32 := by decide +kernel

private def box12112_15_gram152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram152_run32.bind (run row12112Orientation.signs 9 0x543243616431432154ba619742969783b563))).map Grid.toRows)
private def box12112_15_gram152_run64 : Option (Grid 12) := box12112_15_gram152_run64Rows.map Grid.ofRows
private theorem box12112_15_gram152_run64_eq : (box12112_15_gram152_run32.bind (run row12112Orientation.signs 9 0x543243616431432154ba619742969783b563)) = box12112_15_gram152_run64 := by decide +kernel

private theorem box12112_15_gram152_run : box12112_15_gram151_left.bind (run row12112Orientation.signs 73 0x543243616431432154ba619742969783b56343b2b372b4329271b36164514251645054ba619742969176b1a59365b563b26351639582b372b432b132713292716480431042104398b263b163b3724081b2632163b3728491b2638163b372619791769783b263b372713240314398619791769365a194b2639582927161979286b37691767683506286327632653261326032) = box12112_15_gram152_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0x543243616431432154ba619742969783b56343b2b372b4329271b36164514251645054ba619742969176b1a59365b563b26351639582b372b432b132713292716480431042104398b263b163b3724081b2632163b3728491b2638163b372619791769783b263b372713240314398619791769365a194b2639582927161979286b37691767683506286327632653261326032 box12112_15_gram152_run0_eq (run_from_eq row12112Orientation.signs 32 9 0x543243616431432154ba619742969783b56343b2b372b4329271b36164514251645054ba619742969176b1a59365b563b26351639582b372b432b132713292716480431042104398b263b163b3724081b263 box12112_15_gram152_run32_eq (box12112_15_gram152_run64_eq))

def box12112_15_gram152 : Tree 12 := .close 73 0x543243616431432154ba619742969783b56343b2b372b4329271b36164514251645054ba619742969176b1a59365b563b26351639582b372b432b132713292716480431042104398b263b163b3724081b2632163b3728491b2638163b372619791769783b263b372713240314398619791769365a194b2639582927161979286b37691767683506286327632653261326032
private theorem box12112_15_gram152_checked : box12112_15_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram151_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram152_run (by decide +kernel)

private def box12112_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram151_right.bind (run row12112Orientation.signs 32 0xba63a653b372a352a632a2b1b321a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285a194b563b263b063b372a172b132b032b871a051a72151ba9176a8b5b1a5a285a1949783b863b563b263b16381635163b372b13261979176a8b5b863b563b263b163b372619793659783b2639582b3727132703292719176728593657563b2639582b372927192867683b263506286527632653261326032))).map Grid.toRows)
private def box12112_15_gram153_run0 : Option (Grid 12) := box12112_15_gram153_run0Rows.map Grid.ofRows
private theorem box12112_15_gram153_run0_eq : (box12112_15_gram151_right.bind (run row12112Orientation.signs 32 0xba63a653b372a352a632a2b1b321a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285a194b563b263b063b372a172b132b032b871a051a72151ba9176a8b5b1a5a285a1949783b863b563b263b16381635163b372b13261979176a8b5b863b563b263b163b372619793659783b2639582b3727132703292719176728593657563b2639582b372927192867683b263506286527632653261326032)) = box12112_15_gram153_run0 := by decide +kernel

private def box12112_15_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram153_run0.bind (run row12112Orientation.signs 32 0xba63a653b372a352a632a2b1b321a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285a194b563b263b063b372a172b132b032b871a051a72151ba9176a8b5b1a5a285a1949783b863b563b263b16381635163b372b13261979176))).map Grid.toRows)
private def box12112_15_gram153_run32 : Option (Grid 12) := box12112_15_gram153_run32Rows.map Grid.ofRows
private theorem box12112_15_gram153_run32_eq : (box12112_15_gram153_run0.bind (run row12112Orientation.signs 32 0xba63a653b372a352a632a2b1b321a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285a194b563b263b063b372a172b132b032b871a051a72151ba9176a8b5b1a5a285a1949783b863b563b263b16381635163b372b13261979176)) = box12112_15_gram153_run32 := by decide +kernel

private def box12112_15_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram153_run32.bind (run row12112Orientation.signs 13 0xba63a653b372a352a632a2b1b321a321a150a31051baa0b8a3b7))).map Grid.toRows)
private def box12112_15_gram153_run64 : Option (Grid 12) := box12112_15_gram153_run64Rows.map Grid.ofRows
private theorem box12112_15_gram153_run64_eq : (box12112_15_gram153_run32.bind (run row12112Orientation.signs 13 0xba63a653b372a352a632a2b1b321a321a150a31051baa0b8a3b7)) = box12112_15_gram153_run64 := by decide +kernel

private theorem box12112_15_gram153_run : box12112_15_gram151_right.bind (run row12112Orientation.signs 77 0xba63a653b372a352a632a2b1b321a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285a194b563b263b063b372a172b132b032b871a051a72151ba9176a8b5b1a5a285a1949783b863b563b263b16381635163b372b13261979176a8b5b863b563b263b163b372619793659783b2639582b3727132703292719176728593657563b2639582b372927192867683b263506286527632653261326032) = box12112_15_gram153_run64 :=
  run_from_eq row12112Orientation.signs 32 45 0xba63a653b372a352a632a2b1b321a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285a194b563b263b063b372a172b132b032b871a051a72151ba9176a8b5b1a5a285a1949783b863b563b263b16381635163b372b13261979176a8b5b863b563b263b163b372619793659783b2639582b3727132703292719176728593657563b2639582b372927192867683b263506286527632653261326032 box12112_15_gram153_run0_eq (run_from_eq row12112Orientation.signs 32 13 0xba63a653b372a352a632a2b1b321a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285a194b563b263b063b372a172b132b032b871a051a72151ba9176a8b5b1a5a285a1949783b863b563b263b16381635163b372b13261979176 box12112_15_gram153_run32_eq (box12112_15_gram153_run64_eq))

def box12112_15_gram153 : Tree 12 := .close 77 0xba63a653b372a352a632a2b1b321a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285a194b563b263b063b372a172b132b032b871a051a72151ba9176a8b5b1a5a285a1949783b863b563b263b16381635163b372b13261979176a8b5b863b563b263b163b372619793659783b2639582b3727132703292719176728593657563b2639582b372927192867683b263506286527632653261326032
private theorem box12112_15_gram153_checked : box12112_15_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram151_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram153_run (by decide +kernel)

def box12112_15_gram151 : Tree 12 := .split 14 0xb3767285763275327132728572839172865286327532653280322130 3 6 (-26314102448467) box12112_15_gram152 box12112_15_gram153
private theorem box12112_15_gram151_checked : box12112_15_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram150_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram151_run box12112_15_gram151_left_eq box12112_15_gram151_right_eq box12112_15_gram152_checked box12112_15_gram153_checked

private def box12112_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram150_right.bind (run row12112Orientation.signs 12 0x623161988196918393628652863265328132613292712130))).map Grid.toRows)
private def box12112_15_gram154_run0 : Option (Grid 12) := box12112_15_gram154_run0Rows.map Grid.ofRows
private theorem box12112_15_gram154_run0_eq : (box12112_15_gram150_right.bind (run row12112Orientation.signs 12 0x623161988196918393628652863265328132613292712130)) = box12112_15_gram154_run0 := by decide +kernel

private theorem box12112_15_gram154_run : box12112_15_gram150_right.bind (run row12112Orientation.signs 12 0x623161988196918393628652863265328132613292712130) = box12112_15_gram154_run0 :=
  box12112_15_gram154_run0_eq

def box12112_15_gram154 : Tree 12 := .close 12 0x623161988196918393628652863265328132613292712130
private theorem box12112_15_gram154_checked : box12112_15_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram150_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram154_run (by decide +kernel)

def box12112_15_gram150 : Tree 12 := .split 3 0x728575325082 2 3 (28191811078948) box12112_15_gram151 box12112_15_gram154
private theorem box12112_15_gram150_checked : box12112_15_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram148_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram150_run box12112_15_gram150_left_eq box12112_15_gram150_right_eq box12112_15_gram151_checked box12112_15_gram154_checked

def box12112_15_gram148 : Tree 12 := .split 2 0x93626132 2 8 (-172045596350066) box12112_15_gram149 box12112_15_gram150
private theorem box12112_15_gram148_checked : box12112_15_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram147_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram148_run box12112_15_gram148_left_eq box12112_15_gram148_right_eq box12112_15_gram149_checked box12112_15_gram150_checked

private def box12112_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram147_right.bind (run row12112Orientation.signs 5 0x76839362506265326132))).map Grid.toRows)
private def box12112_15_gram155_run0 : Option (Grid 12) := box12112_15_gram155_run0Rows.map Grid.ofRows
private theorem box12112_15_gram155_run0_eq : (box12112_15_gram147_right.bind (run row12112Orientation.signs 5 0x76839362506265326132)) = box12112_15_gram155_run0 := by decide +kernel

private theorem box12112_15_gram155_run : box12112_15_gram147_right.bind (run row12112Orientation.signs 5 0x76839362506265326132) = box12112_15_gram155_run0 :=
  box12112_15_gram155_run0_eq

private def box12112_15_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram155_run0 0 0 2 8 (-172045596350066) false).map Grid.toRows)
private def box12112_15_gram155_left : Option (Grid 12) := box12112_15_gram155_leftRows.map Grid.ofRows
private theorem box12112_15_gram155_left_eq : splitChild? row12112Orientation.signs box12112_15_gram155_run0 0 0 2 8 (-172045596350066) false = box12112_15_gram155_left := by decide +kernel

private def box12112_15_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram155_run0 0 0 2 8 (-172045596350066) true).map Grid.toRows)
private def box12112_15_gram155_right : Option (Grid 12) := box12112_15_gram155_rightRows.map Grid.ofRows
private theorem box12112_15_gram155_right_eq : splitChild? row12112Orientation.signs box12112_15_gram155_run0 0 0 2 8 (-172045596350066) true = box12112_15_gram155_right := by decide +kernel

private def box12112_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram155_left.bind (run row12112Orientation.signs 32 0x72a442a374834263a253a372a732a251a321432184904280a32043984296a194a1726481408192719071a251a051a9418490a3b793659065516321639582b372a1729172713270328491927140519031a721619781969286b3769176a2857285a8759365a1948163516321638653a7b295827632753265327132619792869176928572857683758372839183b26353825082863281328032))).map Grid.toRows)
private def box12112_15_gram156_run0 : Option (Grid 12) := box12112_15_gram156_run0Rows.map Grid.ofRows
private theorem box12112_15_gram156_run0_eq : (box12112_15_gram155_left.bind (run row12112Orientation.signs 32 0x72a442a374834263a253a372a732a251a321432184904280a32043984296a194a1726481408192719071a251a051a9418490a3b793659065516321639582b372a1729172713270328491927140519031a721619781969286b3769176a2857285a8759365a1948163516321638653a7b295827632753265327132619792869176928572857683758372839183b26353825082863281328032)) = box12112_15_gram156_run0 := by decide +kernel

private def box12112_15_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram156_run0.bind (run row12112Orientation.signs 32 0x72a442a374834263a253a372a732a251a321432184904280a32043984296a194a1726481408192719071a251a051a9418490a3b793659065516321639582b372a1729172713270328491927140519031a721619781969286))).map Grid.toRows)
private def box12112_15_gram156_run32 : Option (Grid 12) := box12112_15_gram156_run32Rows.map Grid.ofRows
private theorem box12112_15_gram156_run32_eq : (box12112_15_gram156_run0.bind (run row12112Orientation.signs 32 0x72a442a374834263a253a372a732a251a321432184904280a32043984296a194a1726481408192719071a251a051a9418490a3b793659065516321639582b372a1729172713270328491927140519031a721619781969286)) = box12112_15_gram156_run32 := by decide +kernel

private def box12112_15_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram156_run32.bind (run row12112Orientation.signs 12 0x72a442a374834263a253a372a732a251a321432184904280))).map Grid.toRows)
private def box12112_15_gram156_run64 : Option (Grid 12) := box12112_15_gram156_run64Rows.map Grid.ofRows
private theorem box12112_15_gram156_run64_eq : (box12112_15_gram156_run32.bind (run row12112Orientation.signs 12 0x72a442a374834263a253a372a732a251a321432184904280)) = box12112_15_gram156_run64 := by decide +kernel

private theorem box12112_15_gram156_run : box12112_15_gram155_left.bind (run row12112Orientation.signs 76 0x72a442a374834263a253a372a732a251a321432184904280a32043984296a194a1726481408192719071a251a051a9418490a3b793659065516321639582b372a1729172713270328491927140519031a721619781969286b3769176a2857285a8759365a1948163516321638653a7b295827632753265327132619792869176928572857683758372839183b26353825082863281328032) = box12112_15_gram156_run64 :=
  run_from_eq row12112Orientation.signs 32 44 0x72a442a374834263a253a372a732a251a321432184904280a32043984296a194a1726481408192719071a251a051a9418490a3b793659065516321639582b372a1729172713270328491927140519031a721619781969286b3769176a2857285a8759365a1948163516321638653a7b295827632753265327132619792869176928572857683758372839183b26353825082863281328032 box12112_15_gram156_run0_eq (run_from_eq row12112Orientation.signs 32 12 0x72a442a374834263a253a372a732a251a321432184904280a32043984296a194a1726481408192719071a251a051a9418490a3b793659065516321639582b372a1729172713270328491927140519031a721619781969286 box12112_15_gram156_run32_eq (box12112_15_gram156_run64_eq))

def box12112_15_gram156 : Tree 12 := .close 76 0x72a442a374834263a253a372a732a251a321432184904280a32043984296a194a1726481408192719071a251a051a9418490a3b793659065516321639582b372a1729172713270328491927140519031a721619781969286b3769176a2857285a8759365a1948163516321638653a7b295827632753265327132619792869176928572857683758372839183b26353825082863281328032
private theorem box12112_15_gram156_checked : box12112_15_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram155_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram156_run (by decide +kernel)

private def box12112_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram155_right.bind (run row12112Orientation.signs 10 0xb376763272857532713272857532928650828652))).map Grid.toRows)
private def box12112_15_gram157_run0 : Option (Grid 12) := box12112_15_gram157_run0Rows.map Grid.ofRows
private theorem box12112_15_gram157_run0_eq : (box12112_15_gram155_right.bind (run row12112Orientation.signs 10 0xb376763272857532713272857532928650828652)) = box12112_15_gram157_run0 := by decide +kernel

private theorem box12112_15_gram157_run : box12112_15_gram155_right.bind (run row12112Orientation.signs 10 0xb376763272857532713272857532928650828652) = box12112_15_gram157_run0 :=
  box12112_15_gram157_run0_eq

private def box12112_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram157_run0 0 0 2 3 (28191811078948) false).map Grid.toRows)
private def box12112_15_gram157_left : Option (Grid 12) := box12112_15_gram157_leftRows.map Grid.ofRows
private theorem box12112_15_gram157_left_eq : splitChild? row12112Orientation.signs box12112_15_gram157_run0 0 0 2 3 (28191811078948) false = box12112_15_gram157_left := by decide +kernel

private def box12112_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram157_run0 0 0 2 3 (28191811078948) true).map Grid.toRows)
private def box12112_15_gram157_right : Option (Grid 12) := box12112_15_gram157_rightRows.map Grid.ofRows
private theorem box12112_15_gram157_right_eq : splitChild? row12112Orientation.signs box12112_15_gram157_run0 0 0 2 3 (28191811078948) true = box12112_15_gram157_right := by decide +kernel

private def box12112_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram157_left.bind (run row12112Orientation.signs 32 0x917491646154645374b243b2b432743274314231431054bab56343b2b372b43242514051431054bab563b263b3729172b43271324251405154bab563b263b372b263b3727285b263b3727532b263b3724210928672857283b26351638652863275326532613251322130))).map Grid.toRows)
private def box12112_15_gram158_run0 : Option (Grid 12) := box12112_15_gram158_run0Rows.map Grid.ofRows
private theorem box12112_15_gram158_run0_eq : (box12112_15_gram157_left.bind (run row12112Orientation.signs 32 0x917491646154645374b243b2b432743274314231431054bab56343b2b372b43242514051431054bab563b263b3729172b43271324251405154bab563b263b372b263b3727285b263b3727532b263b3724210928672857283b26351638652863275326532613251322130)) = box12112_15_gram158_run0 := by decide +kernel

private def box12112_15_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram158_run0.bind (run row12112Orientation.signs 21 0x917491646154645374b243b2b432743274314231431054bab56343b2b372b43242514051431054bab563))).map Grid.toRows)
private def box12112_15_gram158_run32 : Option (Grid 12) := box12112_15_gram158_run32Rows.map Grid.ofRows
private theorem box12112_15_gram158_run32_eq : (box12112_15_gram158_run0.bind (run row12112Orientation.signs 21 0x917491646154645374b243b2b432743274314231431054bab56343b2b372b43242514051431054bab563)) = box12112_15_gram158_run32 := by decide +kernel

private theorem box12112_15_gram158_run : box12112_15_gram157_left.bind (run row12112Orientation.signs 53 0x917491646154645374b243b2b432743274314231431054bab56343b2b372b43242514051431054bab563b263b3729172b43271324251405154bab563b263b372b263b3727285b263b3727532b263b3724210928672857283b26351638652863275326532613251322130) = box12112_15_gram158_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x917491646154645374b243b2b432743274314231431054bab56343b2b372b43242514051431054bab563b263b3729172b43271324251405154bab563b263b372b263b3727285b263b3727532b263b3724210928672857283b26351638652863275326532613251322130 box12112_15_gram158_run0_eq (box12112_15_gram158_run32_eq)

def box12112_15_gram158 : Tree 12 := .close 53 0x917491646154645374b243b2b432743274314231431054bab56343b2b372b43242514051431054bab563b263b3729172b43271324251405154bab563b263b372b263b3727285b263b3727532b263b3724210928672857283b26351638652863275326532613251322130
private theorem box12112_15_gram158_checked : box12112_15_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram157_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram158_run (by decide +kernel)

private def box12112_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram157_right.bind (run row12112Orientation.signs 25 0x9641643143214398619842968196648391839362869184914391927161988196928691839362863281327132613292712130))).map Grid.toRows)
private def box12112_15_gram159_run0 : Option (Grid 12) := box12112_15_gram159_run0Rows.map Grid.ofRows
private theorem box12112_15_gram159_run0_eq : (box12112_15_gram157_right.bind (run row12112Orientation.signs 25 0x9641643143214398619842968196648391839362869184914391927161988196928691839362863281327132613292712130)) = box12112_15_gram159_run0 := by decide +kernel

private theorem box12112_15_gram159_run : box12112_15_gram157_right.bind (run row12112Orientation.signs 25 0x9641643143214398619842968196648391839362869184914391927161988196928691839362863281327132613292712130) = box12112_15_gram159_run0 :=
  box12112_15_gram159_run0_eq

def box12112_15_gram159 : Tree 12 := .close 25 0x9641643143214398619842968196648391839362869184914391927161988196928691839362863281327132613292712130
private theorem box12112_15_gram159_checked : box12112_15_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram157_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram159_run (by decide +kernel)

def box12112_15_gram157 : Tree 12 := .split 10 0xb376763272857532713272857532928650828652 2 3 (28191811078948) box12112_15_gram158 box12112_15_gram159
private theorem box12112_15_gram157_checked : box12112_15_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram155_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram157_run box12112_15_gram157_left_eq box12112_15_gram157_right_eq box12112_15_gram158_checked box12112_15_gram159_checked

def box12112_15_gram155 : Tree 12 := .split 5 0x76839362506265326132 2 8 (-172045596350066) box12112_15_gram156 box12112_15_gram157
private theorem box12112_15_gram155_checked : box12112_15_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram147_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram155_run box12112_15_gram155_left_eq box12112_15_gram155_right_eq box12112_15_gram156_checked box12112_15_gram157_checked

def box12112_15_gram147 : Tree 12 := .split 5 0x92717285728386322130 3 6 (-20338269811481) box12112_15_gram148 box12112_15_gram155
private theorem box12112_15_gram147_checked : box12112_15_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram146_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram147_run box12112_15_gram147_left_eq box12112_15_gram147_right_eq box12112_15_gram148_checked box12112_15_gram155_checked

private def box12112_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram146_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130))).map Grid.toRows)
private def box12112_15_gram160_run0 : Option (Grid 12) := box12112_15_gram160_run0Rows.map Grid.ofRows
private theorem box12112_15_gram160_run0_eq : (box12112_15_gram146_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130)) = box12112_15_gram160_run0 := by decide +kernel

private theorem box12112_15_gram160_run : box12112_15_gram146_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130) = box12112_15_gram160_run0 :=
  box12112_15_gram160_run0_eq

def box12112_15_gram160 : Tree 12 := .close 11 0x61988196918393628152863281326132513292712130
private theorem box12112_15_gram160_checked : box12112_15_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram146_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram160_run (by decide +kernel)

def box12112_15_gram146 : Tree 12 := .split 0 0x0 2 3 (34695046664777) box12112_15_gram147 box12112_15_gram160
private theorem box12112_15_gram146_checked : box12112_15_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram144_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram146_run box12112_15_gram146_left_eq box12112_15_gram146_right_eq box12112_15_gram147_checked box12112_15_gram160_checked

def box12112_15_gram144 : Tree 12 := .split 7 0x7563867351635162763265326132 2 8 (-183611521031369) box12112_15_gram145 box12112_15_gram146
private theorem box12112_15_gram144_checked : box12112_15_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram143_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram144_run box12112_15_gram144_left_eq box12112_15_gram144_right_eq box12112_15_gram145_checked box12112_15_gram146_checked

private def box12112_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram143_right.bind (run row12112Orientation.signs 4 0x7563516265326132))).map Grid.toRows)
private def box12112_15_gram161_run0 : Option (Grid 12) := box12112_15_gram161_run0Rows.map Grid.ofRows
private theorem box12112_15_gram161_run0_eq : (box12112_15_gram143_right.bind (run row12112Orientation.signs 4 0x7563516265326132)) = box12112_15_gram161_run0 := by decide +kernel

private theorem box12112_15_gram161_run : box12112_15_gram143_right.bind (run row12112Orientation.signs 4 0x7563516265326132) = box12112_15_gram161_run0 :=
  box12112_15_gram161_run0_eq

private def box12112_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram161_run0 0 0 2 8 (-183611521031369) false).map Grid.toRows)
private def box12112_15_gram161_left : Option (Grid 12) := box12112_15_gram161_leftRows.map Grid.ofRows
private theorem box12112_15_gram161_left_eq : splitChild? row12112Orientation.signs box12112_15_gram161_run0 0 0 2 8 (-183611521031369) false = box12112_15_gram161_left := by decide +kernel

private def box12112_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram161_run0 0 0 2 8 (-183611521031369) true).map Grid.toRows)
private def box12112_15_gram161_right : Option (Grid 12) := box12112_15_gram161_rightRows.map Grid.ofRows
private theorem box12112_15_gram161_right_eq : splitChild? row12112Orientation.signs box12112_15_gram161_run0 0 0 2 8 (-183611521031369) true = box12112_15_gram161_right := by decide +kernel

private def box12112_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram161_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_15_gram162_run0 : Option (Grid 12) := box12112_15_gram162_run0Rows.map Grid.ofRows
private theorem box12112_15_gram162_run0_eq : (box12112_15_gram161_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_15_gram162_run0 := by decide +kernel

private theorem box12112_15_gram162_run : box12112_15_gram161_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_15_gram162_run0 :=
  box12112_15_gram162_run0_eq

def box12112_15_gram162 : Tree 12 := .close 1 0x8120
private theorem box12112_15_gram162_checked : box12112_15_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram161_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram162_run (by decide +kernel)

private def box12112_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram161_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_15_gram163_run0 : Option (Grid 12) := box12112_15_gram163_run0Rows.map Grid.ofRows
private theorem box12112_15_gram163_run0_eq : (box12112_15_gram161_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_15_gram163_run0 := by decide +kernel

private theorem box12112_15_gram163_run : box12112_15_gram161_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_15_gram163_run0 :=
  box12112_15_gram163_run0_eq

private def box12112_15_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram163_run0 0 0 2 3 (34695046664777) false).map Grid.toRows)
private def box12112_15_gram163_left : Option (Grid 12) := box12112_15_gram163_leftRows.map Grid.ofRows
private theorem box12112_15_gram163_left_eq : splitChild? row12112Orientation.signs box12112_15_gram163_run0 0 0 2 3 (34695046664777) false = box12112_15_gram163_left := by decide +kernel

private def box12112_15_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram163_run0 0 0 2 3 (34695046664777) true).map Grid.toRows)
private def box12112_15_gram163_right : Option (Grid 12) := box12112_15_gram163_rightRows.map Grid.ofRows
private theorem box12112_15_gram163_right_eq : splitChild? row12112Orientation.signs box12112_15_gram163_run0 0 0 2 3 (34695046664777) true = box12112_15_gram163_right := by decide +kernel

private def box12112_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram163_left.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_15_gram164_run0 : Option (Grid 12) := box12112_15_gram164_run0Rows.map Grid.ofRows
private theorem box12112_15_gram164_run0_eq : (box12112_15_gram163_left.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_15_gram164_run0 := by decide +kernel

private theorem box12112_15_gram164_run : box12112_15_gram163_left.bind (run row12112Orientation.signs 2 0x42102130) = box12112_15_gram164_run0 :=
  box12112_15_gram164_run0_eq

private def box12112_15_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram164_run0 0 0 3 6 (3565060736462) false).map Grid.toRows)
private def box12112_15_gram164_left : Option (Grid 12) := box12112_15_gram164_leftRows.map Grid.ofRows
private theorem box12112_15_gram164_left_eq : splitChild? row12112Orientation.signs box12112_15_gram164_run0 0 0 3 6 (3565060736462) false = box12112_15_gram164_left := by decide +kernel

private def box12112_15_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram164_run0 0 0 3 6 (3565060736462) true).map Grid.toRows)
private def box12112_15_gram164_right : Option (Grid 12) := box12112_15_gram164_rightRows.map Grid.ofRows
private theorem box12112_15_gram164_right_eq : splitChild? row12112Orientation.signs box12112_15_gram164_run0 0 0 3 6 (3565060736462) true = box12112_15_gram164_right := by decide +kernel

private def box12112_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram164_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_15_gram165_run0 : Option (Grid 12) := box12112_15_gram165_run0Rows.map Grid.ofRows
private theorem box12112_15_gram165_run0_eq : (box12112_15_gram164_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_15_gram165_run0 := by decide +kernel

private theorem box12112_15_gram165_run : box12112_15_gram164_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_15_gram165_run0 :=
  box12112_15_gram165_run0_eq

private def box12112_15_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram165_run0 0 0 2 8 (-172045596350066) false).map Grid.toRows)
private def box12112_15_gram165_left : Option (Grid 12) := box12112_15_gram165_leftRows.map Grid.ofRows
private theorem box12112_15_gram165_left_eq : splitChild? row12112Orientation.signs box12112_15_gram165_run0 0 0 2 8 (-172045596350066) false = box12112_15_gram165_left := by decide +kernel

private def box12112_15_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram165_run0 0 0 2 8 (-172045596350066) true).map Grid.toRows)
private def box12112_15_gram165_right : Option (Grid 12) := box12112_15_gram165_rightRows.map Grid.ofRows
private theorem box12112_15_gram165_right_eq : splitChild? row12112Orientation.signs box12112_15_gram165_run0 0 0 2 8 (-172045596350066) true = box12112_15_gram165_right := by decide +kernel

private def box12112_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram165_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b1635163b372b172a172a941a7216197a285a875b263b372a17291727632a7219286a2857285a875b165a194b2638653a7b29172753265327132b3879286728575837283516386535382b8328632))).map Grid.toRows)
private def box12112_15_gram166_run0 : Option (Grid 12) := box12112_15_gram166_run0Rows.map Grid.ofRows
private theorem box12112_15_gram166_run0_eq : (box12112_15_gram165_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b1635163b372b172a172a941a7216197a285a875b263b372a17291727632a7219286a2857285a875b165a194b2638653a7b29172753265327132b3879286728575837283516386535382b8328632)) = box12112_15_gram166_run0 := by decide +kernel

private def box12112_15_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram166_run0.bind (run row12112Orientation.signs 12 0x51baa1b7b1a5a194b563b1635163b372b172a172a941a721))).map Grid.toRows)
private def box12112_15_gram166_run32 : Option (Grid 12) := box12112_15_gram166_run32Rows.map Grid.ofRows
private theorem box12112_15_gram166_run32_eq : (box12112_15_gram166_run0.bind (run row12112Orientation.signs 12 0x51baa1b7b1a5a194b563b1635163b372b172a172a941a721)) = box12112_15_gram166_run32 := by decide +kernel

private theorem box12112_15_gram166_run : box12112_15_gram165_left.bind (run row12112Orientation.signs 44 0x51baa1b7b1a5a194b563b1635163b372b172a172a941a7216197a285a875b263b372a17291727632a7219286a2857285a875b165a194b2638653a7b29172753265327132b3879286728575837283516386535382b8328632) = box12112_15_gram166_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x51baa1b7b1a5a194b563b1635163b372b172a172a941a7216197a285a875b263b372a17291727632a7219286a2857285a875b165a194b2638653a7b29172753265327132b3879286728575837283516386535382b8328632 box12112_15_gram166_run0_eq (box12112_15_gram166_run32_eq)

def box12112_15_gram166 : Tree 12 := .close 44 0x51baa1b7b1a5a194b563b1635163b372b172a172a941a7216197a285a875b263b372a17291727632a7219286a2857285a875b165a194b2638653a7b29172753265327132b3879286728575837283516386535382b8328632
private theorem box12112_15_gram166_checked : box12112_15_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram165_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram166_run (by decide +kernel)

private def box12112_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram165_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b37275327285b173b26375325082))).map Grid.toRows)
private def box12112_15_gram167_run0 : Option (Grid 12) := box12112_15_gram167_run0Rows.map Grid.ofRows
private theorem box12112_15_gram167_run0_eq : (box12112_15_gram165_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b37275327285b173b26375325082)) = box12112_15_gram167_run0 := by decide +kernel

private theorem box12112_15_gram167_run : box12112_15_gram165_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b37275327285b173b26375325082) = box12112_15_gram167_run0 :=
  box12112_15_gram167_run0_eq

private def box12112_15_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram167_run0 0 0 2 3 (28191811078948) false).map Grid.toRows)
private def box12112_15_gram167_left : Option (Grid 12) := box12112_15_gram167_leftRows.map Grid.ofRows
private theorem box12112_15_gram167_left_eq : splitChild? row12112Orientation.signs box12112_15_gram167_run0 0 0 2 3 (28191811078948) false = box12112_15_gram167_left := by decide +kernel

private def box12112_15_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram167_run0 0 0 2 3 (28191811078948) true).map Grid.toRows)
private def box12112_15_gram167_right : Option (Grid 12) := box12112_15_gram167_rightRows.map Grid.ofRows
private theorem box12112_15_gram167_right_eq : splitChild? row12112Orientation.signs box12112_15_gram167_run0 0 0 2 3 (28191811078948) true = box12112_15_gram167_right := by decide +kernel

private def box12112_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram167_left.bind (run row12112Orientation.signs 32 0x541054ba51baa1b8a8b5b1a4a154b563b372b832b432b13242314031431054ba7285b563b26343b2b3727532b43242514051421054ba72857283b563b26381635163b37250628652863275326532613260322130))).map Grid.toRows)
private def box12112_15_gram168_run0 : Option (Grid 12) := box12112_15_gram168_run0Rows.map Grid.ofRows
private theorem box12112_15_gram168_run0_eq : (box12112_15_gram167_left.bind (run row12112Orientation.signs 32 0x541054ba51baa1b8a8b5b1a4a154b563b372b832b432b13242314031431054ba7285b563b26343b2b3727532b43242514051421054ba72857283b563b26381635163b37250628652863275326532613260322130)) = box12112_15_gram168_run0 := by decide +kernel

private def box12112_15_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram168_run0.bind (run row12112Orientation.signs 10 0x541054ba51baa1b8a8b5b1a4a154b563b372b832))).map Grid.toRows)
private def box12112_15_gram168_run32 : Option (Grid 12) := box12112_15_gram168_run32Rows.map Grid.ofRows
private theorem box12112_15_gram168_run32_eq : (box12112_15_gram168_run0.bind (run row12112Orientation.signs 10 0x541054ba51baa1b8a8b5b1a4a154b563b372b832)) = box12112_15_gram168_run32 := by decide +kernel

private theorem box12112_15_gram168_run : box12112_15_gram167_left.bind (run row12112Orientation.signs 42 0x541054ba51baa1b8a8b5b1a4a154b563b372b832b432b13242314031431054ba7285b563b26343b2b3727532b43242514051421054ba72857283b563b26381635163b37250628652863275326532613260322130) = box12112_15_gram168_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x541054ba51baa1b8a8b5b1a4a154b563b372b832b432b13242314031431054ba7285b563b26343b2b3727532b43242514051421054ba72857283b563b26381635163b37250628652863275326532613260322130 box12112_15_gram168_run0_eq (box12112_15_gram168_run32_eq)

def box12112_15_gram168 : Tree 12 := .close 42 0x541054ba51baa1b8a8b5b1a4a154b563b372b832b432b13242314031431054ba7285b563b26343b2b3727532b43242514051421054ba72857283b563b26381635163b37250628652863275326532613260322130
private theorem box12112_15_gram168_checked : box12112_15_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram167_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram168_run (by decide +kernel)

private def box12112_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram167_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_15_gram169_run0 : Option (Grid 12) := box12112_15_gram169_run0Rows.map Grid.ofRows
private theorem box12112_15_gram169_run0_eq : (box12112_15_gram167_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_15_gram169_run0 := by decide +kernel

private theorem box12112_15_gram169_run : box12112_15_gram167_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_15_gram169_run0 :=
  box12112_15_gram169_run0_eq

def box12112_15_gram169 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_15_gram169_checked : box12112_15_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram167_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram169_run (by decide +kernel)

def box12112_15_gram167 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b37275327285b173b26375325082 2 3 (28191811078948) box12112_15_gram168 box12112_15_gram169
private theorem box12112_15_gram167_checked : box12112_15_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram165_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram167_run box12112_15_gram167_left_eq box12112_15_gram167_right_eq box12112_15_gram168_checked box12112_15_gram169_checked

def box12112_15_gram165 : Tree 12 := .split 1 0x6132 2 8 (-172045596350066) box12112_15_gram166 box12112_15_gram167
private theorem box12112_15_gram165_checked : box12112_15_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram164_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram165_run box12112_15_gram165_left_eq box12112_15_gram165_right_eq box12112_15_gram166_checked box12112_15_gram167_checked

private def box12112_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram164_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372a0527285b1657563b2635163865350627632653261326032))).map Grid.toRows)
private def box12112_15_gram170_run0 : Option (Grid 12) := box12112_15_gram170_run0Rows.map Grid.ofRows
private theorem box12112_15_gram170_run0_eq : (box12112_15_gram164_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372a0527285b1657563b2635163865350627632653261326032)) = box12112_15_gram170_run0 := by decide +kernel

private theorem box12112_15_gram170_run : box12112_15_gram164_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372a0527285b1657563b2635163865350627632653261326032) = box12112_15_gram170_run0 :=
  box12112_15_gram170_run0_eq

private def box12112_15_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram170_run0 0 0 2 8 (-172045596350066) false).map Grid.toRows)
private def box12112_15_gram170_left : Option (Grid 12) := box12112_15_gram170_leftRows.map Grid.ofRows
private theorem box12112_15_gram170_left_eq : splitChild? row12112Orientation.signs box12112_15_gram170_run0 0 0 2 8 (-172045596350066) false = box12112_15_gram170_left := by decide +kernel

private def box12112_15_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram170_run0 0 0 2 8 (-172045596350066) true).map Grid.toRows)
private def box12112_15_gram170_right : Option (Grid 12) := box12112_15_gram170_rightRows.map Grid.ofRows
private theorem box12112_15_gram170_right_eq : splitChild? row12112Orientation.signs box12112_15_gram170_run0 0 0 2 8 (-172045596350066) true = box12112_15_gram170_right := by decide +kernel

private def box12112_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram170_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b863b5635163b37291726532b1327132a1508130a0b89286a8b5728575837283b563b2635163b06386535382b0825082b3728062b8328632))).map Grid.toRows)
private def box12112_15_gram171_run0 : Option (Grid 12) := box12112_15_gram171_run0Rows.map Grid.ofRows
private theorem box12112_15_gram171_run0_eq : (box12112_15_gram170_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b863b5635163b37291726532b1327132a1508130a0b89286a8b5728575837283b563b2635163b06386535382b0825082b3728062b8328632)) = box12112_15_gram171_run0 := by decide +kernel

private def box12112_15_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram171_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_15_gram171_run32 : Option (Grid 12) := box12112_15_gram171_run32Rows.map Grid.ofRows
private theorem box12112_15_gram171_run32_eq : (box12112_15_gram171_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_15_gram171_run32 := by decide +kernel

private theorem box12112_15_gram171_run : box12112_15_gram170_left.bind (run row12112Orientation.signs 33 0x51baa1b8a8b5b1a5a194b863b5635163b37291726532b1327132a1508130a0b89286a8b5728575837283b563b2635163b06386535382b0825082b3728062b8328632) = box12112_15_gram171_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa1b8a8b5b1a5a194b863b5635163b37291726532b1327132a1508130a0b89286a8b5728575837283b563b2635163b06386535382b0825082b3728062b8328632 box12112_15_gram171_run0_eq (box12112_15_gram171_run32_eq)

def box12112_15_gram171 : Tree 12 := .close 33 0x51baa1b8a8b5b1a5a194b863b5635163b37291726532b1327132a1508130a0b89286a8b5728575837283b563b2635163b06386535382b0825082b3728062b8328632
private theorem box12112_15_gram171_checked : box12112_15_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram170_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram171_run (by decide +kernel)

private def box12112_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram170_right.bind (run row12112Orientation.signs 31 0xb1a4a154b4636453b432b132431054bab372b43242314031431043b24251405154bab4324251431054bab563b263b372405154bab563b263b37272855082))).map Grid.toRows)
private def box12112_15_gram172_run0 : Option (Grid 12) := box12112_15_gram172_run0Rows.map Grid.ofRows
private theorem box12112_15_gram172_run0_eq : (box12112_15_gram170_right.bind (run row12112Orientation.signs 31 0xb1a4a154b4636453b432b132431054bab372b43242314031431043b24251405154bab4324251431054bab563b263b372405154bab563b263b37272855082)) = box12112_15_gram172_run0 := by decide +kernel

private theorem box12112_15_gram172_run : box12112_15_gram170_right.bind (run row12112Orientation.signs 31 0xb1a4a154b4636453b432b132431054bab372b43242314031431043b24251405154bab4324251431054bab563b263b372405154bab563b263b37272855082) = box12112_15_gram172_run0 :=
  box12112_15_gram172_run0_eq

def box12112_15_gram172 : Tree 12 := .close 31 0xb1a4a154b4636453b432b132431054bab372b43242314031431043b24251405154bab4324251431054bab563b263b372405154bab563b263b37272855082
private theorem box12112_15_gram172_checked : box12112_15_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram170_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram172_run (by decide +kernel)

def box12112_15_gram170 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372a0527285b1657563b2635163865350627632653261326032 2 8 (-172045596350066) box12112_15_gram171 box12112_15_gram172
private theorem box12112_15_gram170_checked : box12112_15_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram164_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram170_run box12112_15_gram170_left_eq box12112_15_gram170_right_eq box12112_15_gram171_checked box12112_15_gram172_checked

def box12112_15_gram164 : Tree 12 := .split 2 0x42102130 3 6 (3565060736462) box12112_15_gram165 box12112_15_gram170
private theorem box12112_15_gram164_checked : box12112_15_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram163_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram164_run box12112_15_gram164_left_eq box12112_15_gram164_right_eq box12112_15_gram165_checked box12112_15_gram170_checked

private def box12112_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram163_right.bind (run row12112Orientation.signs 16 0x6198819686916198819691838653936281528632653281326132513292712130))).map Grid.toRows)
private def box12112_15_gram173_run0 : Option (Grid 12) := box12112_15_gram173_run0Rows.map Grid.ofRows
private theorem box12112_15_gram173_run0_eq : (box12112_15_gram163_right.bind (run row12112Orientation.signs 16 0x6198819686916198819691838653936281528632653281326132513292712130)) = box12112_15_gram173_run0 := by decide +kernel

private theorem box12112_15_gram173_run : box12112_15_gram163_right.bind (run row12112Orientation.signs 16 0x6198819686916198819691838653936281528632653281326132513292712130) = box12112_15_gram173_run0 :=
  box12112_15_gram173_run0_eq

def box12112_15_gram173 : Tree 12 := .close 16 0x6198819686916198819691838653936281528632653281326132513292712130
private theorem box12112_15_gram173_checked : box12112_15_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram163_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram173_run (by decide +kernel)

def box12112_15_gram163 : Tree 12 := .split 1 0x7285 2 3 (34695046664777) box12112_15_gram164 box12112_15_gram173
private theorem box12112_15_gram163_checked : box12112_15_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram161_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram163_run box12112_15_gram163_left_eq box12112_15_gram163_right_eq box12112_15_gram164_checked box12112_15_gram173_checked

def box12112_15_gram161 : Tree 12 := .split 4 0x7563516265326132 2 8 (-183611521031369) box12112_15_gram162 box12112_15_gram163
private theorem box12112_15_gram161_checked : box12112_15_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram143_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram161_run box12112_15_gram161_left_eq box12112_15_gram161_right_eq box12112_15_gram162_checked box12112_15_gram163_checked

def box12112_15_gram143 : Tree 12 := .split 3 0x763272832130 3 6 (-8386604537509) box12112_15_gram144 box12112_15_gram161
private theorem box12112_15_gram143_checked : box12112_15_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram142_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram143_run box12112_15_gram143_left_eq box12112_15_gram143_right_eq box12112_15_gram144_checked box12112_15_gram161_checked

private def box12112_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram142_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_15_gram174_run0 : Option (Grid 12) := box12112_15_gram174_run0Rows.map Grid.ofRows
private theorem box12112_15_gram174_run0_eq : (box12112_15_gram142_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_15_gram174_run0 := by decide +kernel

private theorem box12112_15_gram174_run : box12112_15_gram142_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_15_gram174_run0 :=
  box12112_15_gram174_run0_eq

def box12112_15_gram174 : Tree 12 := .close 1 0x8032
private theorem box12112_15_gram174_checked : box12112_15_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram142_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram174_run (by decide +kernel)

def box12112_15_gram142 : Tree 12 := .split 0 0x0 2 3 (47701517836434) box12112_15_gram143 box12112_15_gram174
theorem box12112_15_gram142_checked : box12112_15_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram141_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram142_run box12112_15_gram142_left_eq box12112_15_gram142_right_eq box12112_15_gram143_checked box12112_15_gram174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

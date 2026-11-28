module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram158_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_7_gram159_run0 : Option (Grid 12) := box30328_7_gram159_run0Rows.map Grid.ofRows
private theorem box30328_7_gram159_run0_eq : (box30328_7_gram158_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_7_gram159_run0 := by decide +kernel

private theorem box30328_7_gram159_run : box30328_7_gram158_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_7_gram159_run0 :=
  box30328_7_gram159_run0_eq

private def box30328_7_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram159_run0 0 0 0 5 (181778218432959) false).map Grid.toRows)
private def box30328_7_gram159_left : Option (Grid 12) := box30328_7_gram159_leftRows.map Grid.ofRows
private theorem box30328_7_gram159_left_eq : splitChild? row30328Orientation.signs box30328_7_gram159_run0 0 0 0 5 (181778218432959) false = box30328_7_gram159_left := by decide +kernel

private def box30328_7_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram159_run0 0 0 0 5 (181778218432959) true).map Grid.toRows)
private def box30328_7_gram159_right : Option (Grid 12) := box30328_7_gram159_rightRows.map Grid.ofRows
private theorem box30328_7_gram159_right_eq : splitChild? row30328Orientation.signs box30328_7_gram159_run0 0 0 0 5 (181778218432959) true = box30328_7_gram159_right := by decide +kernel

private def box30328_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram159_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_7_gram160_run0 : Option (Grid 12) := box30328_7_gram160_run0Rows.map Grid.ofRows
private theorem box30328_7_gram160_run0_eq : (box30328_7_gram159_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_7_gram160_run0 := by decide +kernel

private theorem box30328_7_gram160_run : box30328_7_gram159_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_7_gram160_run0 :=
  box30328_7_gram160_run0_eq

private def box30328_7_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram160_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram160_left : Option (Grid 12) := box30328_7_gram160_leftRows.map Grid.ofRows
private theorem box30328_7_gram160_left_eq : splitChild? row30328Orientation.signs box30328_7_gram160_run0 0 0 0 7 (87828585099816) false = box30328_7_gram160_left := by decide +kernel

private def box30328_7_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram160_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram160_right : Option (Grid 12) := box30328_7_gram160_rightRows.map Grid.ofRows
private theorem box30328_7_gram160_right_eq : splitChild? row30328Orientation.signs box30328_7_gram160_run0 0 0 0 7 (87828585099816) true = box30328_7_gram160_right := by decide +kernel

private theorem box30328_7_gram161_run : box30328_7_gram160_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram160_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram160_left

private def box30328_7_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram160_left 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram161_left : Option (Grid 12) := box30328_7_gram161_leftRows.map Grid.ofRows
private theorem box30328_7_gram161_left_eq : splitChild? row30328Orientation.signs box30328_7_gram160_left 0 0 5 7 (-182710436419843) false = box30328_7_gram161_left := by decide +kernel

private def box30328_7_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram160_left 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram161_right : Option (Grid 12) := box30328_7_gram161_rightRows.map Grid.ofRows
private theorem box30328_7_gram161_right_eq : splitChild? row30328Orientation.signs box30328_7_gram160_left 0 0 5 7 (-182710436419843) true = box30328_7_gram161_right := by decide +kernel

private def box30328_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram161_left.bind (run row30328Orientation.signs 19 0x92a6a0b5b0a5a6726072b052b2a072b571a5a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram162_run0 : Option (Grid 12) := box30328_7_gram162_run0Rows.map Grid.ofRows
private theorem box30328_7_gram162_run0_eq : (box30328_7_gram161_left.bind (run row30328Orientation.signs 19 0x92a6a0b5b0a5a6726072b052b2a072b571a5a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_7_gram162_run0 := by decide +kernel

private theorem box30328_7_gram162_run : box30328_7_gram161_left.bind (run row30328Orientation.signs 19 0x92a6a0b5b0a5a6726072b052b2a072b571a5a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_7_gram162_run0 :=
  box30328_7_gram162_run0_eq

private def box30328_7_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram162_run0 0 0 0 5 (170034514266316) false).map Grid.toRows)
private def box30328_7_gram162_left : Option (Grid 12) := box30328_7_gram162_leftRows.map Grid.ofRows
private theorem box30328_7_gram162_left_eq : splitChild? row30328Orientation.signs box30328_7_gram162_run0 0 0 0 5 (170034514266316) false = box30328_7_gram162_left := by decide +kernel

private def box30328_7_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram162_run0 0 0 0 5 (170034514266316) true).map Grid.toRows)
private def box30328_7_gram162_right : Option (Grid 12) := box30328_7_gram162_rightRows.map Grid.ofRows
private theorem box30328_7_gram162_right_eq : splitChild? row30328Orientation.signs box30328_7_gram162_run0 0 0 0 5 (170034514266316) true = box30328_7_gram162_right := by decide +kernel

private def box30328_7_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram162_left.bind (run row30328Orientation.signs 32 0x62b5b2656583865365b26372b26172617621b2a072a032a0531086ba61a953b79176a2b5a85397a2a37291726172a051a6b0a1b071b0b2a072a032a0b3703170531061a9a8b753b731b792a6a2b5a0b5b1a5b0a597a2a37291726072b052a2b1a051ba2187b0a6b0a1b071b0b3a0b2a072a032a0a37092a6a0b5b0a597a2b1a26072b052a2b1a051ba21a6b0a1b0b2a072a02150))).map Grid.toRows)
private def box30328_7_gram163_run0 : Option (Grid 12) := box30328_7_gram163_run0Rows.map Grid.ofRows
private theorem box30328_7_gram163_run0_eq : (box30328_7_gram162_left.bind (run row30328Orientation.signs 32 0x62b5b2656583865365b26372b26172617621b2a072a032a0531086ba61a953b79176a2b5a85397a2a37291726172a051a6b0a1b071b0b2a072a032a0b3703170531061a9a8b753b731b792a6a2b5a0b5b1a5b0a597a2a37291726072b052a2b1a051ba2187b0a6b0a1b071b0b3a0b2a072a032a0a37092a6a0b5b0a597a2b1a26072b052a2b1a051ba21a6b0a1b0b2a072a02150)) = box30328_7_gram163_run0 := by decide +kernel

private def box30328_7_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram163_run0.bind (run row30328Orientation.signs 32 0x62b5b2656583865365b26372b26172617621b2a072a032a0531086ba61a953b79176a2b5a85397a2a37291726172a051a6b0a1b071b0b2a072a032a0b3703170531061a9a8b753b731b792a6a2b5a0b5b1a5b0a5))).map Grid.toRows)
private def box30328_7_gram163_run32 : Option (Grid 12) := box30328_7_gram163_run32Rows.map Grid.ofRows
private theorem box30328_7_gram163_run32_eq : (box30328_7_gram163_run0.bind (run row30328Orientation.signs 32 0x62b5b2656583865365b26372b26172617621b2a072a032a0531086ba61a953b79176a2b5a85397a2a37291726172a051a6b0a1b071b0b2a072a032a0b3703170531061a9a8b753b731b792a6a2b5a0b5b1a5b0a5)) = box30328_7_gram163_run32 := by decide +kernel

private def box30328_7_gram163_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram163_run32.bind (run row30328Orientation.signs 10 0x62b5b2656583865365b26372b26172617621b2a0))).map Grid.toRows)
private def box30328_7_gram163_run64 : Option (Grid 12) := box30328_7_gram163_run64Rows.map Grid.ofRows
private theorem box30328_7_gram163_run64_eq : (box30328_7_gram163_run32.bind (run row30328Orientation.signs 10 0x62b5b2656583865365b26372b26172617621b2a0)) = box30328_7_gram163_run64 := by decide +kernel

private theorem box30328_7_gram163_run : box30328_7_gram162_left.bind (run row30328Orientation.signs 74 0x62b5b2656583865365b26372b26172617621b2a072a032a0531086ba61a953b79176a2b5a85397a2a37291726172a051a6b0a1b071b0b2a072a032a0b3703170531061a9a8b753b731b792a6a2b5a0b5b1a5b0a597a2a37291726072b052a2b1a051ba2187b0a6b0a1b071b0b3a0b2a072a032a0a37092a6a0b5b0a597a2b1a26072b052a2b1a051ba21a6b0a1b0b2a072a02150) = box30328_7_gram163_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x62b5b2656583865365b26372b26172617621b2a072a032a0531086ba61a953b79176a2b5a85397a2a37291726172a051a6b0a1b071b0b2a072a032a0b3703170531061a9a8b753b731b792a6a2b5a0b5b1a5b0a597a2a37291726072b052a2b1a051ba2187b0a6b0a1b071b0b3a0b2a072a032a0a37092a6a0b5b0a597a2b1a26072b052a2b1a051ba21a6b0a1b0b2a072a02150 box30328_7_gram163_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x62b5b2656583865365b26372b26172617621b2a072a032a0531086ba61a953b79176a2b5a85397a2a37291726172a051a6b0a1b071b0b2a072a032a0b3703170531061a9a8b753b731b792a6a2b5a0b5b1a5b0a5 box30328_7_gram163_run32_eq (box30328_7_gram163_run64_eq))

def box30328_7_gram163 : Tree 12 := .close 74 0x62b5b2656583865365b26372b26172617621b2a072a032a0531086ba61a953b79176a2b5a85397a2a37291726172a051a6b0a1b071b0b2a072a032a0b3703170531061a9a8b753b731b792a6a2b5a0b5b1a5b0a597a2a37291726072b052a2b1a051ba2187b0a6b0a1b071b0b3a0b2a072a032a0a37092a6a0b5b0a597a2b1a26072b052a2b1a051ba21a6b0a1b0b2a072a02150
private theorem box30328_7_gram163_checked : box30328_7_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram162_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram163_run (by decide +kernel)

private def box30328_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram162_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram164_run0 : Option (Grid 12) := box30328_7_gram164_run0Rows.map Grid.ofRows
private theorem box30328_7_gram164_run0_eq : (box30328_7_gram162_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram164_run0 := by decide +kernel

private theorem box30328_7_gram164_run : box30328_7_gram162_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram164_run0 :=
  box30328_7_gram164_run0_eq

def box30328_7_gram164 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram164_checked : box30328_7_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram162_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram164_run (by decide +kernel)

def box30328_7_gram162 : Tree 12 := .split 19 0x92a6a0b5b0a5a6726072b052b2a072b571a5a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (170034514266316) box30328_7_gram163 box30328_7_gram164
private theorem box30328_7_gram162_checked : box30328_7_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram161_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram162_run box30328_7_gram162_left_eq box30328_7_gram162_right_eq box30328_7_gram163_checked box30328_7_gram164_checked

private def box30328_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram161_right.bind (run row30328Orientation.signs 32 0x86535382637276328532653272a032a063b882b68653a2538253a3726372a0726532a051a1b072a032a0b31063b853b7867382738753a253a372a072b052b071a051a1b071b0b2a072a032a0b3706370b310531063b853b765b2a372a0726072b05286b1b071a051a1b071b0b2a072a032a0b3703170b31061723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a0327072b571a56372a072b052b071a051a1b0b2a072a0327072b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram165_run0 : Option (Grid 12) := box30328_7_gram165_run0Rows.map Grid.ofRows
private theorem box30328_7_gram165_run0_eq : (box30328_7_gram161_right.bind (run row30328Orientation.signs 32 0x86535382637276328532653272a032a063b882b68653a2538253a3726372a0726532a051a1b072a032a0b31063b853b7867382738753a253a372a072b052b071a051a1b071b0b2a072a032a0b3706370b310531063b853b765b2a372a0726072b05286b1b071a051a1b071b0b2a072a032a0b3703170b31061723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a0327072b571a56372a072b052b071a051a1b0b2a072a0327072b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_7_gram165_run0 := by decide +kernel

private def box30328_7_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram165_run0.bind (run row30328Orientation.signs 32 0x86535382637276328532653272a032a063b882b68653a2538253a3726372a0726532a051a1b072a032a0b31063b853b7867382738753a253a372a072b052b071a051a1b071b0b2a072a032a0b3706370b310531063b853b765b2a372a0726072b05286b1b071a051a1b071b0b2a072a032a0b3703170b31061723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052))).map Grid.toRows)
private def box30328_7_gram165_run32 : Option (Grid 12) := box30328_7_gram165_run32Rows.map Grid.ofRows
private theorem box30328_7_gram165_run32_eq : (box30328_7_gram165_run0.bind (run row30328Orientation.signs 32 0x86535382637276328532653272a032a063b882b68653a2538253a3726372a0726532a051a1b072a032a0b31063b853b7867382738753a253a372a072b052b071a051a1b071b0b2a072a032a0b3706370b310531063b853b765b2a372a0726072b05286b1b071a051a1b071b0b2a072a032a0b3703170b31061723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052)) = box30328_7_gram165_run32 := by decide +kernel

private def box30328_7_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram165_run32.bind (run row30328Orientation.signs 32 0x86535382637276328532653272a032a063b882b68653a2538253a3726372a0726532a051a1b072a032a0b31063b853b7867382738753a253a372a072b052b071a051a1b071b0b2a072a032a0b3706370b3105310))).map Grid.toRows)
private def box30328_7_gram165_run64 : Option (Grid 12) := box30328_7_gram165_run64Rows.map Grid.ofRows
private theorem box30328_7_gram165_run64_eq : (box30328_7_gram165_run32.bind (run row30328Orientation.signs 32 0x86535382637276328532653272a032a063b882b68653a2538253a3726372a0726532a051a1b072a032a0b31063b853b7867382738753a253a372a072b052b071a051a1b071b0b2a072a032a0b3706370b3105310)) = box30328_7_gram165_run64 := by decide +kernel

private def box30328_7_gram165_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram165_run64.bind (run row30328Orientation.signs 10 0x86535382637276328532653272a032a063b882b6))).map Grid.toRows)
private def box30328_7_gram165_run96 : Option (Grid 12) := box30328_7_gram165_run96Rows.map Grid.ofRows
private theorem box30328_7_gram165_run96_eq : (box30328_7_gram165_run64.bind (run row30328Orientation.signs 10 0x86535382637276328532653272a032a063b882b6)) = box30328_7_gram165_run96 := by decide +kernel

private theorem box30328_7_gram165_run : box30328_7_gram161_right.bind (run row30328Orientation.signs 106 0x86535382637276328532653272a032a063b882b68653a2538253a3726372a0726532a051a1b072a032a0b31063b853b7867382738753a253a372a072b052b071a051a1b071b0b2a072a032a0b3706370b310531063b853b765b2a372a0726072b05286b1b071a051a1b071b0b2a072a032a0b3703170b31061723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a0327072b571a56372a072b052b071a051a1b0b2a072a0327072b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_7_gram165_run96 :=
  run_from_eq row30328Orientation.signs 32 74 0x86535382637276328532653272a032a063b882b68653a2538253a3726372a0726532a051a1b072a032a0b31063b853b7867382738753a253a372a072b052b071a051a1b071b0b2a072a032a0b3706370b310531063b853b765b2a372a0726072b05286b1b071a051a1b071b0b2a072a032a0b3703170b31061723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a0327072b571a56372a072b052b071a051a1b0b2a072a0327072b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_7_gram165_run0_eq (run_from_eq row30328Orientation.signs 32 42 0x86535382637276328532653272a032a063b882b68653a2538253a3726372a0726532a051a1b072a032a0b31063b853b7867382738753a253a372a072b052b071a051a1b071b0b2a072a032a0b3706370b310531063b853b765b2a372a0726072b05286b1b071a051a1b071b0b2a072a032a0b3703170b31061723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052 box30328_7_gram165_run32_eq (run_from_eq row30328Orientation.signs 32 10 0x86535382637276328532653272a032a063b882b68653a2538253a3726372a0726532a051a1b072a032a0b31063b853b7867382738753a253a372a072b052b071a051a1b071b0b2a072a032a0b3706370b3105310 box30328_7_gram165_run64_eq (box30328_7_gram165_run96_eq)))

def box30328_7_gram165 : Tree 12 := .close 106 0x86535382637276328532653272a032a063b882b68653a2538253a3726372a0726532a051a1b072a032a0b31063b853b7867382738753a253a372a072b052b071a051a1b071b0b2a072a032a0b3706370b310531063b853b765b2a372a0726072b05286b1b071a051a1b071b0b2a072a032a0b3703170b31061723172a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a0327072b571a56372a072b052b071a051a1b0b2a072a0327072b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75
private theorem box30328_7_gram165_checked : box30328_7_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram161_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram165_run (by decide +kernel)

def box30328_7_gram161 : Tree 12 := .split 0 0x0 5 7 (-182710436419843) box30328_7_gram162 box30328_7_gram165
private theorem box30328_7_gram161_checked : box30328_7_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram160_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram161_run box30328_7_gram161_left_eq box30328_7_gram161_right_eq box30328_7_gram162_checked box30328_7_gram165_checked

private theorem box30328_7_gram166_run : box30328_7_gram160_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram160_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram160_right

private def box30328_7_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram160_right 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram166_left : Option (Grid 12) := box30328_7_gram166_leftRows.map Grid.ofRows
private theorem box30328_7_gram166_left_eq : splitChild? row30328Orientation.signs box30328_7_gram160_right 0 0 5 7 (-182710436419843) false = box30328_7_gram166_left := by decide +kernel

private def box30328_7_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram160_right 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram166_right : Option (Grid 12) := box30328_7_gram166_rightRows.map Grid.ofRows
private theorem box30328_7_gram166_right_eq : splitChild? row30328Orientation.signs box30328_7_gram160_right 0 0 5 7 (-182710436419843) true = box30328_7_gram166_right := by decide +kernel

private def box30328_7_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram166_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram167_run0 : Option (Grid 12) := box30328_7_gram167_run0Rows.map Grid.ofRows
private theorem box30328_7_gram167_run0_eq : (box30328_7_gram166_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram167_run0 := by decide +kernel

private theorem box30328_7_gram167_run : box30328_7_gram166_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram167_run0 :=
  box30328_7_gram167_run0_eq

def box30328_7_gram167 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram167_checked : box30328_7_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram166_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram167_run (by decide +kernel)

private def box30328_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram166_right.bind (run row30328Orientation.signs 31 0x72b5a0b5b0a5a372b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b052a051a1b5ba75))).map Grid.toRows)
private def box30328_7_gram168_run0 : Option (Grid 12) := box30328_7_gram168_run0Rows.map Grid.ofRows
private theorem box30328_7_gram168_run0_eq : (box30328_7_gram166_right.bind (run row30328Orientation.signs 31 0x72b5a0b5b0a5a372b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b052a051a1b5ba75)) = box30328_7_gram168_run0 := by decide +kernel

private theorem box30328_7_gram168_run : box30328_7_gram166_right.bind (run row30328Orientation.signs 31 0x72b5a0b5b0a5a372b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b052a051a1b5ba75) = box30328_7_gram168_run0 :=
  box30328_7_gram168_run0_eq

private def box30328_7_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram168_run0 0 0 0 5 (170034514266316) false).map Grid.toRows)
private def box30328_7_gram168_left : Option (Grid 12) := box30328_7_gram168_leftRows.map Grid.ofRows
private theorem box30328_7_gram168_left_eq : splitChild? row30328Orientation.signs box30328_7_gram168_run0 0 0 0 5 (170034514266316) false = box30328_7_gram168_left := by decide +kernel

private def box30328_7_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram168_run0 0 0 0 5 (170034514266316) true).map Grid.toRows)
private def box30328_7_gram168_right : Option (Grid 12) := box30328_7_gram168_rightRows.map Grid.ofRows
private theorem box30328_7_gram168_right_eq : splitChild? row30328Orientation.signs box30328_7_gram168_run0 0 0 0 5 (170034514266316) true = box30328_7_gram168_right := by decide +kernel

private def box30328_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram168_left.bind (run row30328Orientation.signs 32 0x80738762805272a082b6a2538253a37286a032a082308073a8538753a253a672a37272a032a05310a8b753b7a0b5a3726072b052a051ba2187b0a1b0b2a072a032a0b3703170b310a0b5b0a58073a3723172b052a051a1b071b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a032a02150))).map Grid.toRows)
private def box30328_7_gram169_run0 : Option (Grid 12) := box30328_7_gram169_run0Rows.map Grid.ofRows
private theorem box30328_7_gram169_run0_eq : (box30328_7_gram168_left.bind (run row30328Orientation.signs 32 0x80738762805272a082b6a2538253a37286a032a082308073a8538753a253a672a37272a032a05310a8b753b7a0b5a3726072b052a051ba2187b0a1b0b2a072a032a0b3703170b310a0b5b0a58073a3723172b052a051a1b071b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a032a02150)) = box30328_7_gram169_run0 := by decide +kernel

private def box30328_7_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram169_run0.bind (run row30328Orientation.signs 26 0x80738762805272a082b6a2538253a37286a032a082308073a8538753a253a672a37272a032a05310a8b753b7a0b5a3726072b052))).map Grid.toRows)
private def box30328_7_gram169_run32 : Option (Grid 12) := box30328_7_gram169_run32Rows.map Grid.ofRows
private theorem box30328_7_gram169_run32_eq : (box30328_7_gram169_run0.bind (run row30328Orientation.signs 26 0x80738762805272a082b6a2538253a37286a032a082308073a8538753a253a672a37272a032a05310a8b753b7a0b5a3726072b052)) = box30328_7_gram169_run32 := by decide +kernel

private theorem box30328_7_gram169_run : box30328_7_gram168_left.bind (run row30328Orientation.signs 58 0x80738762805272a082b6a2538253a37286a032a082308073a8538753a253a672a37272a032a05310a8b753b7a0b5a3726072b052a051ba2187b0a1b0b2a072a032a0b3703170b310a0b5b0a58073a3723172b052a051a1b071b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a032a02150) = box30328_7_gram169_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x80738762805272a082b6a2538253a37286a032a082308073a8538753a253a672a37272a032a05310a8b753b7a0b5a3726072b052a051ba2187b0a1b0b2a072a032a0b3703170b310a0b5b0a58073a3723172b052a051a1b071b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a032a02150 box30328_7_gram169_run0_eq (box30328_7_gram169_run32_eq)

def box30328_7_gram169 : Tree 12 := .close 58 0x80738762805272a082b6a2538253a37286a032a082308073a8538753a253a672a37272a032a05310a8b753b7a0b5a3726072b052a051ba2187b0a1b0b2a072a032a0b3703170b310a0b5b0a58073a3723172b052a051a1b071b0b2a072a032a0a0b571a5b0a5a372b052a051a1b0b2a032a02150
private theorem box30328_7_gram169_checked : box30328_7_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram168_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram169_run (by decide +kernel)

private def box30328_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram168_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram170_run0 : Option (Grid 12) := box30328_7_gram170_run0Rows.map Grid.ofRows
private theorem box30328_7_gram170_run0_eq : (box30328_7_gram168_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram170_run0 := by decide +kernel

private theorem box30328_7_gram170_run : box30328_7_gram168_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram170_run0 :=
  box30328_7_gram170_run0_eq

def box30328_7_gram170 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram170_checked : box30328_7_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram168_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram170_run (by decide +kernel)

def box30328_7_gram168 : Tree 12 := .split 31 0x72b5a0b5b0a5a372b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b052a051a1b5ba75 0 5 (170034514266316) box30328_7_gram169 box30328_7_gram170
private theorem box30328_7_gram168_checked : box30328_7_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram166_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram168_run box30328_7_gram168_left_eq box30328_7_gram168_right_eq box30328_7_gram169_checked box30328_7_gram170_checked

def box30328_7_gram166 : Tree 12 := .split 0 0x0 5 7 (-182710436419843) box30328_7_gram167 box30328_7_gram168
private theorem box30328_7_gram166_checked : box30328_7_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram160_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram166_run box30328_7_gram166_left_eq box30328_7_gram166_right_eq box30328_7_gram167_checked box30328_7_gram168_checked

def box30328_7_gram160 : Tree 12 := .split 2 0x61202150 0 7 (87828585099816) box30328_7_gram161 box30328_7_gram166
private theorem box30328_7_gram160_checked : box30328_7_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram159_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram160_run box30328_7_gram160_left_eq box30328_7_gram160_right_eq box30328_7_gram161_checked box30328_7_gram166_checked

private def box30328_7_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram159_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_7_gram171_run0 : Option (Grid 12) := box30328_7_gram171_run0Rows.map Grid.ofRows
private theorem box30328_7_gram171_run0_eq : (box30328_7_gram159_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_7_gram171_run0 := by decide +kernel

private theorem box30328_7_gram171_run : box30328_7_gram159_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_7_gram171_run0 :=
  box30328_7_gram171_run0_eq

private def box30328_7_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram171_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram171_left : Option (Grid 12) := box30328_7_gram171_leftRows.map Grid.ofRows
private theorem box30328_7_gram171_left_eq : splitChild? row30328Orientation.signs box30328_7_gram171_run0 0 0 0 7 (87828585099816) false = box30328_7_gram171_left := by decide +kernel

private def box30328_7_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram171_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram171_right : Option (Grid 12) := box30328_7_gram171_rightRows.map Grid.ofRows
private theorem box30328_7_gram171_right_eq : splitChild? row30328Orientation.signs box30328_7_gram171_run0 0 0 0 7 (87828585099816) true = box30328_7_gram171_right := by decide +kernel

private theorem box30328_7_gram172_run : box30328_7_gram171_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram171_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram171_left

private def box30328_7_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram171_left 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram172_left : Option (Grid 12) := box30328_7_gram172_leftRows.map Grid.ofRows
private theorem box30328_7_gram172_left_eq : splitChild? row30328Orientation.signs box30328_7_gram171_left 0 0 5 7 (-182710436419843) false = box30328_7_gram172_left := by decide +kernel

private def box30328_7_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram171_left 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram172_right : Option (Grid 12) := box30328_7_gram172_rightRows.map Grid.ofRows
private theorem box30328_7_gram172_right_eq : splitChild? row30328Orientation.signs box30328_7_gram171_left 0 0 5 7 (-182710436419843) true = box30328_7_gram172_right := by decide +kernel

private def box30328_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram172_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram173_run0 : Option (Grid 12) := box30328_7_gram173_run0Rows.map Grid.ofRows
private theorem box30328_7_gram173_run0_eq : (box30328_7_gram172_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram173_run0 := by decide +kernel

private theorem box30328_7_gram173_run : box30328_7_gram172_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram173_run0 :=
  box30328_7_gram173_run0_eq

def box30328_7_gram173 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram173_checked : box30328_7_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram172_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram173_run (by decide +kernel)

private def box30328_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram172_right.bind (run row30328Orientation.signs 29 0xa0b172b5a0b571a5b0a5b0a2a0b1a1b0b2a0b0a5b0a2a051a1b0b2a0a0b5b052a051ba21a1b0b2a0a0b5b0a2b052b2a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_7_gram174_run0 : Option (Grid 12) := box30328_7_gram174_run0Rows.map Grid.ofRows
private theorem box30328_7_gram174_run0_eq : (box30328_7_gram172_right.bind (run row30328Orientation.signs 29 0xa0b172b5a0b571a5b0a5b0a2a0b1a1b0b2a0b0a5b0a2a051a1b0b2a0a0b5b052a051ba21a1b0b2a0a0b5b0a2b052b2a0b0a7a0b5b0a5ba75b075)) = box30328_7_gram174_run0 := by decide +kernel

private theorem box30328_7_gram174_run : box30328_7_gram172_right.bind (run row30328Orientation.signs 29 0xa0b172b5a0b571a5b0a5b0a2a0b1a1b0b2a0b0a5b0a2a051a1b0b2a0a0b5b052a051ba21a1b0b2a0a0b5b0a2b052b2a0b0a7a0b5b0a5ba75b075) = box30328_7_gram174_run0 :=
  box30328_7_gram174_run0_eq

private def box30328_7_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram174_run0 0 0 0 5 (193521922599602) false).map Grid.toRows)
private def box30328_7_gram174_left : Option (Grid 12) := box30328_7_gram174_leftRows.map Grid.ofRows
private theorem box30328_7_gram174_left_eq : splitChild? row30328Orientation.signs box30328_7_gram174_run0 0 0 0 5 (193521922599602) false = box30328_7_gram174_left := by decide +kernel

private def box30328_7_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram174_run0 0 0 0 5 (193521922599602) true).map Grid.toRows)
private def box30328_7_gram174_right : Option (Grid 12) := box30328_7_gram174_rightRows.map Grid.ofRows
private theorem box30328_7_gram174_right_eq : splitChild? row30328Orientation.signs box30328_7_gram174_run0 0 0 0 5 (193521922599602) true = box30328_7_gram174_right := by decide +kernel

private def box30328_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram174_left.bind (run row30328Orientation.signs 32 0x61a9a672a172917261727152a2b1b26172617621a6b0a1b0b2a072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b071b0b2a072a092a6a2b5a0b5b1a5b0a597a2a6726072b052a2b17251a051ba21a1b0b2a092a6a0b5b1a5b0a5a1727152b052a2b17251a051ba21a1b0b2a071502150))).map Grid.toRows)
private def box30328_7_gram175_run0 : Option (Grid 12) := box30328_7_gram175_run0Rows.map Grid.ofRows
private theorem box30328_7_gram175_run0_eq : (box30328_7_gram174_left.bind (run row30328Orientation.signs 32 0x61a9a672a172917261727152a2b1b26172617621a6b0a1b0b2a072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b071b0b2a072a092a6a2b5a0b5b1a5b0a597a2a6726072b052a2b17251a051ba21a1b0b2a092a6a0b5b1a5b0a5a1727152b052a2b17251a051ba21a1b0b2a071502150)) = box30328_7_gram175_run0 := by decide +kernel

private def box30328_7_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram175_run0.bind (run row30328Orientation.signs 28 0x61a9a672a172917261727152a2b1b26172617621a6b0a1b0b2a072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b071b0))).map Grid.toRows)
private def box30328_7_gram175_run32 : Option (Grid 12) := box30328_7_gram175_run32Rows.map Grid.ofRows
private theorem box30328_7_gram175_run32_eq : (box30328_7_gram175_run0.bind (run row30328Orientation.signs 28 0x61a9a672a172917261727152a2b1b26172617621a6b0a1b0b2a072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b071b0)) = box30328_7_gram175_run32 := by decide +kernel

private theorem box30328_7_gram175_run : box30328_7_gram174_left.bind (run row30328Orientation.signs 60 0x61a9a672a172917261727152a2b1b26172617621a6b0a1b0b2a072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b071b0b2a072a092a6a2b5a0b5b1a5b0a597a2a6726072b052a2b17251a051ba21a1b0b2a092a6a0b5b1a5b0a5a1727152b052a2b17251a051ba21a1b0b2a071502150) = box30328_7_gram175_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x61a9a672a172917261727152a2b1b26172617621a6b0a1b0b2a072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b071b0b2a072a092a6a2b5a0b5b1a5b0a597a2a6726072b052a2b17251a051ba21a1b0b2a092a6a0b5b1a5b0a5a1727152b052a2b17251a051ba21a1b0b2a071502150 box30328_7_gram175_run0_eq (box30328_7_gram175_run32_eq)

def box30328_7_gram175 : Tree 12 := .close 60 0x61a9a672a172917261727152a2b1b26172617621a6b0a1b0b2a072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b071b0b2a072a092a6a2b5a0b5b1a5b0a597a2a6726072b052a2b17251a051ba21a1b0b2a092a6a0b5b1a5b0a5a1727152b052a2b17251a051ba21a1b0b2a071502150
private theorem box30328_7_gram175_checked : box30328_7_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram174_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram175_run (by decide +kernel)

private def box30328_7_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram174_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram176_run0 : Option (Grid 12) := box30328_7_gram176_run0Rows.map Grid.ofRows
private theorem box30328_7_gram176_run0_eq : (box30328_7_gram174_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram176_run0 := by decide +kernel

private theorem box30328_7_gram176_run : box30328_7_gram174_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram176_run0 :=
  box30328_7_gram176_run0_eq

def box30328_7_gram176 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram176_checked : box30328_7_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram174_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram176_run (by decide +kernel)

def box30328_7_gram174 : Tree 12 := .split 29 0xa0b172b5a0b571a5b0a5b0a2a0b1a1b0b2a0b0a5b0a2a051a1b0b2a0a0b5b052a051ba21a1b0b2a0a0b5b0a2b052b2a0b0a7a0b5b0a5ba75b075 0 5 (193521922599602) box30328_7_gram175 box30328_7_gram176
private theorem box30328_7_gram174_checked : box30328_7_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram172_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram174_run box30328_7_gram174_left_eq box30328_7_gram174_right_eq box30328_7_gram175_checked box30328_7_gram176_checked

def box30328_7_gram172 : Tree 12 := .split 0 0x0 5 7 (-182710436419843) box30328_7_gram173 box30328_7_gram174
private theorem box30328_7_gram172_checked : box30328_7_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram171_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram172_run box30328_7_gram172_left_eq box30328_7_gram172_right_eq box30328_7_gram173_checked box30328_7_gram174_checked

private def box30328_7_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram171_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram177_run0 : Option (Grid 12) := box30328_7_gram177_run0Rows.map Grid.ofRows
private theorem box30328_7_gram177_run0_eq : (box30328_7_gram171_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram177_run0 := by decide +kernel

private theorem box30328_7_gram177_run : box30328_7_gram171_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram177_run0 :=
  box30328_7_gram177_run0_eq

def box30328_7_gram177 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram177_checked : box30328_7_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram171_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram177_run (by decide +kernel)

def box30328_7_gram171 : Tree 12 := .split 2 0x61202150 0 7 (87828585099816) box30328_7_gram172 box30328_7_gram177
private theorem box30328_7_gram171_checked : box30328_7_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram159_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram171_run box30328_7_gram171_left_eq box30328_7_gram171_right_eq box30328_7_gram172_checked box30328_7_gram177_checked

def box30328_7_gram159 : Tree 12 := .split 2 0xb2a5ba75 0 5 (181778218432959) box30328_7_gram160 box30328_7_gram171
theorem box30328_7_gram159_checked : box30328_7_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram158_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram159_run box30328_7_gram159_left_eq box30328_7_gram159_right_eq box30328_7_gram160_checked box30328_7_gram171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

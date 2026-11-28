module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1109_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram1131_run0 : Option (Grid 11) := box17503_11_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1131_run0_eq : (box17503_11_gram1109_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram1131_run0 := by decide +kernel

private theorem box17503_11_gram1131_run : box17503_11_gram1109_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram1131_run0 :=
  box17503_11_gram1131_run0_eq

private def box17503_11_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1131_run0 0 0 8 10 (-49660330265027) false).map Grid.toRows)
private def box17503_11_gram1131_left : Option (Grid 11) := box17503_11_gram1131_leftRows.map Grid.ofRows
private theorem box17503_11_gram1131_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1131_run0 0 0 8 10 (-49660330265027) false = box17503_11_gram1131_left := by decide +kernel

private def box17503_11_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1131_run0 0 0 8 10 (-49660330265027) true).map Grid.toRows)
private def box17503_11_gram1131_right : Option (Grid 11) := box17503_11_gram1131_rightRows.map Grid.ofRows
private theorem box17503_11_gram1131_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1131_run0 0 0 8 10 (-49660330265027) true = box17503_11_gram1131_right := by decide +kernel

private theorem box17503_11_gram1132_run : box17503_11_gram1131_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1131_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1131_left

private def box17503_11_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1131_left 0 0 1 8 (54068895662763) false).map Grid.toRows)
private def box17503_11_gram1132_left : Option (Grid 11) := box17503_11_gram1132_leftRows.map Grid.ofRows
private theorem box17503_11_gram1132_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1131_left 0 0 1 8 (54068895662763) false = box17503_11_gram1132_left := by decide +kernel

private def box17503_11_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1131_left 0 0 1 8 (54068895662763) true).map Grid.toRows)
private def box17503_11_gram1132_right : Option (Grid 11) := box17503_11_gram1132_rightRows.map Grid.ofRows
private theorem box17503_11_gram1132_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1131_left 0 0 1 8 (54068895662763) true = box17503_11_gram1132_right := by decide +kernel

private def box17503_11_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1132_left.bind (run row17503Orientation.signs 7 0x40314310403143104031438184a1))).map Grid.toRows)
private def box17503_11_gram1133_run0 : Option (Grid 11) := box17503_11_gram1133_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1133_run0_eq : (box17503_11_gram1132_left.bind (run row17503Orientation.signs 7 0x40314310403143104031438184a1)) = box17503_11_gram1133_run0 := by decide +kernel

private theorem box17503_11_gram1133_run : box17503_11_gram1132_left.bind (run row17503Orientation.signs 7 0x40314310403143104031438184a1) = box17503_11_gram1133_run0 :=
  box17503_11_gram1133_run0_eq

private def box17503_11_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1133_run0 0 0 1 10 (174423483979417) false).map Grid.toRows)
private def box17503_11_gram1133_left : Option (Grid 11) := box17503_11_gram1133_leftRows.map Grid.ofRows
private theorem box17503_11_gram1133_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1133_run0 0 0 1 10 (174423483979417) false = box17503_11_gram1133_left := by decide +kernel

private def box17503_11_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1133_run0 0 0 1 10 (174423483979417) true).map Grid.toRows)
private def box17503_11_gram1133_right : Option (Grid 11) := box17503_11_gram1133_rightRows.map Grid.ofRows
private theorem box17503_11_gram1133_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1133_run0 0 0 1 10 (174423483979417) true = box17503_11_gram1133_right := by decide +kernel

private def box17503_11_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1133_left.bind (run row17503Orientation.signs 5 0xa180a14080a140a1a081))).map Grid.toRows)
private def box17503_11_gram1134_run0 : Option (Grid 11) := box17503_11_gram1134_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1134_run0_eq : (box17503_11_gram1133_left.bind (run row17503Orientation.signs 5 0xa180a14080a140a1a081)) = box17503_11_gram1134_run0 := by decide +kernel

private theorem box17503_11_gram1134_run : box17503_11_gram1133_left.bind (run row17503Orientation.signs 5 0xa180a14080a140a1a081) = box17503_11_gram1134_run0 :=
  box17503_11_gram1134_run0_eq

def box17503_11_gram1134 : Tree 11 := .close 5 0xa180a14080a140a1a081
private theorem box17503_11_gram1134_checked : box17503_11_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1133_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1134_run (by decide +kernel)

private def box17503_11_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1133_right.bind (run row17503Orientation.signs 8 0xa081a04181a0a180a14080a1a081a041a03140314310))).map Grid.toRows)
private def box17503_11_gram1135_run0 : Option (Grid 11) := box17503_11_gram1135_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1135_run0_eq : (box17503_11_gram1133_right.bind (run row17503Orientation.signs 8 0xa081a04181a0a180a14080a1a081a041a03140314310)) = box17503_11_gram1135_run0 := by decide +kernel

private def box17503_11_gram1135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1135_run0.bind (run row17503Orientation.signs 3 0xa081a04181a0))).map Grid.toRows)
private def box17503_11_gram1135_run8 : Option (Grid 11) := box17503_11_gram1135_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1135_run8_eq : (box17503_11_gram1135_run0.bind (run row17503Orientation.signs 3 0xa081a04181a0)) = box17503_11_gram1135_run8 := by decide +kernel

private theorem box17503_11_gram1135_run : box17503_11_gram1133_right.bind (run row17503Orientation.signs 11 0xa081a04181a0a180a14080a1a081a041a03140314310) = box17503_11_gram1135_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa081a04181a0a180a14080a1a081a041a03140314310 box17503_11_gram1135_run0_eq (box17503_11_gram1135_run8_eq)

def box17503_11_gram1135 : Tree 11 := .close 11 0xa081a04181a0a180a14080a1a081a041a03140314310
private theorem box17503_11_gram1135_checked : box17503_11_gram1135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1133_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1135_run (by decide +kernel)

def box17503_11_gram1133 : Tree 11 := .split 7 0x40314310403143104031438184a1 1 10 (174423483979417) box17503_11_gram1134 box17503_11_gram1135
private theorem box17503_11_gram1133_checked : box17503_11_gram1133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1132_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1133_run box17503_11_gram1133_left_eq box17503_11_gram1133_right_eq box17503_11_gram1134_checked box17503_11_gram1135_checked

private def box17503_11_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1132_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram1136_run0 : Option (Grid 11) := box17503_11_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1136_run0_eq : (box17503_11_gram1132_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram1136_run0 := by decide +kernel

private theorem box17503_11_gram1136_run : box17503_11_gram1132_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram1136_run0 :=
  box17503_11_gram1136_run0_eq

private def box17503_11_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1136_run0 0 0 1 10 (174423483979417) false).map Grid.toRows)
private def box17503_11_gram1136_left : Option (Grid 11) := box17503_11_gram1136_leftRows.map Grid.ofRows
private theorem box17503_11_gram1136_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1136_run0 0 0 1 10 (174423483979417) false = box17503_11_gram1136_left := by decide +kernel

private def box17503_11_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1136_run0 0 0 1 10 (174423483979417) true).map Grid.toRows)
private def box17503_11_gram1136_right : Option (Grid 11) := box17503_11_gram1136_rightRows.map Grid.ofRows
private theorem box17503_11_gram1136_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1136_run0 0 0 1 10 (174423483979417) true = box17503_11_gram1136_right := by decide +kernel

private theorem box17503_11_gram1137_run : box17503_11_gram1136_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1136_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1136_left

private def box17503_11_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1136_left 0 0 8 10 (-74612961007905) false).map Grid.toRows)
private def box17503_11_gram1137_left : Option (Grid 11) := box17503_11_gram1137_leftRows.map Grid.ofRows
private theorem box17503_11_gram1137_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1136_left 0 0 8 10 (-74612961007905) false = box17503_11_gram1137_left := by decide +kernel

private def box17503_11_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1136_left 0 0 8 10 (-74612961007905) true).map Grid.toRows)
private def box17503_11_gram1137_right : Option (Grid 11) := box17503_11_gram1137_rightRows.map Grid.ofRows
private theorem box17503_11_gram1137_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1136_left 0 0 8 10 (-74612961007905) true = box17503_11_gram1137_right := by decide +kernel

private theorem box17503_11_gram1138_run : box17503_11_gram1137_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1137_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1137_left

private def box17503_11_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1137_left 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram1138_left : Option (Grid 11) := box17503_11_gram1138_leftRows.map Grid.ofRows
private theorem box17503_11_gram1138_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1137_left 0 0 1 8 (78286765506018) false = box17503_11_gram1138_left := by decide +kernel

private def box17503_11_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1137_left 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram1138_right : Option (Grid 11) := box17503_11_gram1138_rightRows.map Grid.ofRows
private theorem box17503_11_gram1138_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1137_left 0 0 1 8 (78286765506018) true = box17503_11_gram1138_right := by decide +kernel

private def box17503_11_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1138_left.bind (run row17503Orientation.signs 8 0x431040989062603280419231403132a021a0a285938491846052438184a082a0a250a310431050a890a440a1a0818031))).map Grid.toRows)
private def box17503_11_gram1139_run0 : Option (Grid 11) := box17503_11_gram1139_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1139_run0_eq : (box17503_11_gram1138_left.bind (run row17503Orientation.signs 8 0x431040989062603280419231403132a021a0a285938491846052438184a082a0a250a310431050a890a440a1a0818031)) = box17503_11_gram1139_run0 := by decide +kernel

private def box17503_11_gram1139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1139_run0.bind (run row17503Orientation.signs 8 0x431040989062603280419231403132a021a0a285938491846052438184a082a0))).map Grid.toRows)
private def box17503_11_gram1139_run8 : Option (Grid 11) := box17503_11_gram1139_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1139_run8_eq : (box17503_11_gram1139_run0.bind (run row17503Orientation.signs 8 0x431040989062603280419231403132a021a0a285938491846052438184a082a0)) = box17503_11_gram1139_run8 := by decide +kernel

private def box17503_11_gram1139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1139_run8.bind (run row17503Orientation.signs 8 0x431040989062603280419231403132a0))).map Grid.toRows)
private def box17503_11_gram1139_run16 : Option (Grid 11) := box17503_11_gram1139_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1139_run16_eq : (box17503_11_gram1139_run8.bind (run row17503Orientation.signs 8 0x431040989062603280419231403132a0)) = box17503_11_gram1139_run16 := by decide +kernel

private theorem box17503_11_gram1139_run : box17503_11_gram1138_left.bind (run row17503Orientation.signs 24 0x431040989062603280419231403132a021a0a285938491846052438184a082a0a250a310431050a890a440a1a0818031) = box17503_11_gram1139_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x431040989062603280419231403132a021a0a285938491846052438184a082a0a250a310431050a890a440a1a0818031 box17503_11_gram1139_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x431040989062603280419231403132a021a0a285938491846052438184a082a0 box17503_11_gram1139_run8_eq (box17503_11_gram1139_run16_eq))

def box17503_11_gram1139 : Tree 11 := .close 24 0x431040989062603280419231403132a021a0a285938491846052438184a082a0a250a310431050a890a440a1a0818031
private theorem box17503_11_gram1139_checked : box17503_11_gram1139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1138_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1139_run (by decide +kernel)

private def box17503_11_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1138_right.bind (run row17503Orientation.signs 8 0x90814081904151a4918484a0a08140818031))).map Grid.toRows)
private def box17503_11_gram1140_run0 : Option (Grid 11) := box17503_11_gram1140_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1140_run0_eq : (box17503_11_gram1138_right.bind (run row17503Orientation.signs 8 0x90814081904151a4918484a0a08140818031)) = box17503_11_gram1140_run0 := by decide +kernel

private def box17503_11_gram1140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1140_run0.bind (run row17503Orientation.signs 1 0x9081))).map Grid.toRows)
private def box17503_11_gram1140_run8 : Option (Grid 11) := box17503_11_gram1140_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1140_run8_eq : (box17503_11_gram1140_run0.bind (run row17503Orientation.signs 1 0x9081)) = box17503_11_gram1140_run8 := by decide +kernel

private theorem box17503_11_gram1140_run : box17503_11_gram1138_right.bind (run row17503Orientation.signs 9 0x90814081904151a4918484a0a08140818031) = box17503_11_gram1140_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90814081904151a4918484a0a08140818031 box17503_11_gram1140_run0_eq (box17503_11_gram1140_run8_eq)

private def box17503_11_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1140_run8 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1140_left : Option (Grid 11) := box17503_11_gram1140_leftRows.map Grid.ofRows
private theorem box17503_11_gram1140_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1140_run8 0 0 1 10 (161947168607978) false = box17503_11_gram1140_left := by decide +kernel

private def box17503_11_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1140_run8 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1140_right : Option (Grid 11) := box17503_11_gram1140_rightRows.map Grid.ofRows
private theorem box17503_11_gram1140_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1140_run8 0 0 1 10 (161947168607978) true = box17503_11_gram1140_right := by decide +kernel

private def box17503_11_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1140_left.bind (run row17503Orientation.signs 8 0x9381a2515198918484a0958051a850a8a081))).map Grid.toRows)
private def box17503_11_gram1141_run0 : Option (Grid 11) := box17503_11_gram1141_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1141_run0_eq : (box17503_11_gram1140_left.bind (run row17503Orientation.signs 8 0x9381a2515198918484a0958051a850a8a081)) = box17503_11_gram1141_run0 := by decide +kernel

private def box17503_11_gram1141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1141_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_11_gram1141_run8 : Option (Grid 11) := box17503_11_gram1141_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1141_run8_eq : (box17503_11_gram1141_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_11_gram1141_run8 := by decide +kernel

private theorem box17503_11_gram1141_run : box17503_11_gram1140_left.bind (run row17503Orientation.signs 9 0x9381a2515198918484a0958051a850a8a081) = box17503_11_gram1141_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9381a2515198918484a0958051a850a8a081 box17503_11_gram1141_run0_eq (box17503_11_gram1141_run8_eq)

private def box17503_11_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1141_run8 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1141_left : Option (Grid 11) := box17503_11_gram1141_leftRows.map Grid.ofRows
private theorem box17503_11_gram1141_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1141_run8 0 0 8 10 (-87089276379344) false = box17503_11_gram1141_left := by decide +kernel

private def box17503_11_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1141_run8 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1141_right : Option (Grid 11) := box17503_11_gram1141_rightRows.map Grid.ofRows
private theorem box17503_11_gram1141_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1141_run8 0 0 8 10 (-87089276379344) true = box17503_11_gram1141_right := by decide +kernel

private def box17503_11_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1141_left.bind (run row17503Orientation.signs 8 0x905292a1a98121a09580a28591849084408184a082a0a25050a8))).map Grid.toRows)
private def box17503_11_gram1142_run0 : Option (Grid 11) := box17503_11_gram1142_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1142_run0_eq : (box17503_11_gram1141_left.bind (run row17503Orientation.signs 8 0x905292a1a98121a09580a28591849084408184a082a0a25050a8)) = box17503_11_gram1142_run0 := by decide +kernel

private def box17503_11_gram1142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1142_run0.bind (run row17503Orientation.signs 5 0x905292a1a98121a09580))).map Grid.toRows)
private def box17503_11_gram1142_run8 : Option (Grid 11) := box17503_11_gram1142_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1142_run8_eq : (box17503_11_gram1142_run0.bind (run row17503Orientation.signs 5 0x905292a1a98121a09580)) = box17503_11_gram1142_run8 := by decide +kernel

private theorem box17503_11_gram1142_run : box17503_11_gram1141_left.bind (run row17503Orientation.signs 13 0x905292a1a98121a09580a28591849084408184a082a0a25050a8) = box17503_11_gram1142_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x905292a1a98121a09580a28591849084408184a082a0a25050a8 box17503_11_gram1142_run0_eq (box17503_11_gram1142_run8_eq)

def box17503_11_gram1142 : Tree 11 := .close 13 0x905292a1a98121a09580a28591849084408184a082a0a25050a8
private theorem box17503_11_gram1142_checked : box17503_11_gram1142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1141_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1142_run (by decide +kernel)

private def box17503_11_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1141_right.bind (run row17503Orientation.signs 8 0xa920a285928590849052a981923184a082a032a021a09580a31050a8a28591849084a081408184a082a0))).map Grid.toRows)
private def box17503_11_gram1143_run0 : Option (Grid 11) := box17503_11_gram1143_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1143_run0_eq : (box17503_11_gram1141_right.bind (run row17503Orientation.signs 8 0xa920a285928590849052a981923184a082a032a021a09580a31050a8a28591849084a081408184a082a0)) = box17503_11_gram1143_run0 := by decide +kernel

private def box17503_11_gram1143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1143_run0.bind (run row17503Orientation.signs 8 0xa920a285928590849052a981923184a082a032a021a09580a310))).map Grid.toRows)
private def box17503_11_gram1143_run8 : Option (Grid 11) := box17503_11_gram1143_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1143_run8_eq : (box17503_11_gram1143_run0.bind (run row17503Orientation.signs 8 0xa920a285928590849052a981923184a082a032a021a09580a310)) = box17503_11_gram1143_run8 := by decide +kernel

private def box17503_11_gram1143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1143_run8.bind (run row17503Orientation.signs 5 0xa920a285928590849052))).map Grid.toRows)
private def box17503_11_gram1143_run16 : Option (Grid 11) := box17503_11_gram1143_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1143_run16_eq : (box17503_11_gram1143_run8.bind (run row17503Orientation.signs 5 0xa920a285928590849052)) = box17503_11_gram1143_run16 := by decide +kernel

private theorem box17503_11_gram1143_run : box17503_11_gram1141_right.bind (run row17503Orientation.signs 21 0xa920a285928590849052a981923184a082a032a021a09580a31050a8a28591849084a081408184a082a0) = box17503_11_gram1143_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa920a285928590849052a981923184a082a032a021a09580a31050a8a28591849084a081408184a082a0 box17503_11_gram1143_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa920a285928590849052a981923184a082a032a021a09580a310 box17503_11_gram1143_run8_eq (box17503_11_gram1143_run16_eq))

def box17503_11_gram1143 : Tree 11 := .close 21 0xa920a285928590849052a981923184a082a032a021a09580a31050a8a28591849084a081408184a082a0
private theorem box17503_11_gram1143_checked : box17503_11_gram1143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1141_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1143_run (by decide +kernel)

def box17503_11_gram1141 : Tree 11 := .split 9 0x9381a2515198918484a0958051a850a8a081 8 10 (-87089276379344) box17503_11_gram1142 box17503_11_gram1143
private theorem box17503_11_gram1141_checked : box17503_11_gram1141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1140_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1141_run box17503_11_gram1141_left_eq box17503_11_gram1141_right_eq box17503_11_gram1142_checked box17503_11_gram1143_checked

private def box17503_11_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1140_right.bind (run row17503Orientation.signs 8 0xa092905292a1a940a920905292a1908121a0a285918484a082a0a28582a0a9809580a25050a8a041))).map Grid.toRows)
private def box17503_11_gram1144_run0 : Option (Grid 11) := box17503_11_gram1144_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1144_run0_eq : (box17503_11_gram1140_right.bind (run row17503Orientation.signs 8 0xa092905292a1a940a920905292a1908121a0a285918484a082a0a28582a0a9809580a25050a8a041)) = box17503_11_gram1144_run0 := by decide +kernel

private def box17503_11_gram1144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1144_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a940a920905292a1908121a0a285918484a0))).map Grid.toRows)
private def box17503_11_gram1144_run8 : Option (Grid 11) := box17503_11_gram1144_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1144_run8_eq : (box17503_11_gram1144_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a940a920905292a1908121a0a285918484a0)) = box17503_11_gram1144_run8 := by decide +kernel

private def box17503_11_gram1144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1144_run8.bind (run row17503Orientation.signs 4 0xa092905292a1a940))).map Grid.toRows)
private def box17503_11_gram1144_run16 : Option (Grid 11) := box17503_11_gram1144_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1144_run16_eq : (box17503_11_gram1144_run8.bind (run row17503Orientation.signs 4 0xa092905292a1a940)) = box17503_11_gram1144_run16 := by decide +kernel

private theorem box17503_11_gram1144_run : box17503_11_gram1140_right.bind (run row17503Orientation.signs 20 0xa092905292a1a940a920905292a1908121a0a285918484a082a0a28582a0a9809580a25050a8a041) = box17503_11_gram1144_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa092905292a1a940a920905292a1908121a0a285918484a082a0a28582a0a9809580a25050a8a041 box17503_11_gram1144_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa092905292a1a940a920905292a1908121a0a285918484a0 box17503_11_gram1144_run8_eq (box17503_11_gram1144_run16_eq))

def box17503_11_gram1144 : Tree 11 := .close 20 0xa092905292a1a940a920905292a1908121a0a285918484a082a0a28582a0a9809580a25050a8a041
private theorem box17503_11_gram1144_checked : box17503_11_gram1144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1140_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1144_run (by decide +kernel)

def box17503_11_gram1140 : Tree 11 := .split 9 0x90814081904151a4918484a0a08140818031 1 10 (161947168607978) box17503_11_gram1141 box17503_11_gram1144
private theorem box17503_11_gram1140_checked : box17503_11_gram1140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1138_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1140_run box17503_11_gram1140_left_eq box17503_11_gram1140_right_eq box17503_11_gram1141_checked box17503_11_gram1144_checked

def box17503_11_gram1138 : Tree 11 := .split 0 0x0 1 8 (78286765506018) box17503_11_gram1139 box17503_11_gram1140
private theorem box17503_11_gram1138_checked : box17503_11_gram1138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1137_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1138_run box17503_11_gram1138_left_eq box17503_11_gram1138_right_eq box17503_11_gram1139_checked box17503_11_gram1140_checked

private def box17503_11_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1137_right.bind (run row17503Orientation.signs 3 0x90a440a1a081))).map Grid.toRows)
private def box17503_11_gram1145_run0 : Option (Grid 11) := box17503_11_gram1145_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1145_run0_eq : (box17503_11_gram1137_right.bind (run row17503Orientation.signs 3 0x90a440a1a081)) = box17503_11_gram1145_run0 := by decide +kernel

private theorem box17503_11_gram1145_run : box17503_11_gram1137_right.bind (run row17503Orientation.signs 3 0x90a440a1a081) = box17503_11_gram1145_run0 :=
  box17503_11_gram1145_run0_eq

private def box17503_11_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1145_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram1145_left : Option (Grid 11) := box17503_11_gram1145_leftRows.map Grid.ofRows
private theorem box17503_11_gram1145_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1145_run0 0 0 1 8 (78286765506018) false = box17503_11_gram1145_left := by decide +kernel

private def box17503_11_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1145_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram1145_right : Option (Grid 11) := box17503_11_gram1145_rightRows.map Grid.ofRows
private theorem box17503_11_gram1145_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1145_run0 0 0 1 8 (78286765506018) true = box17503_11_gram1145_right := by decide +kernel

private def box17503_11_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1145_left.bind (run row17503Orientation.signs 7 0x8041403184a043104381a08184a0))).map Grid.toRows)
private def box17503_11_gram1146_run0 : Option (Grid 11) := box17503_11_gram1146_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1146_run0_eq : (box17503_11_gram1145_left.bind (run row17503Orientation.signs 7 0x8041403184a043104381a08184a0)) = box17503_11_gram1146_run0 := by decide +kernel

private theorem box17503_11_gram1146_run : box17503_11_gram1145_left.bind (run row17503Orientation.signs 7 0x8041403184a043104381a08184a0) = box17503_11_gram1146_run0 :=
  box17503_11_gram1146_run0_eq

def box17503_11_gram1146 : Tree 11 := .close 7 0x8041403184a043104381a08184a0
private theorem box17503_11_gram1146_checked : box17503_11_gram1146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1145_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1146_run (by decide +kernel)

private def box17503_11_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1145_right.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580321042982198a28592859184938143819081403184a082a095804310a28591849084403184a082a0a250431050a84381a081803184a0))).map Grid.toRows)
private def box17503_11_gram1147_run0 : Option (Grid 11) := box17503_11_gram1147_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1147_run0_eq : (box17503_11_gram1145_right.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580321042982198a28592859184938143819081403184a082a095804310a28591849084403184a082a0a250431050a84381a081803184a0)) = box17503_11_gram1147_run0 := by decide +kernel

private def box17503_11_gram1147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1147_run0.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580321042982198a28592859184938143819081403184a082a095804310a28591849084403184a0))).map Grid.toRows)
private def box17503_11_gram1147_run8 : Option (Grid 11) := box17503_11_gram1147_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1147_run8_eq : (box17503_11_gram1147_run0.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580321042982198a28592859184938143819081403184a082a095804310a28591849084403184a0)) = box17503_11_gram1147_run8 := by decide +kernel

private def box17503_11_gram1147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1147_run8.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580321042982198a28592859184938143819081403184a0))).map Grid.toRows)
private def box17503_11_gram1147_run16 : Option (Grid 11) := box17503_11_gram1147_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1147_run16_eq : (box17503_11_gram1147_run8.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580321042982198a28592859184938143819081403184a0)) = box17503_11_gram1147_run16 := by decide +kernel

private def box17503_11_gram1147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1147_run16.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580321042982198))).map Grid.toRows)
private def box17503_11_gram1147_run24 : Option (Grid 11) := box17503_11_gram1147_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1147_run24_eq : (box17503_11_gram1147_run16.bind (run row17503Orientation.signs 8 0x905290429231403142a021a09580321042982198)) = box17503_11_gram1147_run24 := by decide +kernel

private def box17503_11_gram1147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1147_run24.bind (run row17503Orientation.signs 2 0x90529042))).map Grid.toRows)
private def box17503_11_gram1147_run32 : Option (Grid 11) := box17503_11_gram1147_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1147_run32_eq : (box17503_11_gram1147_run24.bind (run row17503Orientation.signs 2 0x90529042)) = box17503_11_gram1147_run32 := by decide +kernel

private theorem box17503_11_gram1147_run : box17503_11_gram1145_right.bind (run row17503Orientation.signs 34 0x905290429231403142a021a09580321042982198a28592859184938143819081403184a082a095804310a28591849084403184a082a0a250431050a84381a081803184a0) = box17503_11_gram1147_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x905290429231403142a021a09580321042982198a28592859184938143819081403184a082a095804310a28591849084403184a082a0a250431050a84381a081803184a0 box17503_11_gram1147_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x905290429231403142a021a09580321042982198a28592859184938143819081403184a082a095804310a28591849084403184a0 box17503_11_gram1147_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x905290429231403142a021a09580321042982198a28592859184938143819081403184a0 box17503_11_gram1147_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x905290429231403142a021a09580321042982198 box17503_11_gram1147_run24_eq (box17503_11_gram1147_run32_eq))))

def box17503_11_gram1147 : Tree 11 := .close 34 0x905290429231403142a021a09580321042982198a28592859184938143819081403184a082a095804310a28591849084403184a082a0a250431050a84381a081803184a0
private theorem box17503_11_gram1147_checked : box17503_11_gram1147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1145_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1147_run (by decide +kernel)

def box17503_11_gram1145 : Tree 11 := .split 3 0x90a440a1a081 1 8 (78286765506018) box17503_11_gram1146 box17503_11_gram1147
private theorem box17503_11_gram1145_checked : box17503_11_gram1145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1137_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1145_run box17503_11_gram1145_left_eq box17503_11_gram1145_right_eq box17503_11_gram1146_checked box17503_11_gram1147_checked

def box17503_11_gram1137 : Tree 11 := .split 0 0x0 8 10 (-74612961007905) box17503_11_gram1138 box17503_11_gram1145
private theorem box17503_11_gram1137_checked : box17503_11_gram1137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1136_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1137_run box17503_11_gram1137_left_eq box17503_11_gram1137_right_eq box17503_11_gram1138_checked box17503_11_gram1145_checked

private def box17503_11_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1136_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_11_gram1148_run0 : Option (Grid 11) := box17503_11_gram1148_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1148_run0_eq : (box17503_11_gram1136_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_11_gram1148_run0 := by decide +kernel

private theorem box17503_11_gram1148_run : box17503_11_gram1136_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_11_gram1148_run0 :=
  box17503_11_gram1148_run0_eq

private def box17503_11_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1148_run0 0 0 8 10 (-74612961007905) false).map Grid.toRows)
private def box17503_11_gram1148_left : Option (Grid 11) := box17503_11_gram1148_leftRows.map Grid.ofRows
private theorem box17503_11_gram1148_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1148_run0 0 0 8 10 (-74612961007905) false = box17503_11_gram1148_left := by decide +kernel

private def box17503_11_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1148_run0 0 0 8 10 (-74612961007905) true).map Grid.toRows)
private def box17503_11_gram1148_right : Option (Grid 11) := box17503_11_gram1148_rightRows.map Grid.ofRows
private theorem box17503_11_gram1148_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1148_run0 0 0 8 10 (-74612961007905) true = box17503_11_gram1148_right := by decide +kernel

private theorem box17503_11_gram1149_run : box17503_11_gram1148_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1148_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1148_left

private def box17503_11_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1148_left 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram1149_left : Option (Grid 11) := box17503_11_gram1149_leftRows.map Grid.ofRows
private theorem box17503_11_gram1149_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1148_left 0 0 1 8 (78286765506018) false = box17503_11_gram1149_left := by decide +kernel

private def box17503_11_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1148_left 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram1149_right : Option (Grid 11) := box17503_11_gram1149_rightRows.map Grid.ofRows
private theorem box17503_11_gram1149_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1148_left 0 0 1 8 (78286765506018) true = box17503_11_gram1149_right := by decide +kernel

private def box17503_11_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1149_left.bind (run row17503Orientation.signs 8 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310a285918490418431403182a043109076a2859184605297814381408184a082a0a250a31050a8a0817081408187318031))).map Grid.toRows)
private def box17503_11_gram1150_run0 : Option (Grid 11) := box17503_11_gram1150_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1150_run0_eq : (box17503_11_gram1149_left.bind (run row17503Orientation.signs 8 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310a285918490418431403182a043109076a2859184605297814381408184a082a0a250a31050a8a0817081408187318031)) = box17503_11_gram1150_run0 := by decide +kernel

private def box17503_11_gram1150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1150_run0.bind (run row17503Orientation.signs 8 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310a285918490418431403182a043109076a2859184605297814381408184a082a0))).map Grid.toRows)
private def box17503_11_gram1150_run8 : Option (Grid 11) := box17503_11_gram1150_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1150_run8_eq : (box17503_11_gram1150_run0.bind (run row17503Orientation.signs 8 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310a285918490418431403182a043109076a2859184605297814381408184a082a0)) = box17503_11_gram1150_run8 := by decide +kernel

private def box17503_11_gram1150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1150_run8.bind (run row17503Orientation.signs 8 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310a285918490418431403182a043109076))).map Grid.toRows)
private def box17503_11_gram1150_run16 : Option (Grid 11) := box17503_11_gram1150_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1150_run16_eq : (box17503_11_gram1150_run8.bind (run row17503Orientation.signs 8 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310a285918490418431403182a043109076)) = box17503_11_gram1150_run16 := by decide +kernel

private def box17503_11_gram1150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1150_run16.bind (run row17503Orientation.signs 8 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310))).map Grid.toRows)
private def box17503_11_gram1150_run24 : Option (Grid 11) := box17503_11_gram1150_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1150_run24_eq : (box17503_11_gram1150_run16.bind (run row17503Orientation.signs 8 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310)) = box17503_11_gram1150_run24 := by decide +kernel

private def box17503_11_gram1150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1150_run24.bind (run row17503Orientation.signs 8 0x90a29052908192a09580a940a920918492a3))).map Grid.toRows)
private def box17503_11_gram1150_run32 : Option (Grid 11) := box17503_11_gram1150_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1150_run32_eq : (box17503_11_gram1150_run24.bind (run row17503Orientation.signs 8 0x90a29052908192a09580a940a920918492a3)) = box17503_11_gram1150_run32 := by decide +kernel

private def box17503_11_gram1150_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1150_run32.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_11_gram1150_run40 : Option (Grid 11) := box17503_11_gram1150_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1150_run40_eq : (box17503_11_gram1150_run32.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_11_gram1150_run40 := by decide +kernel

private theorem box17503_11_gram1150_run : box17503_11_gram1149_left.bind (run row17503Orientation.signs 41 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310a285918490418431403182a043109076a2859184605297814381408184a082a0a250a31050a8a0817081408187318031) = box17503_11_gram1150_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310a285918490418431403182a043109076a2859184605297814381408184a082a0a250a31050a8a0817081408187318031 box17503_11_gram1150_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310a285918490418431403182a043109076a2859184605297814381408184a082a0 box17503_11_gram1150_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310a285918490418431403182a043109076 box17503_11_gram1150_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310 box17503_11_gram1150_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x90a29052908192a09580a940a920918492a3 box17503_11_gram1150_run32_eq (box17503_11_gram1150_run40_eq)))))

def box17503_11_gram1150 : Tree 11 := .close 41 0x90a29052908192a09580a940a920918492a3a943938190818431403132a0a9804310a285918490418431403182a043109076a2859184605297814381408184a082a0a250a31050a8a0817081408187318031
private theorem box17503_11_gram1150_checked : box17503_11_gram1150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1149_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1150_run (by decide +kernel)

private def box17503_11_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1149_right.bind (run row17503Orientation.signs 3 0x91a4a0818031))).map Grid.toRows)
private def box17503_11_gram1151_run0 : Option (Grid 11) := box17503_11_gram1151_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1151_run0_eq : (box17503_11_gram1149_right.bind (run row17503Orientation.signs 3 0x91a4a0818031)) = box17503_11_gram1151_run0 := by decide +kernel

private theorem box17503_11_gram1151_run : box17503_11_gram1149_right.bind (run row17503Orientation.signs 3 0x91a4a0818031) = box17503_11_gram1151_run0 :=
  box17503_11_gram1151_run0_eq

private def box17503_11_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1151_run0 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram1151_left : Option (Grid 11) := box17503_11_gram1151_leftRows.map Grid.ofRows
private theorem box17503_11_gram1151_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1151_run0 0 0 1 10 (186899799350856) false = box17503_11_gram1151_left := by decide +kernel

private def box17503_11_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1151_run0 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram1151_right : Option (Grid 11) := box17503_11_gram1151_rightRows.map Grid.ofRows
private theorem box17503_11_gram1151_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1151_run0 0 0 1 10 (186899799350856) true = box17503_11_gram1151_right := by decide +kernel

private def box17503_11_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1151_left.bind (run row17503Orientation.signs 8 0x908191a4a980908191a482a0a980a285904182a0a25050a891a440a1a981a081))).map Grid.toRows)
private def box17503_11_gram1152_run0 : Option (Grid 11) := box17503_11_gram1152_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1152_run0_eq : (box17503_11_gram1151_left.bind (run row17503Orientation.signs 8 0x908191a4a980908191a482a0a980a285904182a0a25050a891a440a1a981a081)) = box17503_11_gram1152_run0 := by decide +kernel

private def box17503_11_gram1152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1152_run0.bind (run row17503Orientation.signs 8 0x908191a4a980908191a482a0a980a285))).map Grid.toRows)
private def box17503_11_gram1152_run8 : Option (Grid 11) := box17503_11_gram1152_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1152_run8_eq : (box17503_11_gram1152_run0.bind (run row17503Orientation.signs 8 0x908191a4a980908191a482a0a980a285)) = box17503_11_gram1152_run8 := by decide +kernel

private theorem box17503_11_gram1152_run : box17503_11_gram1151_left.bind (run row17503Orientation.signs 16 0x908191a4a980908191a482a0a980a285904182a0a25050a891a440a1a981a081) = box17503_11_gram1152_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x908191a4a980908191a482a0a980a285904182a0a25050a891a440a1a981a081 box17503_11_gram1152_run0_eq (box17503_11_gram1152_run8_eq)

private def box17503_11_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1152_run8 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1152_left : Option (Grid 11) := box17503_11_gram1152_leftRows.map Grid.ofRows
private theorem box17503_11_gram1152_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1152_run8 0 0 8 10 (-87089276379344) false = box17503_11_gram1152_left := by decide +kernel

private def box17503_11_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1152_run8 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1152_right : Option (Grid 11) := box17503_11_gram1152_rightRows.map Grid.ofRows
private theorem box17503_11_gram1152_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1152_run8 0 0 8 10 (-87089276379344) true = box17503_11_gram1152_right := by decide +kernel

private def box17503_11_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1152_left.bind (run row17503Orientation.signs 8 0x905292a1a291a9819081a9219580a92091a490a492a1408184a0a9209062605292a1908121a050a8a28591a4a980))).map Grid.toRows)
private def box17503_11_gram1153_run0 : Option (Grid 11) := box17503_11_gram1153_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1153_run0_eq : (box17503_11_gram1152_left.bind (run row17503Orientation.signs 8 0x905292a1a291a9819081a9219580a92091a490a492a1408184a0a9209062605292a1908121a050a8a28591a4a980)) = box17503_11_gram1153_run0 := by decide +kernel

private def box17503_11_gram1153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1153_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a9819081a9219580a92091a490a492a1408184a0a9209062))).map Grid.toRows)
private def box17503_11_gram1153_run8 : Option (Grid 11) := box17503_11_gram1153_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1153_run8_eq : (box17503_11_gram1153_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a9819081a9219580a92091a490a492a1408184a0a9209062)) = box17503_11_gram1153_run8 := by decide +kernel

private def box17503_11_gram1153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1153_run8.bind (run row17503Orientation.signs 7 0x905292a1a291a9819081a9219580))).map Grid.toRows)
private def box17503_11_gram1153_run16 : Option (Grid 11) := box17503_11_gram1153_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1153_run16_eq : (box17503_11_gram1153_run8.bind (run row17503Orientation.signs 7 0x905292a1a291a9819081a9219580)) = box17503_11_gram1153_run16 := by decide +kernel

private theorem box17503_11_gram1153_run : box17503_11_gram1152_left.bind (run row17503Orientation.signs 23 0x905292a1a291a9819081a9219580a92091a490a492a1408184a0a9209062605292a1908121a050a8a28591a4a980) = box17503_11_gram1153_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905292a1a291a9819081a9219580a92091a490a492a1408184a0a9209062605292a1908121a050a8a28591a4a980 box17503_11_gram1153_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a1a291a9819081a9219580a92091a490a492a1408184a0a9209062 box17503_11_gram1153_run8_eq (box17503_11_gram1153_run16_eq))

def box17503_11_gram1153 : Tree 11 := .close 23 0x905292a1a291a9819081a9219580a92091a490a492a1408184a0a9209062605292a1908121a050a8a28591a4a980
private theorem box17503_11_gram1153_checked : box17503_11_gram1153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1152_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1153_run (by decide +kernel)

private def box17503_11_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1152_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a920a285928591849084a9439062605292a19381438184a082a021a0a9809580a310431050a8a285918440a1a08184a0))).map Grid.toRows)
private def box17503_11_gram1154_run0 : Option (Grid 11) := box17503_11_gram1154_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1154_run0_eq : (box17503_11_gram1152_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a920a285928591849084a9439062605292a19381438184a082a021a0a9809580a310431050a8a285918440a1a08184a0)) = box17503_11_gram1154_run0 := by decide +kernel

private def box17503_11_gram1154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1154_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a920a285928591849084a9439062605292a19381438184a082a021a0a9809580))).map Grid.toRows)
private def box17503_11_gram1154_run8 : Option (Grid 11) := box17503_11_gram1154_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1154_run8_eq : (box17503_11_gram1154_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a920a285928591849084a9439062605292a19381438184a082a021a0a9809580)) = box17503_11_gram1154_run8 := by decide +kernel

private def box17503_11_gram1154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1154_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a920a285928591849084a94390626052))).map Grid.toRows)
private def box17503_11_gram1154_run16 : Option (Grid 11) := box17503_11_gram1154_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1154_run16_eq : (box17503_11_gram1154_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a920a285928591849084a94390626052)) = box17503_11_gram1154_run16 := by decide +kernel

private def box17503_11_gram1154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1154_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_11_gram1154_run24 : Option (Grid 11) := box17503_11_gram1154_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1154_run24_eq : (box17503_11_gram1154_run16.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_11_gram1154_run24 := by decide +kernel

private theorem box17503_11_gram1154_run : box17503_11_gram1152_right.bind (run row17503Orientation.signs 28 0x809490a2905292a1a920a285928591849084a9439062605292a19381438184a082a021a0a9809580a310431050a8a285918440a1a08184a0) = box17503_11_gram1154_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a2905292a1a920a285928591849084a9439062605292a19381438184a082a021a0a9809580a310431050a8a285918440a1a08184a0 box17503_11_gram1154_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a1a920a285928591849084a9439062605292a19381438184a082a021a0a9809580 box17503_11_gram1154_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1a920a285928591849084a94390626052 box17503_11_gram1154_run16_eq (box17503_11_gram1154_run24_eq)))

def box17503_11_gram1154 : Tree 11 := .close 28 0x809490a2905292a1a920a285928591849084a9439062605292a19381438184a082a021a0a9809580a310431050a8a285918440a1a08184a0
private theorem box17503_11_gram1154_checked : box17503_11_gram1154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1152_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1154_run (by decide +kernel)

def box17503_11_gram1152 : Tree 11 := .split 16 0x908191a4a980908191a482a0a980a285904182a0a25050a891a440a1a981a081 8 10 (-87089276379344) box17503_11_gram1153 box17503_11_gram1154
private theorem box17503_11_gram1152_checked : box17503_11_gram1152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1151_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1152_run box17503_11_gram1152_left_eq box17503_11_gram1152_right_eq box17503_11_gram1153_checked box17503_11_gram1154_checked

private def box17503_11_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1151_right.bind (run row17503Orientation.signs 8 0x91a4a9809081321091a482a021a0a980a2859081904182a0a28591a46052a981438182a050a891a487a184a140a1a981a271a041))).map Grid.toRows)
private def box17503_11_gram1155_run0 : Option (Grid 11) := box17503_11_gram1155_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1155_run0_eq : (box17503_11_gram1151_right.bind (run row17503Orientation.signs 8 0x91a4a9809081321091a482a021a0a980a2859081904182a0a28591a46052a981438182a050a891a487a184a140a1a981a271a041)) = box17503_11_gram1155_run0 := by decide +kernel

private def box17503_11_gram1155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1155_run0.bind (run row17503Orientation.signs 8 0x91a4a9809081321091a482a021a0a980a2859081904182a0a28591a46052a981438182a0))).map Grid.toRows)
private def box17503_11_gram1155_run8 : Option (Grid 11) := box17503_11_gram1155_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1155_run8_eq : (box17503_11_gram1155_run0.bind (run row17503Orientation.signs 8 0x91a4a9809081321091a482a021a0a980a2859081904182a0a28591a46052a981438182a0)) = box17503_11_gram1155_run8 := by decide +kernel

private def box17503_11_gram1155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1155_run8.bind (run row17503Orientation.signs 8 0x91a4a9809081321091a482a021a0a980a2859081))).map Grid.toRows)
private def box17503_11_gram1155_run16 : Option (Grid 11) := box17503_11_gram1155_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1155_run16_eq : (box17503_11_gram1155_run8.bind (run row17503Orientation.signs 8 0x91a4a9809081321091a482a021a0a980a2859081)) = box17503_11_gram1155_run16 := by decide +kernel

private def box17503_11_gram1155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1155_run16.bind (run row17503Orientation.signs 2 0x91a4a980))).map Grid.toRows)
private def box17503_11_gram1155_run24 : Option (Grid 11) := box17503_11_gram1155_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1155_run24_eq : (box17503_11_gram1155_run16.bind (run row17503Orientation.signs 2 0x91a4a980)) = box17503_11_gram1155_run24 := by decide +kernel

private theorem box17503_11_gram1155_run : box17503_11_gram1151_right.bind (run row17503Orientation.signs 26 0x91a4a9809081321091a482a021a0a980a2859081904182a0a28591a46052a981438182a050a891a487a184a140a1a981a271a041) = box17503_11_gram1155_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x91a4a9809081321091a482a021a0a980a2859081904182a0a28591a46052a981438182a050a891a487a184a140a1a981a271a041 box17503_11_gram1155_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x91a4a9809081321091a482a021a0a980a2859081904182a0a28591a46052a981438182a0 box17503_11_gram1155_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x91a4a9809081321091a482a021a0a980a2859081 box17503_11_gram1155_run16_eq (box17503_11_gram1155_run24_eq)))

private def box17503_11_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1155_run24 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1155_left : Option (Grid 11) := box17503_11_gram1155_leftRows.map Grid.ofRows
private theorem box17503_11_gram1155_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1155_run24 0 0 8 10 (-87089276379344) false = box17503_11_gram1155_left := by decide +kernel

private def box17503_11_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1155_run24 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1155_right : Option (Grid 11) := box17503_11_gram1155_rightRows.map Grid.ofRows
private theorem box17503_11_gram1155_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1155_run24 0 0 8 10 (-87089276379344) true = box17503_11_gram1155_right := by decide +kernel

private def box17503_11_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1155_left.bind (run row17503Orientation.signs 8 0x312032a882a521a4a25342a0a24032404310429692a39381408142a0a980648053a891a886a7a28591a487a184a1a3819081a980))).map Grid.toRows)
private def box17503_11_gram1156_run0 : Option (Grid 11) := box17503_11_gram1156_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1156_run0_eq : (box17503_11_gram1155_left.bind (run row17503Orientation.signs 8 0x312032a882a521a4a25342a0a24032404310429692a39381408142a0a980648053a891a886a7a28591a487a184a1a3819081a980)) = box17503_11_gram1156_run0 := by decide +kernel

private def box17503_11_gram1156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1156_run0.bind (run row17503Orientation.signs 8 0x312032a882a521a4a25342a0a24032404310429692a39381408142a0a980648053a891a8))).map Grid.toRows)
private def box17503_11_gram1156_run8 : Option (Grid 11) := box17503_11_gram1156_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1156_run8_eq : (box17503_11_gram1156_run0.bind (run row17503Orientation.signs 8 0x312032a882a521a4a25342a0a24032404310429692a39381408142a0a980648053a891a8)) = box17503_11_gram1156_run8 := by decide +kernel

private def box17503_11_gram1156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1156_run8.bind (run row17503Orientation.signs 8 0x312032a882a521a4a25342a0a240324043104296))).map Grid.toRows)
private def box17503_11_gram1156_run16 : Option (Grid 11) := box17503_11_gram1156_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1156_run16_eq : (box17503_11_gram1156_run8.bind (run row17503Orientation.signs 8 0x312032a882a521a4a25342a0a240324043104296)) = box17503_11_gram1156_run16 := by decide +kernel

private def box17503_11_gram1156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1156_run16.bind (run row17503Orientation.signs 2 0x312032a8))).map Grid.toRows)
private def box17503_11_gram1156_run24 : Option (Grid 11) := box17503_11_gram1156_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1156_run24_eq : (box17503_11_gram1156_run16.bind (run row17503Orientation.signs 2 0x312032a8)) = box17503_11_gram1156_run24 := by decide +kernel

private theorem box17503_11_gram1156_run : box17503_11_gram1155_left.bind (run row17503Orientation.signs 26 0x312032a882a521a4a25342a0a24032404310429692a39381408142a0a980648053a891a886a7a28591a487a184a1a3819081a980) = box17503_11_gram1156_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312032a882a521a4a25342a0a24032404310429692a39381408142a0a980648053a891a886a7a28591a487a184a1a3819081a980 box17503_11_gram1156_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a882a521a4a25342a0a24032404310429692a39381408142a0a980648053a891a8 box17503_11_gram1156_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a882a521a4a25342a0a240324043104296 box17503_11_gram1156_run16_eq (box17503_11_gram1156_run24_eq)))

def box17503_11_gram1156 : Tree 11 := .close 26 0x312032a882a521a4a25342a0a24032404310429692a39381408142a0a980648053a891a886a7a28591a487a184a1a3819081a980
private theorem box17503_11_gram1156_checked : box17503_11_gram1156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1155_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1156_run (by decide +kernel)

private def box17503_11_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1155_right.bind (run row17503Orientation.signs 8 0xa04242a04296a285928582a09580648050a886a740a1a081))).map Grid.toRows)
private def box17503_11_gram1157_run0 : Option (Grid 11) := box17503_11_gram1157_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1157_run0_eq : (box17503_11_gram1155_right.bind (run row17503Orientation.signs 8 0xa04242a04296a285928582a09580648050a886a740a1a081)) = box17503_11_gram1157_run0 := by decide +kernel

private def box17503_11_gram1157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1157_run0.bind (run row17503Orientation.signs 4 0xa04242a04296a285))).map Grid.toRows)
private def box17503_11_gram1157_run8 : Option (Grid 11) := box17503_11_gram1157_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1157_run8_eq : (box17503_11_gram1157_run0.bind (run row17503Orientation.signs 4 0xa04242a04296a285)) = box17503_11_gram1157_run8 := by decide +kernel

private theorem box17503_11_gram1157_run : box17503_11_gram1155_right.bind (run row17503Orientation.signs 12 0xa04242a04296a285928582a09580648050a886a740a1a081) = box17503_11_gram1157_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa04242a04296a285928582a09580648050a886a740a1a081 box17503_11_gram1157_run0_eq (box17503_11_gram1157_run8_eq)

def box17503_11_gram1157 : Tree 11 := .close 12 0xa04242a04296a285928582a09580648050a886a740a1a081
private theorem box17503_11_gram1157_checked : box17503_11_gram1157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1155_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1157_run (by decide +kernel)

def box17503_11_gram1155 : Tree 11 := .split 26 0x91a4a9809081321091a482a021a0a980a2859081904182a0a28591a46052a981438182a050a891a487a184a140a1a981a271a041 8 10 (-87089276379344) box17503_11_gram1156 box17503_11_gram1157
private theorem box17503_11_gram1155_checked : box17503_11_gram1155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1151_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1155_run box17503_11_gram1155_left_eq box17503_11_gram1155_right_eq box17503_11_gram1156_checked box17503_11_gram1157_checked

def box17503_11_gram1151 : Tree 11 := .split 3 0x91a4a0818031 1 10 (186899799350856) box17503_11_gram1152 box17503_11_gram1155
private theorem box17503_11_gram1151_checked : box17503_11_gram1151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1149_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1151_run box17503_11_gram1151_left_eq box17503_11_gram1151_right_eq box17503_11_gram1152_checked box17503_11_gram1155_checked

def box17503_11_gram1149 : Tree 11 := .split 0 0x0 1 8 (78286765506018) box17503_11_gram1150 box17503_11_gram1151
private theorem box17503_11_gram1149_checked : box17503_11_gram1149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1148_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1149_run box17503_11_gram1149_left_eq box17503_11_gram1149_right_eq box17503_11_gram1150_checked box17503_11_gram1151_checked

private def box17503_11_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1148_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28584a082a0431040a1a081))).map Grid.toRows)
private def box17503_11_gram1158_run0 : Option (Grid 11) := box17503_11_gram1158_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1158_run0_eq : (box17503_11_gram1148_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28584a082a0431040a1a081)) = box17503_11_gram1158_run0 := by decide +kernel

private def box17503_11_gram1158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1158_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1158_run8 : Option (Grid 11) := box17503_11_gram1158_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1158_run8_eq : (box17503_11_gram1158_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_11_gram1158_run8 := by decide +kernel

private theorem box17503_11_gram1158_run : box17503_11_gram1148_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a0a28584a082a0431040a1a081) = box17503_11_gram1158_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28584a082a0431040a1a081 box17503_11_gram1158_run0_eq (box17503_11_gram1158_run8_eq)

private def box17503_11_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1158_run8 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram1158_left : Option (Grid 11) := box17503_11_gram1158_leftRows.map Grid.ofRows
private theorem box17503_11_gram1158_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1158_run8 0 0 1 8 (78286765506018) false = box17503_11_gram1158_left := by decide +kernel

private def box17503_11_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1158_run8 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram1158_right : Option (Grid 11) := box17503_11_gram1158_rightRows.map Grid.ofRows
private theorem box17503_11_gram1158_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1158_run8 0 0 1 8 (78286765506018) true = box17503_11_gram1158_right := by decide +kernel

private def box17503_11_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1158_left.bind (run row17503Orientation.signs 8 0xa420a21042982198a28592859184954393814381a0418431403184a054a082a042a0a180431053a850a89184a3814381a081408184318031))).map Grid.toRows)
private def box17503_11_gram1159_run0 : Option (Grid 11) := box17503_11_gram1159_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1159_run0_eq : (box17503_11_gram1158_left.bind (run row17503Orientation.signs 8 0xa420a21042982198a28592859184954393814381a0418431403184a054a082a042a0a180431053a850a89184a3814381a081408184318031)) = box17503_11_gram1159_run0 := by decide +kernel

private def box17503_11_gram1159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1159_run0.bind (run row17503Orientation.signs 8 0xa420a21042982198a28592859184954393814381a0418431403184a054a082a042a0a180431053a8))).map Grid.toRows)
private def box17503_11_gram1159_run8 : Option (Grid 11) := box17503_11_gram1159_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1159_run8_eq : (box17503_11_gram1159_run0.bind (run row17503Orientation.signs 8 0xa420a21042982198a28592859184954393814381a0418431403184a054a082a042a0a180431053a8)) = box17503_11_gram1159_run8 := by decide +kernel

private def box17503_11_gram1159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1159_run8.bind (run row17503Orientation.signs 8 0xa420a21042982198a28592859184954393814381a0418431))).map Grid.toRows)
private def box17503_11_gram1159_run16 : Option (Grid 11) := box17503_11_gram1159_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1159_run16_eq : (box17503_11_gram1159_run8.bind (run row17503Orientation.signs 8 0xa420a21042982198a28592859184954393814381a0418431)) = box17503_11_gram1159_run16 := by decide +kernel

private def box17503_11_gram1159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1159_run16.bind (run row17503Orientation.signs 4 0xa420a21042982198))).map Grid.toRows)
private def box17503_11_gram1159_run24 : Option (Grid 11) := box17503_11_gram1159_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1159_run24_eq : (box17503_11_gram1159_run16.bind (run row17503Orientation.signs 4 0xa420a21042982198)) = box17503_11_gram1159_run24 := by decide +kernel

private theorem box17503_11_gram1159_run : box17503_11_gram1158_left.bind (run row17503Orientation.signs 28 0xa420a21042982198a28592859184954393814381a0418431403184a054a082a042a0a180431053a850a89184a3814381a081408184318031) = box17503_11_gram1159_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa420a21042982198a28592859184954393814381a0418431403184a054a082a042a0a180431053a850a89184a3814381a081408184318031 box17503_11_gram1159_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa420a21042982198a28592859184954393814381a0418431403184a054a082a042a0a180431053a8 box17503_11_gram1159_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa420a21042982198a28592859184954393814381a0418431 box17503_11_gram1159_run16_eq (box17503_11_gram1159_run24_eq)))

def box17503_11_gram1159 : Tree 11 := .close 28 0xa420a21042982198a28592859184954393814381a0418431403184a054a082a042a0a180431053a850a89184a3814381a081408184318031
private theorem box17503_11_gram1159_checked : box17503_11_gram1159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1158_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1159_run (by decide +kernel)

private def box17503_11_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1158_right.bind (run row17503Orientation.signs 8 0x9184908184314310918484314031431040314310904140314310a28591844381408184a082a0a0818031))).map Grid.toRows)
private def box17503_11_gram1160_run0 : Option (Grid 11) := box17503_11_gram1160_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1160_run0_eq : (box17503_11_gram1158_right.bind (run row17503Orientation.signs 8 0x9184908184314310918484314031431040314310904140314310a28591844381408184a082a0a0818031)) = box17503_11_gram1160_run0 := by decide +kernel

private def box17503_11_gram1160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1160_run0.bind (run row17503Orientation.signs 8 0x9184908184314310918484314031431040314310904140314310))).map Grid.toRows)
private def box17503_11_gram1160_run8 : Option (Grid 11) := box17503_11_gram1160_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1160_run8_eq : (box17503_11_gram1160_run0.bind (run row17503Orientation.signs 8 0x9184908184314310918484314031431040314310904140314310)) = box17503_11_gram1160_run8 := by decide +kernel

private def box17503_11_gram1160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1160_run8.bind (run row17503Orientation.signs 5 0x91849081843143109184))).map Grid.toRows)
private def box17503_11_gram1160_run16 : Option (Grid 11) := box17503_11_gram1160_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1160_run16_eq : (box17503_11_gram1160_run8.bind (run row17503Orientation.signs 5 0x91849081843143109184)) = box17503_11_gram1160_run16 := by decide +kernel

private theorem box17503_11_gram1160_run : box17503_11_gram1158_right.bind (run row17503Orientation.signs 21 0x9184908184314310918484314031431040314310904140314310a28591844381408184a082a0a0818031) = box17503_11_gram1160_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9184908184314310918484314031431040314310904140314310a28591844381408184a082a0a0818031 box17503_11_gram1160_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9184908184314310918484314031431040314310904140314310 box17503_11_gram1160_run8_eq (box17503_11_gram1160_run16_eq))

private def box17503_11_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1160_run16 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram1160_left : Option (Grid 11) := box17503_11_gram1160_leftRows.map Grid.ofRows
private theorem box17503_11_gram1160_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1160_run16 0 0 1 10 (186899799350856) false = box17503_11_gram1160_left := by decide +kernel

private def box17503_11_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1160_run16 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram1160_right : Option (Grid 11) := box17503_11_gram1160_rightRows.map Grid.ofRows
private theorem box17503_11_gram1160_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1160_run16 0 0 1 10 (186899799350856) true = box17503_11_gram1160_right := by decide +kernel

private def box17503_11_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1160_left.bind (run row17503Orientation.signs 8 0x90529042908142a0958092a84298a285918492a3a9439381438184a082a032a0a980a310431050a840a1a081))).map Grid.toRows)
private def box17503_11_gram1161_run0 : Option (Grid 11) := box17503_11_gram1161_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1161_run0_eq : (box17503_11_gram1160_left.bind (run row17503Orientation.signs 8 0x90529042908142a0958092a84298a285918492a3a9439381438184a082a032a0a980a310431050a840a1a081)) = box17503_11_gram1161_run0 := by decide +kernel

private def box17503_11_gram1161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1161_run0.bind (run row17503Orientation.signs 8 0x90529042908142a0958092a84298a285918492a3a9439381438184a0))).map Grid.toRows)
private def box17503_11_gram1161_run8 : Option (Grid 11) := box17503_11_gram1161_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1161_run8_eq : (box17503_11_gram1161_run0.bind (run row17503Orientation.signs 8 0x90529042908142a0958092a84298a285918492a3a9439381438184a0)) = box17503_11_gram1161_run8 := by decide +kernel

private def box17503_11_gram1161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1161_run8.bind (run row17503Orientation.signs 6 0x90529042908142a0958092a8))).map Grid.toRows)
private def box17503_11_gram1161_run16 : Option (Grid 11) := box17503_11_gram1161_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1161_run16_eq : (box17503_11_gram1161_run8.bind (run row17503Orientation.signs 6 0x90529042908142a0958092a8)) = box17503_11_gram1161_run16 := by decide +kernel

private theorem box17503_11_gram1161_run : box17503_11_gram1160_left.bind (run row17503Orientation.signs 22 0x90529042908142a0958092a84298a285918492a3a9439381438184a082a032a0a980a310431050a840a1a081) = box17503_11_gram1161_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90529042908142a0958092a84298a285918492a3a9439381438184a082a032a0a980a310431050a840a1a081 box17503_11_gram1161_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90529042908142a0958092a84298a285918492a3a9439381438184a0 box17503_11_gram1161_run8_eq (box17503_11_gram1161_run16_eq))

def box17503_11_gram1161 : Tree 11 := .close 22 0x90529042908142a0958092a84298a285918492a3a9439381438184a082a032a0a980a310431050a840a1a081
private theorem box17503_11_gram1161_checked : box17503_11_gram1161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1160_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1161_run (by decide +kernel)

private def box17503_11_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1160_right.bind (run row17503Orientation.signs 8 0x904390a2439290529342a9329281823142314031432132404230213032a993a84298a285918495a392a3a94393a2438184a082a042a032a0a310431093a853a850a8a94340a19381a341a041a980))).map Grid.toRows)
private def box17503_11_gram1162_run0 : Option (Grid 11) := box17503_11_gram1162_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1162_run0_eq : (box17503_11_gram1160_right.bind (run row17503Orientation.signs 8 0x904390a2439290529342a9329281823142314031432132404230213032a993a84298a285918495a392a3a94393a2438184a082a042a032a0a310431093a853a850a8a94340a19381a341a041a980)) = box17503_11_gram1162_run0 := by decide +kernel

private def box17503_11_gram1162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1162_run0.bind (run row17503Orientation.signs 8 0x904390a2439290529342a9329281823142314031432132404230213032a993a84298a285918495a392a3a94393a2438184a082a042a032a0a310431093a8))).map Grid.toRows)
private def box17503_11_gram1162_run8 : Option (Grid 11) := box17503_11_gram1162_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1162_run8_eq : (box17503_11_gram1162_run0.bind (run row17503Orientation.signs 8 0x904390a2439290529342a9329281823142314031432132404230213032a993a84298a285918495a392a3a94393a2438184a082a042a032a0a310431093a8)) = box17503_11_gram1162_run8 := by decide +kernel

private def box17503_11_gram1162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1162_run8.bind (run row17503Orientation.signs 8 0x904390a2439290529342a9329281823142314031432132404230213032a993a84298a285918495a392a3a94393a2))).map Grid.toRows)
private def box17503_11_gram1162_run16 : Option (Grid 11) := box17503_11_gram1162_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1162_run16_eq : (box17503_11_gram1162_run8.bind (run row17503Orientation.signs 8 0x904390a2439290529342a9329281823142314031432132404230213032a993a84298a285918495a392a3a94393a2)) = box17503_11_gram1162_run16 := by decide +kernel

private def box17503_11_gram1162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1162_run16.bind (run row17503Orientation.signs 8 0x904390a2439290529342a9329281823142314031432132404230213032a9))).map Grid.toRows)
private def box17503_11_gram1162_run24 : Option (Grid 11) := box17503_11_gram1162_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1162_run24_eq : (box17503_11_gram1162_run16.bind (run row17503Orientation.signs 8 0x904390a2439290529342a9329281823142314031432132404230213032a9)) = box17503_11_gram1162_run24 := by decide +kernel

private def box17503_11_gram1162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1162_run24.bind (run row17503Orientation.signs 7 0x904390a2439290529342a9329281))).map Grid.toRows)
private def box17503_11_gram1162_run32 : Option (Grid 11) := box17503_11_gram1162_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1162_run32_eq : (box17503_11_gram1162_run24.bind (run row17503Orientation.signs 7 0x904390a2439290529342a9329281)) = box17503_11_gram1162_run32 := by decide +kernel

private theorem box17503_11_gram1162_run : box17503_11_gram1160_right.bind (run row17503Orientation.signs 39 0x904390a2439290529342a9329281823142314031432132404230213032a993a84298a285918495a392a3a94393a2438184a082a042a032a0a310431093a853a850a8a94340a19381a341a041a980) = box17503_11_gram1162_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x904390a2439290529342a9329281823142314031432132404230213032a993a84298a285918495a392a3a94393a2438184a082a042a032a0a310431093a853a850a8a94340a19381a341a041a980 box17503_11_gram1162_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x904390a2439290529342a9329281823142314031432132404230213032a993a84298a285918495a392a3a94393a2438184a082a042a032a0a310431093a8 box17503_11_gram1162_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x904390a2439290529342a9329281823142314031432132404230213032a993a84298a285918495a392a3a94393a2 box17503_11_gram1162_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x904390a2439290529342a9329281823142314031432132404230213032a9 box17503_11_gram1162_run24_eq (box17503_11_gram1162_run32_eq))))

def box17503_11_gram1162 : Tree 11 := .close 39 0x904390a2439290529342a9329281823142314031432132404230213032a993a84298a285918495a392a3a94393a2438184a082a042a032a0a310431093a853a850a8a94340a19381a341a041a980
private theorem box17503_11_gram1162_checked : box17503_11_gram1162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1160_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1162_run (by decide +kernel)

def box17503_11_gram1160 : Tree 11 := .split 21 0x9184908184314310918484314031431040314310904140314310a28591844381408184a082a0a0818031 1 10 (186899799350856) box17503_11_gram1161 box17503_11_gram1162
private theorem box17503_11_gram1160_checked : box17503_11_gram1160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1158_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1160_run box17503_11_gram1160_left_eq box17503_11_gram1160_right_eq box17503_11_gram1161_checked box17503_11_gram1162_checked

def box17503_11_gram1158 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a0a28584a082a0431040a1a081 1 8 (78286765506018) box17503_11_gram1159 box17503_11_gram1160
private theorem box17503_11_gram1158_checked : box17503_11_gram1158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1148_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1158_run box17503_11_gram1158_left_eq box17503_11_gram1158_right_eq box17503_11_gram1159_checked box17503_11_gram1160_checked

def box17503_11_gram1148 : Tree 11 := .split 2 0xa041a031 8 10 (-74612961007905) box17503_11_gram1149 box17503_11_gram1158
private theorem box17503_11_gram1148_checked : box17503_11_gram1148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1136_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1148_run box17503_11_gram1148_left_eq box17503_11_gram1148_right_eq box17503_11_gram1149_checked box17503_11_gram1158_checked

def box17503_11_gram1136 : Tree 11 := .split 1 0x8031 1 10 (174423483979417) box17503_11_gram1137 box17503_11_gram1148
private theorem box17503_11_gram1136_checked : box17503_11_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1132_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1136_run box17503_11_gram1136_left_eq box17503_11_gram1136_right_eq box17503_11_gram1137_checked box17503_11_gram1148_checked

def box17503_11_gram1132 : Tree 11 := .split 0 0x0 1 8 (54068895662763) box17503_11_gram1133 box17503_11_gram1136
private theorem box17503_11_gram1132_checked : box17503_11_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1131_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1132_run box17503_11_gram1132_left_eq box17503_11_gram1132_right_eq box17503_11_gram1133_checked box17503_11_gram1136_checked

private theorem box17503_11_gram1163_run : box17503_11_gram1131_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1131_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1131_right

private def box17503_11_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1131_right 0 0 1 8 (54068895662763) false).map Grid.toRows)
private def box17503_11_gram1163_left : Option (Grid 11) := box17503_11_gram1163_leftRows.map Grid.ofRows
private theorem box17503_11_gram1163_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1131_right 0 0 1 8 (54068895662763) false = box17503_11_gram1163_left := by decide +kernel

private def box17503_11_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1131_right 0 0 1 8 (54068895662763) true).map Grid.toRows)
private def box17503_11_gram1163_right : Option (Grid 11) := box17503_11_gram1163_rightRows.map Grid.ofRows
private theorem box17503_11_gram1163_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1131_right 0 0 1 8 (54068895662763) true = box17503_11_gram1163_right := by decide +kernel

private def box17503_11_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1163_left.bind (run row17503Orientation.signs 7 0x8041403184a043a040a1a381a081))).map Grid.toRows)
private def box17503_11_gram1164_run0 : Option (Grid 11) := box17503_11_gram1164_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1164_run0_eq : (box17503_11_gram1163_left.bind (run row17503Orientation.signs 7 0x8041403184a043a040a1a381a081)) = box17503_11_gram1164_run0 := by decide +kernel

private theorem box17503_11_gram1164_run : box17503_11_gram1163_left.bind (run row17503Orientation.signs 7 0x8041403184a043a040a1a381a081) = box17503_11_gram1164_run0 :=
  box17503_11_gram1164_run0_eq

def box17503_11_gram1164 : Tree 11 := .close 7 0x8041403184a043a040a1a381a081
private theorem box17503_11_gram1164_checked : box17503_11_gram1164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1163_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1164_run (by decide +kernel)

private def box17503_11_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1163_right.bind (run row17503Orientation.signs 8 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403143104381403184a043104381403184a043104381408184a040a1a081a0838031))).map Grid.toRows)
private def box17503_11_gram1165_run0 : Option (Grid 11) := box17503_11_gram1165_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1165_run0_eq : (box17503_11_gram1163_right.bind (run row17503Orientation.signs 8 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403143104381403184a043104381403184a043104381408184a040a1a081a0838031)) = box17503_11_gram1165_run0 := by decide +kernel

private def box17503_11_gram1165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1165_run0.bind (run row17503Orientation.signs 8 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403143104381403184a043104381403184a0))).map Grid.toRows)
private def box17503_11_gram1165_run8 : Option (Grid 11) := box17503_11_gram1165_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1165_run8_eq : (box17503_11_gram1165_run0.bind (run row17503Orientation.signs 8 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403143104381403184a043104381403184a0)) = box17503_11_gram1165_run8 := by decide +kernel

private def box17503_11_gram1165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1165_run8.bind (run row17503Orientation.signs 8 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431080414031))).map Grid.toRows)
private def box17503_11_gram1165_run16 : Option (Grid 11) := box17503_11_gram1165_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1165_run16_eq : (box17503_11_gram1165_run8.bind (run row17503Orientation.signs 8 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431080414031)) = box17503_11_gram1165_run16 := by decide +kernel

private def box17503_11_gram1165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1165_run16.bind (run row17503Orientation.signs 8 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0))).map Grid.toRows)
private def box17503_11_gram1165_run24 : Option (Grid 11) := box17503_11_gram1165_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1165_run24_eq : (box17503_11_gram1165_run16.bind (run row17503Orientation.signs 8 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0)) = box17503_11_gram1165_run24 := by decide +kernel

private def box17503_11_gram1165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1165_run24.bind (run row17503Orientation.signs 8 0x9184438180418431403184a0431043818041403184a0431043818041403184a043104381))).map Grid.toRows)
private def box17503_11_gram1165_run32 : Option (Grid 11) := box17503_11_gram1165_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1165_run32_eq : (box17503_11_gram1165_run24.bind (run row17503Orientation.signs 8 0x9184438180418431403184a0431043818041403184a0431043818041403184a043104381)) = box17503_11_gram1165_run32 := by decide +kernel

private def box17503_11_gram1165_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1165_run32.bind (run row17503Orientation.signs 8 0x9184438180418431403184a04310438180414031))).map Grid.toRows)
private def box17503_11_gram1165_run40 : Option (Grid 11) := box17503_11_gram1165_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1165_run40_eq : (box17503_11_gram1165_run32.bind (run row17503Orientation.signs 8 0x9184438180418431403184a04310438180414031)) = box17503_11_gram1165_run40 := by decide +kernel

private def box17503_11_gram1165_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1165_run40.bind (run row17503Orientation.signs 2 0x91844381))).map Grid.toRows)
private def box17503_11_gram1165_run48 : Option (Grid 11) := box17503_11_gram1165_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1165_run48_eq : (box17503_11_gram1165_run40.bind (run row17503Orientation.signs 2 0x91844381)) = box17503_11_gram1165_run48 := by decide +kernel

private theorem box17503_11_gram1165_run : box17503_11_gram1163_right.bind (run row17503Orientation.signs 50 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403143104381403184a043104381403184a043104381408184a040a1a081a0838031) = box17503_11_gram1165_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403143104381403184a043104381403184a043104381408184a040a1a081a0838031 box17503_11_gram1165_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403143104381403184a043104381403184a0 box17503_11_gram1165_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431080414031 box17503_11_gram1165_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0 box17503_11_gram1165_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x9184438180418431403184a0431043818041403184a0431043818041403184a043104381 box17503_11_gram1165_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x9184438180418431403184a04310438180414031 box17503_11_gram1165_run40_eq (box17503_11_gram1165_run48_eq))))))

private def box17503_11_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1165_run48 0 0 1 10 (174423483979417) false).map Grid.toRows)
private def box17503_11_gram1165_left : Option (Grid 11) := box17503_11_gram1165_leftRows.map Grid.ofRows
private theorem box17503_11_gram1165_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1165_run48 0 0 1 10 (174423483979417) false = box17503_11_gram1165_left := by decide +kernel

private def box17503_11_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1165_run48 0 0 1 10 (174423483979417) true).map Grid.toRows)
private def box17503_11_gram1165_right : Option (Grid 11) := box17503_11_gram1165_rightRows.map Grid.ofRows
private theorem box17503_11_gram1165_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1165_run48 0 0 1 10 (174423483979417) true = box17503_11_gram1165_right := by decide +kernel

private def box17503_11_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1165_left.bind (run row17503Orientation.signs 8 0x90529231903132a021a09580a180a2502130a310321095a850a89384918490848143a9814381a0818041843184a081a021a0a840431090a4a081))).map Grid.toRows)
private def box17503_11_gram1166_run0 : Option (Grid 11) := box17503_11_gram1166_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1166_run0_eq : (box17503_11_gram1165_left.bind (run row17503Orientation.signs 8 0x90529231903132a021a09580a180a2502130a310321095a850a89384918490848143a9814381a0818041843184a081a021a0a840431090a4a081)) = box17503_11_gram1166_run0 := by decide +kernel

private def box17503_11_gram1166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1166_run0.bind (run row17503Orientation.signs 8 0x90529231903132a021a09580a180a2502130a310321095a850a89384918490848143a9814381a0818041))).map Grid.toRows)
private def box17503_11_gram1166_run8 : Option (Grid 11) := box17503_11_gram1166_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1166_run8_eq : (box17503_11_gram1166_run0.bind (run row17503Orientation.signs 8 0x90529231903132a021a09580a180a2502130a310321095a850a89384918490848143a9814381a0818041)) = box17503_11_gram1166_run8 := by decide +kernel

private def box17503_11_gram1166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1166_run8.bind (run row17503Orientation.signs 8 0x90529231903132a021a09580a180a2502130a310321095a850a8))).map Grid.toRows)
private def box17503_11_gram1166_run16 : Option (Grid 11) := box17503_11_gram1166_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1166_run16_eq : (box17503_11_gram1166_run8.bind (run row17503Orientation.signs 8 0x90529231903132a021a09580a180a2502130a310321095a850a8)) = box17503_11_gram1166_run16 := by decide +kernel

private def box17503_11_gram1166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1166_run16.bind (run row17503Orientation.signs 5 0x90529231903132a021a0))).map Grid.toRows)
private def box17503_11_gram1166_run24 : Option (Grid 11) := box17503_11_gram1166_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1166_run24_eq : (box17503_11_gram1166_run16.bind (run row17503Orientation.signs 5 0x90529231903132a021a0)) = box17503_11_gram1166_run24 := by decide +kernel

private theorem box17503_11_gram1166_run : box17503_11_gram1165_left.bind (run row17503Orientation.signs 29 0x90529231903132a021a09580a180a2502130a310321095a850a89384918490848143a9814381a0818041843184a081a021a0a840431090a4a081) = box17503_11_gram1166_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90529231903132a021a09580a180a2502130a310321095a850a89384918490848143a9814381a0818041843184a081a021a0a840431090a4a081 box17503_11_gram1166_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90529231903132a021a09580a180a2502130a310321095a850a89384918490848143a9814381a0818041 box17503_11_gram1166_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90529231903132a021a09580a180a2502130a310321095a850a8 box17503_11_gram1166_run16_eq (box17503_11_gram1166_run24_eq)))

def box17503_11_gram1166 : Tree 11 := .close 29 0x90529231903132a021a09580a180a2502130a310321095a850a89384918490848143a9814381a0818041843184a081a021a0a840431090a4a081
private theorem box17503_11_gram1166_checked : box17503_11_gram1166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1165_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1166_run (by decide +kernel)

private def box17503_11_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1165_right.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431403184a082a0a8404310438180418431403184a0431043818041403184a0431093844381a941a0418041403184a04310))).map Grid.toRows)
private def box17503_11_gram1167_run0 : Option (Grid 11) := box17503_11_gram1167_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1167_run0_eq : (box17503_11_gram1165_right.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431403184a082a0a8404310438180418431403184a0431043818041403184a0431093844381a941a0418041403184a04310)) = box17503_11_gram1167_run0 := by decide +kernel

private def box17503_11_gram1167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1167_run0.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431403184a082a0a8404310438180418431403184a0431043818041403184a04310))).map Grid.toRows)
private def box17503_11_gram1167_run8 : Option (Grid 11) := box17503_11_gram1167_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1167_run8_eq : (box17503_11_gram1167_run0.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431403184a082a0a8404310438180418431403184a0431043818041403184a04310)) = box17503_11_gram1167_run8 := by decide +kernel

private def box17503_11_gram1167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1167_run8.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431403184a082a0a8404310438180418431))).map Grid.toRows)
private def box17503_11_gram1167_run16 : Option (Grid 11) := box17503_11_gram1167_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1167_run16_eq : (box17503_11_gram1167_run8.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431403184a082a0a8404310438180418431)) = box17503_11_gram1167_run16 := by decide +kernel

private def box17503_11_gram1167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1167_run16.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431))).map Grid.toRows)
private def box17503_11_gram1167_run24 : Option (Grid 11) := box17503_11_gram1167_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1167_run24_eq : (box17503_11_gram1167_run16.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431)) = box17503_11_gram1167_run24 := by decide +kernel

private def box17503_11_gram1167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1167_run24.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a2854381804184314031))).map Grid.toRows)
private def box17503_11_gram1167_run32 : Option (Grid 11) := box17503_11_gram1167_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1167_run32_eq : (box17503_11_gram1167_run24.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a2854381804184314031)) = box17503_11_gram1167_run32 := by decide +kernel

private def box17503_11_gram1167_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1167_run32.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a0))).map Grid.toRows)
private def box17503_11_gram1167_run40 : Option (Grid 11) := box17503_11_gram1167_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1167_run40_eq : (box17503_11_gram1167_run32.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a0)) = box17503_11_gram1167_run40 := by decide +kernel

private def box17503_11_gram1167_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1167_run40.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8))).map Grid.toRows)
private def box17503_11_gram1167_run48 : Option (Grid 11) := box17503_11_gram1167_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1167_run48_eq : (box17503_11_gram1167_run40.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8)) = box17503_11_gram1167_run48 := by decide +kernel

private def box17503_11_gram1167_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1167_run48.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a3418041))).map Grid.toRows)
private def box17503_11_gram1167_run56 : Option (Grid 11) := box17503_11_gram1167_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1167_run56_eq : (box17503_11_gram1167_run48.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a3418041)) = box17503_11_gram1167_run56 := by decide +kernel

private def box17503_11_gram1167_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1167_run56.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8))).map Grid.toRows)
private def box17503_11_gram1167_run64 : Option (Grid 11) := box17503_11_gram1167_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1167_run64_eq : (box17503_11_gram1167_run56.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8)) = box17503_11_gram1167_run64 := by decide +kernel

private def box17503_11_gram1167_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1167_run64.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a3419231))).map Grid.toRows)
private def box17503_11_gram1167_run72 : Option (Grid 11) := box17503_11_gram1167_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1167_run72_eq : (box17503_11_gram1167_run64.bind (run row17503Orientation.signs 8 0xa940a9204098a2858094a293a94390626032a081a3419231)) = box17503_11_gram1167_run72 := by decide +kernel

private def box17503_11_gram1167_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1167_run72.bind (run row17503Orientation.signs 4 0xa940a9204098a285))).map Grid.toRows)
private def box17503_11_gram1167_run80 : Option (Grid 11) := box17503_11_gram1167_run80Rows.map Grid.ofRows
private theorem box17503_11_gram1167_run80_eq : (box17503_11_gram1167_run72.bind (run row17503Orientation.signs 4 0xa940a9204098a285)) = box17503_11_gram1167_run80 := by decide +kernel

private theorem box17503_11_gram1167_run : box17503_11_gram1165_right.bind (run row17503Orientation.signs 84 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431403184a082a0a8404310438180418431403184a0431043818041403184a0431093844381a941a0418041403184a04310) = box17503_11_gram1167_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431403184a082a0a8404310438180418431403184a0431043818041403184a0431093844381a941a0418041403184a04310 box17503_11_gram1167_run0_eq (run_from_eq row17503Orientation.signs 8 68 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431403184a082a0a8404310438180418431403184a0431043818041403184a04310 box17503_11_gram1167_run8_eq (run_from_eq row17503Orientation.signs 8 60 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431403184a082a0a8404310438180418431 box17503_11_gram1167_run16_eq (run_from_eq row17503Orientation.signs 8 52 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431 box17503_11_gram1167_run24_eq (run_from_eq row17503Orientation.signs 8 44 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a2854381804184314031 box17503_11_gram1167_run32_eq (run_from_eq row17503Orientation.signs 8 36 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a0 box17503_11_gram1167_run40_eq (run_from_eq row17503Orientation.signs 8 28 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8 box17503_11_gram1167_run48_eq (run_from_eq row17503Orientation.signs 8 20 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a3418041 box17503_11_gram1167_run56_eq (run_from_eq row17503Orientation.signs 8 12 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8 box17503_11_gram1167_run64_eq (run_from_eq row17503Orientation.signs 8 4 0xa940a9204098a2858094a293a94390626032a081a3419231 box17503_11_gram1167_run72_eq (box17503_11_gram1167_run80_eq))))))))))

def box17503_11_gram1167 : Tree 11 := .close 84 0xa940a9204098a2858094a293a94390626032a081a34192319031403182a032a0a8402130431093a8a2859184a293a94381434381a34180418431403184a082a032a0a840431093a8a285a9434381a34180418431403184a082a0a8404310a285438180418431403184a082a0a8404310a285438180418431403184a082a0a8404310438180418431403184a0431043818041403184a0431093844381a941a0418041403184a04310
private theorem box17503_11_gram1167_checked : box17503_11_gram1167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1165_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1167_run (by decide +kernel)

def box17503_11_gram1165 : Tree 11 := .split 50 0x9184438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403143104381403184a043104381403184a043104381408184a040a1a081a0838031 1 10 (174423483979417) box17503_11_gram1166 box17503_11_gram1167
private theorem box17503_11_gram1165_checked : box17503_11_gram1165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1163_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1165_run box17503_11_gram1165_left_eq box17503_11_gram1165_right_eq box17503_11_gram1166_checked box17503_11_gram1167_checked

def box17503_11_gram1163 : Tree 11 := .split 0 0x0 1 8 (54068895662763) box17503_11_gram1164 box17503_11_gram1165
private theorem box17503_11_gram1163_checked : box17503_11_gram1163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1131_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1163_run box17503_11_gram1163_left_eq box17503_11_gram1163_right_eq box17503_11_gram1164_checked box17503_11_gram1165_checked

def box17503_11_gram1131 : Tree 11 := .split 1 0xa041 8 10 (-49660330265027) box17503_11_gram1132 box17503_11_gram1163
theorem box17503_11_gram1131_checked : box17503_11_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1109_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1131_run box17503_11_gram1131_left_eq box17503_11_gram1131_right_eq box17503_11_gram1132_checked box17503_11_gram1163_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

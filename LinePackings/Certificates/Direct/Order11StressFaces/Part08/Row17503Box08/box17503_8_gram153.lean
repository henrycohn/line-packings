module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram105_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_8_gram153_run0 : Option (Grid 11) := box17503_8_gram153_run0Rows.map Grid.ofRows
private theorem box17503_8_gram153_run0_eq : (box17503_8_gram105_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram153_run0 := by decide +kernel

private theorem box17503_8_gram153_run : box17503_8_gram105_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram153_run0 :=
  box17503_8_gram153_run0_eq

private def box17503_8_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram153_run0 0 0 1 10 (71858036567557) false).map Grid.toRows)
private def box17503_8_gram153_left : Option (Grid 11) := box17503_8_gram153_leftRows.map Grid.ofRows
private theorem box17503_8_gram153_left_eq : splitChild? row17503Orientation.signs box17503_8_gram153_run0 0 0 1 10 (71858036567557) false = box17503_8_gram153_left := by decide +kernel

private def box17503_8_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram153_run0 0 0 1 10 (71858036567557) true).map Grid.toRows)
private def box17503_8_gram153_right : Option (Grid 11) := box17503_8_gram153_rightRows.map Grid.ofRows
private theorem box17503_8_gram153_right_eq : splitChild? row17503Orientation.signs box17503_8_gram153_run0 0 0 1 10 (71858036567557) true = box17503_8_gram153_right := by decide +kernel

private def box17503_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram153_left.bind (run row17503Orientation.signs 3 0x904140314381))).map Grid.toRows)
private def box17503_8_gram154_run0 : Option (Grid 11) := box17503_8_gram154_run0Rows.map Grid.ofRows
private theorem box17503_8_gram154_run0_eq : (box17503_8_gram153_left.bind (run row17503Orientation.signs 3 0x904140314381)) = box17503_8_gram154_run0 := by decide +kernel

private theorem box17503_8_gram154_run : box17503_8_gram153_left.bind (run row17503Orientation.signs 3 0x904140314381) = box17503_8_gram154_run0 :=
  box17503_8_gram154_run0_eq

private def box17503_8_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram154_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram154_left : Option (Grid 11) := box17503_8_gram154_leftRows.map Grid.ofRows
private theorem box17503_8_gram154_left_eq : splitChild? row17503Orientation.signs box17503_8_gram154_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram154_left := by decide +kernel

private def box17503_8_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram154_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram154_right : Option (Grid 11) := box17503_8_gram154_rightRows.map Grid.ofRows
private theorem box17503_8_gram154_right_eq : splitChild? row17503Orientation.signs box17503_8_gram154_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram154_right := by decide +kernel

private def box17503_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram154_left.bind (run row17503Orientation.signs 3 0xa94191a884a1))).map Grid.toRows)
private def box17503_8_gram155_run0 : Option (Grid 11) := box17503_8_gram155_run0Rows.map Grid.ofRows
private theorem box17503_8_gram155_run0_eq : (box17503_8_gram154_left.bind (run row17503Orientation.signs 3 0xa94191a884a1)) = box17503_8_gram155_run0 := by decide +kernel

private theorem box17503_8_gram155_run : box17503_8_gram154_left.bind (run row17503Orientation.signs 3 0xa94191a884a1) = box17503_8_gram155_run0 :=
  box17503_8_gram155_run0_eq

private def box17503_8_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram155_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram155_left : Option (Grid 11) := box17503_8_gram155_leftRows.map Grid.ofRows
private theorem box17503_8_gram155_left_eq : splitChild? row17503Orientation.signs box17503_8_gram155_run0 0 0 1 8 (173611780115567) false = box17503_8_gram155_left := by decide +kernel

private def box17503_8_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram155_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram155_right : Option (Grid 11) := box17503_8_gram155_rightRows.map Grid.ofRows
private theorem box17503_8_gram155_right_eq : splitChild? row17503Orientation.signs box17503_8_gram155_run0 0 0 1 8 (173611780115567) true = box17503_8_gram155_right := by decide +kernel

private def box17503_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram155_left.bind (run row17503Orientation.signs 8 0x729692a121a0a98097a19081a0414031a98090a14381a041403184a14381a0818031))).map Grid.toRows)
private def box17503_8_gram156_run0 : Option (Grid 11) := box17503_8_gram156_run0Rows.map Grid.ofRows
private theorem box17503_8_gram156_run0_eq : (box17503_8_gram155_left.bind (run row17503Orientation.signs 8 0x729692a121a0a98097a19081a0414031a98090a14381a041403184a14381a0818031)) = box17503_8_gram156_run0 := by decide +kernel

private def box17503_8_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram156_run0.bind (run row17503Orientation.signs 8 0x729692a121a0a98097a19081a0414031a980))).map Grid.toRows)
private def box17503_8_gram156_run8 : Option (Grid 11) := box17503_8_gram156_run8Rows.map Grid.ofRows
private theorem box17503_8_gram156_run8_eq : (box17503_8_gram156_run0.bind (run row17503Orientation.signs 8 0x729692a121a0a98097a19081a0414031a980)) = box17503_8_gram156_run8 := by decide +kernel

private def box17503_8_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram156_run8.bind (run row17503Orientation.signs 1 0x7296))).map Grid.toRows)
private def box17503_8_gram156_run16 : Option (Grid 11) := box17503_8_gram156_run16Rows.map Grid.ofRows
private theorem box17503_8_gram156_run16_eq : (box17503_8_gram156_run8.bind (run row17503Orientation.signs 1 0x7296)) = box17503_8_gram156_run16 := by decide +kernel

private theorem box17503_8_gram156_run : box17503_8_gram155_left.bind (run row17503Orientation.signs 17 0x729692a121a0a98097a19081a0414031a98090a14381a041403184a14381a0818031) = box17503_8_gram156_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x729692a121a0a98097a19081a0414031a98090a14381a041403184a14381a0818031 box17503_8_gram156_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x729692a121a0a98097a19081a0414031a980 box17503_8_gram156_run8_eq (box17503_8_gram156_run16_eq))

private def box17503_8_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram156_run16 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram156_left : Option (Grid 11) := box17503_8_gram156_leftRows.map Grid.ofRows
private theorem box17503_8_gram156_left_eq : splitChild? row17503Orientation.signs box17503_8_gram156_run16 0 0 1 10 (59235188271882) false = box17503_8_gram156_left := by decide +kernel

private def box17503_8_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram156_run16 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram156_right : Option (Grid 11) := box17503_8_gram156_rightRows.map Grid.ofRows
private theorem box17503_8_gram156_right_eq : splitChild? row17503Orientation.signs box17503_8_gram156_run16 0 0 1 10 (59235188271882) true = box17503_8_gram156_right := by decide +kernel

private def box17503_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram156_left.bind (run row17503Orientation.signs 8 0xa852a27182312180321021a97296927682a597a172a1a27121a0))).map Grid.toRows)
private def box17503_8_gram157_run0 : Option (Grid 11) := box17503_8_gram157_run0Rows.map Grid.ofRows
private theorem box17503_8_gram157_run0_eq : (box17503_8_gram156_left.bind (run row17503Orientation.signs 8 0xa852a27182312180321021a97296927682a597a172a1a27121a0)) = box17503_8_gram157_run0 := by decide +kernel

private def box17503_8_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram157_run0.bind (run row17503Orientation.signs 5 0xa852a271823121803210))).map Grid.toRows)
private def box17503_8_gram157_run8 : Option (Grid 11) := box17503_8_gram157_run8Rows.map Grid.ofRows
private theorem box17503_8_gram157_run8_eq : (box17503_8_gram157_run0.bind (run row17503Orientation.signs 5 0xa852a271823121803210)) = box17503_8_gram157_run8 := by decide +kernel

private theorem box17503_8_gram157_run : box17503_8_gram156_left.bind (run row17503Orientation.signs 13 0xa852a27182312180321021a97296927682a597a172a1a27121a0) = box17503_8_gram157_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa852a27182312180321021a97296927682a597a172a1a27121a0 box17503_8_gram157_run0_eq (box17503_8_gram157_run8_eq)

def box17503_8_gram157 : Tree 11 := .close 13 0xa852a27182312180321021a97296927682a597a172a1a27121a0
private theorem box17503_8_gram157_checked : box17503_8_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram156_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram157_run (by decide +kernel)

private def box17503_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram156_right.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a87296718397a187a184a140a1a081))).map Grid.toRows)
private def box17503_8_gram158_run0 : Option (Grid 11) := box17503_8_gram158_run0Rows.map Grid.ofRows
private theorem box17503_8_gram158_run0_eq : (box17503_8_gram156_right.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a87296718397a187a184a140a1a081)) = box17503_8_gram158_run0 := by decide +kernel

private def box17503_8_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram158_run0.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a597a172a1a271a94142a021a0))).map Grid.toRows)
private def box17503_8_gram158_run8 : Option (Grid 11) := box17503_8_gram158_run8Rows.map Grid.ofRows
private theorem box17503_8_gram158_run8_eq : (box17503_8_gram158_run0.bind (run row17503Orientation.signs 8 0x8321218082404210321021a9927682a597a172a1a271a94142a021a0)) = box17503_8_gram158_run8 := by decide +kernel

private def box17503_8_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram158_run8.bind (run row17503Orientation.signs 6 0x8321218082404210321021a9))).map Grid.toRows)
private def box17503_8_gram158_run16 : Option (Grid 11) := box17503_8_gram158_run16Rows.map Grid.ofRows
private theorem box17503_8_gram158_run16_eq : (box17503_8_gram158_run8.bind (run row17503Orientation.signs 6 0x8321218082404210321021a9)) = box17503_8_gram158_run16 := by decide +kernel

private theorem box17503_8_gram158_run : box17503_8_gram156_right.bind (run row17503Orientation.signs 22 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a87296718397a187a184a140a1a081) = box17503_8_gram158_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a87296718397a187a184a140a1a081 box17503_8_gram158_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8321218082404210321021a9927682a597a172a1a271a94142a021a0 box17503_8_gram158_run8_eq (box17503_8_gram158_run16_eq))

def box17503_8_gram158 : Tree 11 := .close 22 0x8321218082404210321021a9927682a597a172a1a271a94142a021a091a87296718397a187a184a140a1a081
private theorem box17503_8_gram158_checked : box17503_8_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram156_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram158_run (by decide +kernel)

def box17503_8_gram156 : Tree 11 := .split 17 0x729692a121a0a98097a19081a0414031a98090a14381a041403184a14381a0818031 1 10 (59235188271882) box17503_8_gram157 box17503_8_gram158
private theorem box17503_8_gram156_checked : box17503_8_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram155_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram156_run box17503_8_gram156_left_eq box17503_8_gram156_right_eq box17503_8_gram157_checked box17503_8_gram158_checked

private def box17503_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram155_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_8_gram159_run0 : Option (Grid 11) := box17503_8_gram159_run0Rows.map Grid.ofRows
private theorem box17503_8_gram159_run0_eq : (box17503_8_gram155_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_8_gram159_run0 := by decide +kernel

private theorem box17503_8_gram159_run : box17503_8_gram155_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_8_gram159_run0 :=
  box17503_8_gram159_run0_eq

def box17503_8_gram159 : Tree 11 := .close 2 0xa0848431
private theorem box17503_8_gram159_checked : box17503_8_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram155_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram159_run (by decide +kernel)

def box17503_8_gram155 : Tree 11 := .split 3 0xa94191a884a1 1 8 (173611780115567) box17503_8_gram156 box17503_8_gram159
private theorem box17503_8_gram155_checked : box17503_8_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram154_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram155_run box17503_8_gram155_left_eq box17503_8_gram155_right_eq box17503_8_gram156_checked box17503_8_gram159_checked

private def box17503_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram154_right.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_8_gram160_run0 : Option (Grid 11) := box17503_8_gram160_run0Rows.map Grid.ofRows
private theorem box17503_8_gram160_run0_eq : (box17503_8_gram154_right.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_8_gram160_run0 := by decide +kernel

private theorem box17503_8_gram160_run : box17503_8_gram154_right.bind (run row17503Orientation.signs 2 0xa28582a5) = box17503_8_gram160_run0 :=
  box17503_8_gram160_run0_eq

private def box17503_8_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram160_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram160_left : Option (Grid 11) := box17503_8_gram160_leftRows.map Grid.ofRows
private theorem box17503_8_gram160_left_eq : splitChild? row17503Orientation.signs box17503_8_gram160_run0 0 0 1 8 (173611780115567) false = box17503_8_gram160_left := by decide +kernel

private def box17503_8_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram160_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram160_right : Option (Grid 11) := box17503_8_gram160_rightRows.map Grid.ofRows
private theorem box17503_8_gram160_right_eq : splitChild? row17503Orientation.signs box17503_8_gram160_run0 0 0 1 8 (173611780115567) true = box17503_8_gram160_right := by decide +kernel

private def box17503_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram160_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_8_gram161_run0 : Option (Grid 11) := box17503_8_gram161_run0Rows.map Grid.ofRows
private theorem box17503_8_gram161_run0_eq : (box17503_8_gram160_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_8_gram161_run0 := by decide +kernel

private theorem box17503_8_gram161_run : box17503_8_gram160_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_8_gram161_run0 :=
  box17503_8_gram161_run0_eq

private def box17503_8_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram161_run0 0 0 8 10 (-160217974637285) false).map Grid.toRows)
private def box17503_8_gram161_left : Option (Grid 11) := box17503_8_gram161_leftRows.map Grid.ofRows
private theorem box17503_8_gram161_left_eq : splitChild? row17503Orientation.signs box17503_8_gram161_run0 0 0 8 10 (-160217974637285) false = box17503_8_gram161_left := by decide +kernel

private def box17503_8_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram161_run0 0 0 8 10 (-160217974637285) true).map Grid.toRows)
private def box17503_8_gram161_right : Option (Grid 11) := box17503_8_gram161_rightRows.map Grid.ofRows
private theorem box17503_8_gram161_right_eq : splitChild? row17503Orientation.signs box17503_8_gram161_run0 0 0 8 10 (-160217974637285) true = box17503_8_gram161_right := by decide +kernel

private def box17503_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram161_left.bind (run row17503Orientation.signs 2 0xa981a081))).map Grid.toRows)
private def box17503_8_gram162_run0 : Option (Grid 11) := box17503_8_gram162_run0Rows.map Grid.ofRows
private theorem box17503_8_gram162_run0_eq : (box17503_8_gram161_left.bind (run row17503Orientation.signs 2 0xa981a081)) = box17503_8_gram162_run0 := by decide +kernel

private theorem box17503_8_gram162_run : box17503_8_gram161_left.bind (run row17503Orientation.signs 2 0xa981a081) = box17503_8_gram162_run0 :=
  box17503_8_gram162_run0_eq

private def box17503_8_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram162_run0 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram162_left : Option (Grid 11) := box17503_8_gram162_leftRows.map Grid.ofRows
private theorem box17503_8_gram162_left_eq : splitChild? row17503Orientation.signs box17503_8_gram162_run0 0 0 1 10 (59235188271882) false = box17503_8_gram162_left := by decide +kernel

private def box17503_8_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram162_run0 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram162_right : Option (Grid 11) := box17503_8_gram162_rightRows.map Grid.ofRows
private theorem box17503_8_gram162_right_eq : splitChild? row17503Orientation.signs box17503_8_gram162_run0 0 0 1 10 (59235188271882) true = box17503_8_gram162_right := by decide +kernel

private def box17503_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram162_left.bind (run row17503Orientation.signs 5 0x512050a8918484a1a041))).map Grid.toRows)
private def box17503_8_gram163_run0 : Option (Grid 11) := box17503_8_gram163_run0Rows.map Grid.ofRows
private theorem box17503_8_gram163_run0_eq : (box17503_8_gram162_left.bind (run row17503Orientation.signs 5 0x512050a8918484a1a041)) = box17503_8_gram163_run0 := by decide +kernel

private theorem box17503_8_gram163_run : box17503_8_gram162_left.bind (run row17503Orientation.signs 5 0x512050a8918484a1a041) = box17503_8_gram163_run0 :=
  box17503_8_gram163_run0_eq

private def box17503_8_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram163_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram163_left : Option (Grid 11) := box17503_8_gram163_leftRows.map Grid.ofRows
private theorem box17503_8_gram163_left_eq : splitChild? row17503Orientation.signs box17503_8_gram163_run0 0 0 1 8 (161374410411196) false = box17503_8_gram163_left := by decide +kernel

private def box17503_8_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram163_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram163_right : Option (Grid 11) := box17503_8_gram163_rightRows.map Grid.ofRows
private theorem box17503_8_gram163_right_eq : splitChild? row17503Orientation.signs box17503_8_gram163_run0 0 0 1 8 (161374410411196) true = box17503_8_gram163_right := by decide +kernel

private def box17503_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram163_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a051a8a0818031))).map Grid.toRows)
private def box17503_8_gram164_run0 : Option (Grid 11) := box17503_8_gram164_run0Rows.map Grid.ofRows
private theorem box17503_8_gram164_run0_eq : (box17503_8_gram163_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a051a8a0818031)) = box17503_8_gram164_run0 := by decide +kernel

private def box17503_8_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram164_run0.bind (run row17503Orientation.signs 2 0x92769762))).map Grid.toRows)
private def box17503_8_gram164_run8 : Option (Grid 11) := box17503_8_gram164_run8Rows.map Grid.ofRows
private theorem box17503_8_gram164_run8_eq : (box17503_8_gram164_run0.bind (run row17503Orientation.signs 2 0x92769762)) = box17503_8_gram164_run8 := by decide +kernel

private theorem box17503_8_gram164_run : box17503_8_gram163_left.bind (run row17503Orientation.signs 10 0x9276976297a192a172a1a25121a051a8a0818031) = box17503_8_gram164_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9276976297a192a172a1a25121a051a8a0818031 box17503_8_gram164_run0_eq (box17503_8_gram164_run8_eq)

def box17503_8_gram164 : Tree 11 := .close 10 0x9276976297a192a172a1a25121a051a8a0818031
private theorem box17503_8_gram164_checked : box17503_8_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram163_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram164_run (by decide +kernel)

private def box17503_8_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram163_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031))).map Grid.toRows)
private def box17503_8_gram165_run0 : Option (Grid 11) := box17503_8_gram165_run0Rows.map Grid.ofRows
private theorem box17503_8_gram165_run0_eq : (box17503_8_gram163_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031)) = box17503_8_gram165_run0 := by decide +kernel

private def box17503_8_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram165_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8))).map Grid.toRows)
private def box17503_8_gram165_run8 : Option (Grid 11) := box17503_8_gram165_run8Rows.map Grid.ofRows
private theorem box17503_8_gram165_run8_eq : (box17503_8_gram165_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8)) = box17503_8_gram165_run8 := by decide +kernel

private def box17503_8_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram165_run8.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_8_gram165_run16 : Option (Grid 11) := box17503_8_gram165_run16Rows.map Grid.ofRows
private theorem box17503_8_gram165_run16_eq : (box17503_8_gram165_run8.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_8_gram165_run16 := by decide +kernel

private theorem box17503_8_gram165_run : box17503_8_gram163_right.bind (run row17503Orientation.signs 18 0x927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031) = box17503_8_gram165_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031 box17503_8_gram165_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a25121a0a980512051a850a8 box17503_8_gram165_run8_eq (box17503_8_gram165_run16_eq))

def box17503_8_gram165 : Tree 11 := .close 18 0x927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a08184318031
private theorem box17503_8_gram165_checked : box17503_8_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram163_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram165_run (by decide +kernel)

def box17503_8_gram163 : Tree 11 := .split 5 0x512050a8918484a1a041 1 8 (161374410411196) box17503_8_gram164 box17503_8_gram165
private theorem box17503_8_gram163_checked : box17503_8_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram162_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram163_run box17503_8_gram163_left_eq box17503_8_gram163_right_eq box17503_8_gram164_checked box17503_8_gram165_checked

private def box17503_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram162_right.bind (run row17503Orientation.signs 8 0x321021a090a1a0414031438191a884a1a081))).map Grid.toRows)
private def box17503_8_gram166_run0 : Option (Grid 11) := box17503_8_gram166_run0Rows.map Grid.ofRows
private theorem box17503_8_gram166_run0_eq : (box17503_8_gram162_right.bind (run row17503Orientation.signs 8 0x321021a090a1a0414031438191a884a1a081)) = box17503_8_gram166_run0 := by decide +kernel

private def box17503_8_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram166_run0.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_8_gram166_run8 : Option (Grid 11) := box17503_8_gram166_run8Rows.map Grid.ofRows
private theorem box17503_8_gram166_run8_eq : (box17503_8_gram166_run0.bind (run row17503Orientation.signs 1 0x3210)) = box17503_8_gram166_run8 := by decide +kernel

private theorem box17503_8_gram166_run : box17503_8_gram162_right.bind (run row17503Orientation.signs 9 0x321021a090a1a0414031438191a884a1a081) = box17503_8_gram166_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x321021a090a1a0414031438191a884a1a081 box17503_8_gram166_run0_eq (box17503_8_gram166_run8_eq)

private def box17503_8_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram166_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram166_left : Option (Grid 11) := box17503_8_gram166_leftRows.map Grid.ofRows
private theorem box17503_8_gram166_left_eq : splitChild? row17503Orientation.signs box17503_8_gram166_run8 0 0 1 8 (161374410411196) false = box17503_8_gram166_left := by decide +kernel

private def box17503_8_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram166_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram166_right : Option (Grid 11) := box17503_8_gram166_rightRows.map Grid.ofRows
private theorem box17503_8_gram166_right_eq : splitChild? row17503Orientation.signs box17503_8_gram166_run8 0 0 1 8 (161374410411196) true = box17503_8_gram166_right := by decide +kernel

private def box17503_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram166_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251823121a0a980512051a850a8a08190818031))).map Grid.toRows)
private def box17503_8_gram167_run0 : Option (Grid 11) := box17503_8_gram167_run0Rows.map Grid.ofRows
private theorem box17503_8_gram167_run0_eq : (box17503_8_gram166_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251823121a0a980512051a850a8a08190818031)) = box17503_8_gram167_run0 := by decide +kernel

private def box17503_8_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram167_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a2518231))).map Grid.toRows)
private def box17503_8_gram167_run8 : Option (Grid 11) := box17503_8_gram167_run8Rows.map Grid.ofRows
private theorem box17503_8_gram167_run8_eq : (box17503_8_gram167_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a2518231)) = box17503_8_gram167_run8 := by decide +kernel

private def box17503_8_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram167_run8.bind (run row17503Orientation.signs 2 0x21a921a7))).map Grid.toRows)
private def box17503_8_gram167_run16 : Option (Grid 11) := box17503_8_gram167_run16Rows.map Grid.ofRows
private theorem box17503_8_gram167_run16_eq : (box17503_8_gram167_run8.bind (run row17503Orientation.signs 2 0x21a921a7)) = box17503_8_gram167_run16 := by decide +kernel

private theorem box17503_8_gram167_run : box17503_8_gram166_left.bind (run row17503Orientation.signs 18 0x21a921a772969276a28597a192a172a1a251823121a0a980512051a850a8a08190818031) = box17503_8_gram167_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a921a772969276a28597a192a172a1a251823121a0a980512051a850a8a08190818031 box17503_8_gram167_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a921a772969276a28597a192a172a1a2518231 box17503_8_gram167_run8_eq (box17503_8_gram167_run16_eq))

def box17503_8_gram167 : Tree 11 := .close 18 0x21a921a772969276a28597a192a172a1a251823121a0a980512051a850a8a08190818031
private theorem box17503_8_gram167_checked : box17503_8_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram166_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram167_run (by decide +kernel)

private def box17503_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram166_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a8718387a1a08190818031))).map Grid.toRows)
private def box17503_8_gram168_run0 : Option (Grid 11) := box17503_8_gram168_run0Rows.map Grid.ofRows
private theorem box17503_8_gram168_run0_eq : (box17503_8_gram166_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a8718387a1a08190818031)) = box17503_8_gram168_run0 := by decide +kernel

private def box17503_8_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram168_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120))).map Grid.toRows)
private def box17503_8_gram168_run8 : Option (Grid 11) := box17503_8_gram168_run8Rows.map Grid.ofRows
private theorem box17503_8_gram168_run8_eq : (box17503_8_gram168_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a9805120)) = box17503_8_gram168_run8 := by decide +kernel

private theorem box17503_8_gram168_run : box17503_8_gram166_right.bind (run row17503Orientation.signs 16 0x927697a192a172a1a25121a0a980512091a851a850a8718387a1a08190818031) = box17503_8_gram168_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a25121a0a980512091a851a850a8718387a1a08190818031 box17503_8_gram168_run0_eq (box17503_8_gram168_run8_eq)

def box17503_8_gram168 : Tree 11 := .close 16 0x927697a192a172a1a25121a0a980512091a851a850a8718387a1a08190818031
private theorem box17503_8_gram168_checked : box17503_8_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram166_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram168_run (by decide +kernel)

def box17503_8_gram166 : Tree 11 := .split 9 0x321021a090a1a0414031438191a884a1a081 1 8 (161374410411196) box17503_8_gram167 box17503_8_gram168
private theorem box17503_8_gram166_checked : box17503_8_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram162_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram166_run box17503_8_gram166_left_eq box17503_8_gram166_right_eq box17503_8_gram167_checked box17503_8_gram168_checked

def box17503_8_gram162 : Tree 11 := .split 2 0xa981a081 1 10 (59235188271882) box17503_8_gram163 box17503_8_gram166
private theorem box17503_8_gram162_checked : box17503_8_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram161_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram162_run box17503_8_gram162_left_eq box17503_8_gram162_right_eq box17503_8_gram163_checked box17503_8_gram166_checked

private theorem box17503_8_gram169_run : box17503_8_gram161_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram161_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram161_right

private def box17503_8_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram161_right 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram169_left : Option (Grid 11) := box17503_8_gram169_leftRows.map Grid.ofRows
private theorem box17503_8_gram169_left_eq : splitChild? row17503Orientation.signs box17503_8_gram161_right 0 0 1 10 (59235188271882) false = box17503_8_gram169_left := by decide +kernel

private def box17503_8_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram161_right 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram169_right : Option (Grid 11) := box17503_8_gram169_rightRows.map Grid.ofRows
private theorem box17503_8_gram169_right_eq : splitChild? row17503Orientation.signs box17503_8_gram161_right 0 0 1 10 (59235188271882) true = box17503_8_gram169_right := by decide +kernel

private def box17503_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram169_left.bind (run row17503Orientation.signs 8 0xa9419041512050a8918484a1a081a041))).map Grid.toRows)
private def box17503_8_gram170_run0 : Option (Grid 11) := box17503_8_gram170_run0Rows.map Grid.ofRows
private theorem box17503_8_gram170_run0_eq : (box17503_8_gram169_left.bind (run row17503Orientation.signs 8 0xa9419041512050a8918484a1a081a041)) = box17503_8_gram170_run0 := by decide +kernel

private theorem box17503_8_gram170_run : box17503_8_gram169_left.bind (run row17503Orientation.signs 8 0xa9419041512050a8918484a1a081a041) = box17503_8_gram170_run0 :=
  box17503_8_gram170_run0_eq

private def box17503_8_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram170_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram170_left : Option (Grid 11) := box17503_8_gram170_leftRows.map Grid.ofRows
private theorem box17503_8_gram170_left_eq : splitChild? row17503Orientation.signs box17503_8_gram170_run0 0 0 1 8 (161374410411196) false = box17503_8_gram170_left := by decide +kernel

private def box17503_8_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram170_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram170_right : Option (Grid 11) := box17503_8_gram170_rightRows.map Grid.ofRows
private theorem box17503_8_gram170_right_eq : splitChild? row17503Orientation.signs box17503_8_gram170_run0 0 0 1 8 (161374410411196) true = box17503_8_gram170_right := by decide +kernel

private def box17503_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram170_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a890a1a0818031))).map Grid.toRows)
private def box17503_8_gram171_run0 : Option (Grid 11) := box17503_8_gram171_run0Rows.map Grid.ofRows
private theorem box17503_8_gram171_run0_eq : (box17503_8_gram170_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a890a1a0818031)) = box17503_8_gram171_run0 := by decide +kernel

private def box17503_8_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram171_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_8_gram171_run8 : Option (Grid 11) := box17503_8_gram171_run8Rows.map Grid.ofRows
private theorem box17503_8_gram171_run8_eq : (box17503_8_gram171_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_8_gram171_run8 := by decide +kernel

private theorem box17503_8_gram171_run : box17503_8_gram170_left.bind (run row17503Orientation.signs 11 0x927697a192a172a1a25121a0a98051a890a1a0818031) = box17503_8_gram171_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a25121a0a98051a890a1a0818031 box17503_8_gram171_run0_eq (box17503_8_gram171_run8_eq)

def box17503_8_gram171 : Tree 11 := .close 11 0x927697a192a172a1a25121a0a98051a890a1a0818031
private theorem box17503_8_gram171_checked : box17503_8_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram170_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram171_run (by decide +kernel)

private def box17503_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram170_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a890a1a0818031))).map Grid.toRows)
private def box17503_8_gram172_run0 : Option (Grid 11) := box17503_8_gram172_run0Rows.map Grid.ofRows
private theorem box17503_8_gram172_run0_eq : (box17503_8_gram170_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a890a1a0818031)) = box17503_8_gram172_run0 := by decide +kernel

private def box17503_8_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram172_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_8_gram172_run8 : Option (Grid 11) := box17503_8_gram172_run8Rows.map Grid.ofRows
private theorem box17503_8_gram172_run8_eq : (box17503_8_gram172_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_8_gram172_run8 := by decide +kernel

private theorem box17503_8_gram172_run : box17503_8_gram170_right.bind (run row17503Orientation.signs 11 0x927697a192a172a1a25121a0a98051a890a1a0818031) = box17503_8_gram172_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a25121a0a98051a890a1a0818031 box17503_8_gram172_run0_eq (box17503_8_gram172_run8_eq)

def box17503_8_gram172 : Tree 11 := .close 11 0x927697a192a172a1a25121a0a98051a890a1a0818031
private theorem box17503_8_gram172_checked : box17503_8_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram170_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram172_run (by decide +kernel)

def box17503_8_gram170 : Tree 11 := .split 8 0xa9419041512050a8918484a1a081a041 1 8 (161374410411196) box17503_8_gram171 box17503_8_gram172
private theorem box17503_8_gram170_checked : box17503_8_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram169_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram170_run box17503_8_gram170_left_eq box17503_8_gram170_right_eq box17503_8_gram171_checked box17503_8_gram172_checked

private def box17503_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram169_right.bind (run row17503Orientation.signs 4 0xa0419041918484a1))).map Grid.toRows)
private def box17503_8_gram173_run0 : Option (Grid 11) := box17503_8_gram173_run0Rows.map Grid.ofRows
private theorem box17503_8_gram173_run0_eq : (box17503_8_gram169_right.bind (run row17503Orientation.signs 4 0xa0419041918484a1)) = box17503_8_gram173_run0 := by decide +kernel

private theorem box17503_8_gram173_run : box17503_8_gram169_right.bind (run row17503Orientation.signs 4 0xa0419041918484a1) = box17503_8_gram173_run0 :=
  box17503_8_gram173_run0_eq

private def box17503_8_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram173_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram173_left : Option (Grid 11) := box17503_8_gram173_leftRows.map Grid.ofRows
private theorem box17503_8_gram173_left_eq : splitChild? row17503Orientation.signs box17503_8_gram173_run0 0 0 1 8 (161374410411196) false = box17503_8_gram173_left := by decide +kernel

private def box17503_8_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram173_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram173_right : Option (Grid 11) := box17503_8_gram173_rightRows.map Grid.ofRows
private theorem box17503_8_gram173_right_eq : splitChild? row17503Orientation.signs box17503_8_gram173_run0 0 0 1 8 (161374410411196) true = box17503_8_gram173_right := by decide +kernel

private def box17503_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram173_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a981a0818031))).map Grid.toRows)
private def box17503_8_gram174_run0 : Option (Grid 11) := box17503_8_gram174_run0Rows.map Grid.ofRows
private theorem box17503_8_gram174_run0_eq : (box17503_8_gram173_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a981a0818031)) = box17503_8_gram174_run0 := by decide +kernel

private def box17503_8_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram174_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0))).map Grid.toRows)
private def box17503_8_gram174_run8 : Option (Grid 11) := box17503_8_gram174_run8Rows.map Grid.ofRows
private theorem box17503_8_gram174_run8_eq : (box17503_8_gram174_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0)) = box17503_8_gram174_run8 := by decide +kernel

private theorem box17503_8_gram174_run : box17503_8_gram173_left.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a981a0818031) = box17503_8_gram174_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a981a0818031 box17503_8_gram174_run0_eq (box17503_8_gram174_run8_eq)

def box17503_8_gram174 : Tree 11 := .close 16 0x21a77296a28597a192a1a25182a021a0a980512051a850a890a1a981a0818031
private theorem box17503_8_gram174_checked : box17503_8_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram173_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram174_run (by decide +kernel)

private def box17503_8_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram173_right.bind (run row17503Orientation.signs 8 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a981a08184318031))).map Grid.toRows)
private def box17503_8_gram175_run0 : Option (Grid 11) := box17503_8_gram175_run0Rows.map Grid.ofRows
private theorem box17503_8_gram175_run0_eq : (box17503_8_gram173_right.bind (run row17503Orientation.signs 8 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a981a08184318031)) = box17503_8_gram175_run0 := by decide +kernel

private def box17503_8_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram175_run0.bind (run row17503Orientation.signs 8 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184))).map Grid.toRows)
private def box17503_8_gram175_run8 : Option (Grid 11) := box17503_8_gram175_run8Rows.map Grid.ofRows
private theorem box17503_8_gram175_run8_eq : (box17503_8_gram175_run0.bind (run row17503Orientation.signs 8 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184)) = box17503_8_gram175_run8 := by decide +kernel

private def box17503_8_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram175_run8.bind (run row17503Orientation.signs 8 0x75a1752121a0512021a97296927697a192a1))).map Grid.toRows)
private def box17503_8_gram175_run16 : Option (Grid 11) := box17503_8_gram175_run16Rows.map Grid.ofRows
private theorem box17503_8_gram175_run16_eq : (box17503_8_gram175_run8.bind (run row17503Orientation.signs 8 0x75a1752121a0512021a97296927697a192a1)) = box17503_8_gram175_run16 := by decide +kernel

private def box17503_8_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram175_run16.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_8_gram175_run24 : Option (Grid 11) := box17503_8_gram175_run24Rows.map Grid.ofRows
private theorem box17503_8_gram175_run24_eq : (box17503_8_gram175_run16.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_8_gram175_run24 := by decide +kernel

private theorem box17503_8_gram175_run : box17503_8_gram173_right.bind (run row17503Orientation.signs 25 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a981a08184318031) = box17503_8_gram175_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a981a08184318031 box17503_8_gram175_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184 box17503_8_gram175_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x75a1752121a0512021a97296927697a192a1 box17503_8_gram175_run16_eq (box17503_8_gram175_run24_eq)))

def box17503_8_gram175 : Tree 11 := .close 25 0x75a1752121a0512021a97296927697a192a172a1a25121a0a980512051a850a89184908484a190a140a1a981a08184318031
private theorem box17503_8_gram175_checked : box17503_8_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram173_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram175_run (by decide +kernel)

def box17503_8_gram173 : Tree 11 := .split 4 0xa0419041918484a1 1 8 (161374410411196) box17503_8_gram174 box17503_8_gram175
private theorem box17503_8_gram173_checked : box17503_8_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram169_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram173_run box17503_8_gram173_left_eq box17503_8_gram173_right_eq box17503_8_gram174_checked box17503_8_gram175_checked

def box17503_8_gram169 : Tree 11 := .split 0 0x0 1 10 (59235188271882) box17503_8_gram170 box17503_8_gram173
private theorem box17503_8_gram169_checked : box17503_8_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram161_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram169_run box17503_8_gram169_left_eq box17503_8_gram169_right_eq box17503_8_gram170_checked box17503_8_gram173_checked

def box17503_8_gram161 : Tree 11 := .split 4 0x4031438184a18031 8 10 (-160217974637285) box17503_8_gram162 box17503_8_gram169
private theorem box17503_8_gram161_checked : box17503_8_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram160_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram161_run box17503_8_gram161_left_eq box17503_8_gram161_right_eq box17503_8_gram162_checked box17503_8_gram169_checked

private def box17503_8_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram160_right.bind (run row17503Orientation.signs 8 0x321021a0a041403143819041918484a140a1a08184318031))).map Grid.toRows)
private def box17503_8_gram176_run0 : Option (Grid 11) := box17503_8_gram176_run0Rows.map Grid.ofRows
private theorem box17503_8_gram176_run0_eq : (box17503_8_gram160_right.bind (run row17503Orientation.signs 8 0x321021a0a041403143819041918484a140a1a08184318031)) = box17503_8_gram176_run0 := by decide +kernel

private def box17503_8_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram176_run0.bind (run row17503Orientation.signs 4 0x321021a0a0414031))).map Grid.toRows)
private def box17503_8_gram176_run8 : Option (Grid 11) := box17503_8_gram176_run8Rows.map Grid.ofRows
private theorem box17503_8_gram176_run8_eq : (box17503_8_gram176_run0.bind (run row17503Orientation.signs 4 0x321021a0a0414031)) = box17503_8_gram176_run8 := by decide +kernel

private theorem box17503_8_gram176_run : box17503_8_gram160_right.bind (run row17503Orientation.signs 12 0x321021a0a041403143819041918484a140a1a08184318031) = box17503_8_gram176_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x321021a0a041403143819041918484a140a1a08184318031 box17503_8_gram176_run0_eq (box17503_8_gram176_run8_eq)

private def box17503_8_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram176_run8 0 0 8 10 (-160217974637285) false).map Grid.toRows)
private def box17503_8_gram176_left : Option (Grid 11) := box17503_8_gram176_leftRows.map Grid.ofRows
private theorem box17503_8_gram176_left_eq : splitChild? row17503Orientation.signs box17503_8_gram176_run8 0 0 8 10 (-160217974637285) false = box17503_8_gram176_left := by decide +kernel

private def box17503_8_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram176_run8 0 0 8 10 (-160217974637285) true).map Grid.toRows)
private def box17503_8_gram176_right : Option (Grid 11) := box17503_8_gram176_rightRows.map Grid.ofRows
private theorem box17503_8_gram176_right_eq : splitChild? row17503Orientation.signs box17503_8_gram176_run8 0 0 8 10 (-160217974637285) true = box17503_8_gram176_right := by decide +kernel

private def box17503_8_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram176_left.bind (run row17503Orientation.signs 8 0xa852a271823121a0321021a972969276a28597a192a172a1823121a0a98091a8908484a190a140a1a981a081))).map Grid.toRows)
private def box17503_8_gram177_run0 : Option (Grid 11) := box17503_8_gram177_run0Rows.map Grid.ofRows
private theorem box17503_8_gram177_run0_eq : (box17503_8_gram176_left.bind (run row17503Orientation.signs 8 0xa852a271823121a0321021a972969276a28597a192a172a1823121a0a98091a8908484a190a140a1a981a081)) = box17503_8_gram177_run0 := by decide +kernel

private def box17503_8_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram177_run0.bind (run row17503Orientation.signs 8 0xa852a271823121a0321021a972969276a28597a192a172a1823121a0))).map Grid.toRows)
private def box17503_8_gram177_run8 : Option (Grid 11) := box17503_8_gram177_run8Rows.map Grid.ofRows
private theorem box17503_8_gram177_run8_eq : (box17503_8_gram177_run0.bind (run row17503Orientation.signs 8 0xa852a271823121a0321021a972969276a28597a192a172a1823121a0)) = box17503_8_gram177_run8 := by decide +kernel

private def box17503_8_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram177_run8.bind (run row17503Orientation.signs 6 0xa852a271823121a0321021a9))).map Grid.toRows)
private def box17503_8_gram177_run16 : Option (Grid 11) := box17503_8_gram177_run16Rows.map Grid.ofRows
private theorem box17503_8_gram177_run16_eq : (box17503_8_gram177_run8.bind (run row17503Orientation.signs 6 0xa852a271823121a0321021a9)) = box17503_8_gram177_run16 := by decide +kernel

private theorem box17503_8_gram177_run : box17503_8_gram176_left.bind (run row17503Orientation.signs 22 0xa852a271823121a0321021a972969276a28597a192a172a1823121a0a98091a8908484a190a140a1a981a081) = box17503_8_gram177_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa852a271823121a0321021a972969276a28597a192a172a1823121a0a98091a8908484a190a140a1a981a081 box17503_8_gram177_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa852a271823121a0321021a972969276a28597a192a172a1823121a0 box17503_8_gram177_run8_eq (box17503_8_gram177_run16_eq))

def box17503_8_gram177 : Tree 11 := .close 22 0xa852a271823121a0321021a972969276a28597a192a172a1823121a0a98091a8908484a190a140a1a981a081
private theorem box17503_8_gram177_checked : box17503_8_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram176_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram177_run (by decide +kernel)

private def box17503_8_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram176_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_8_gram178_run0 : Option (Grid 11) := box17503_8_gram178_run0Rows.map Grid.ofRows
private theorem box17503_8_gram178_run0_eq : (box17503_8_gram176_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_8_gram178_run0 := by decide +kernel

private theorem box17503_8_gram178_run : box17503_8_gram176_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_8_gram178_run0 :=
  box17503_8_gram178_run0_eq

private def box17503_8_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram178_run0 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram178_left : Option (Grid 11) := box17503_8_gram178_leftRows.map Grid.ofRows
private theorem box17503_8_gram178_left_eq : splitChild? row17503Orientation.signs box17503_8_gram178_run0 0 0 1 10 (59235188271882) false = box17503_8_gram178_left := by decide +kernel

private def box17503_8_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram178_run0 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram178_right : Option (Grid 11) := box17503_8_gram178_rightRows.map Grid.ofRows
private theorem box17503_8_gram178_right_eq : splitChild? row17503Orientation.signs box17503_8_gram178_run0 0 0 1 10 (59235188271882) true = box17503_8_gram178_right := by decide +kernel

private def box17503_8_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram178_left.bind (run row17503Orientation.signs 8 0x428082404298927682a572a1a271a25142a021a0512051a850a8729697a184a192a140a1a941a04121a0))).map Grid.toRows)
private def box17503_8_gram179_run0 : Option (Grid 11) := box17503_8_gram179_run0Rows.map Grid.ofRows
private theorem box17503_8_gram179_run0_eq : (box17503_8_gram178_left.bind (run row17503Orientation.signs 8 0x428082404298927682a572a1a271a25142a021a0512051a850a8729697a184a192a140a1a941a04121a0)) = box17503_8_gram179_run0 := by decide +kernel

private def box17503_8_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram179_run0.bind (run row17503Orientation.signs 8 0x428082404298927682a572a1a271a25142a021a0512051a850a8))).map Grid.toRows)
private def box17503_8_gram179_run8 : Option (Grid 11) := box17503_8_gram179_run8Rows.map Grid.ofRows
private theorem box17503_8_gram179_run8_eq : (box17503_8_gram179_run0.bind (run row17503Orientation.signs 8 0x428082404298927682a572a1a271a25142a021a0512051a850a8)) = box17503_8_gram179_run8 := by decide +kernel

private def box17503_8_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram179_run8.bind (run row17503Orientation.signs 5 0x428082404298927682a5))).map Grid.toRows)
private def box17503_8_gram179_run16 : Option (Grid 11) := box17503_8_gram179_run16Rows.map Grid.ofRows
private theorem box17503_8_gram179_run16_eq : (box17503_8_gram179_run8.bind (run row17503Orientation.signs 5 0x428082404298927682a5)) = box17503_8_gram179_run16 := by decide +kernel

private theorem box17503_8_gram179_run : box17503_8_gram178_left.bind (run row17503Orientation.signs 21 0x428082404298927682a572a1a271a25142a021a0512051a850a8729697a184a192a140a1a941a04121a0) = box17503_8_gram179_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x428082404298927682a572a1a271a25142a021a0512051a850a8729697a184a192a140a1a941a04121a0 box17503_8_gram179_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x428082404298927682a572a1a271a25142a021a0512051a850a8 box17503_8_gram179_run8_eq (box17503_8_gram179_run16_eq))

def box17503_8_gram179 : Tree 11 := .close 21 0x428082404298927682a572a1a271a25142a021a0512051a850a8729697a184a192a140a1a941a04121a0
private theorem box17503_8_gram179_checked : box17503_8_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram178_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram179_run (by decide +kernel)

private def box17503_8_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram178_right.bind (run row17503Orientation.signs 8 0x83212130321021a932a821a77296927682a5a28597a192a172a1a271a251a941823121a05120a31091a851a850a8729697a192a1a081a941))).map Grid.toRows)
private def box17503_8_gram180_run0 : Option (Grid 11) := box17503_8_gram180_run0Rows.map Grid.ofRows
private theorem box17503_8_gram180_run0_eq : (box17503_8_gram178_right.bind (run row17503Orientation.signs 8 0x83212130321021a932a821a77296927682a5a28597a192a172a1a271a251a941823121a05120a31091a851a850a8729697a192a1a081a941)) = box17503_8_gram180_run0 := by decide +kernel

private def box17503_8_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram180_run0.bind (run row17503Orientation.signs 8 0x83212130321021a932a821a77296927682a5a28597a192a172a1a271a251a941823121a05120a310))).map Grid.toRows)
private def box17503_8_gram180_run8 : Option (Grid 11) := box17503_8_gram180_run8Rows.map Grid.ofRows
private theorem box17503_8_gram180_run8_eq : (box17503_8_gram180_run0.bind (run row17503Orientation.signs 8 0x83212130321021a932a821a77296927682a5a28597a192a172a1a271a251a941823121a05120a310)) = box17503_8_gram180_run8 := by decide +kernel

private def box17503_8_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram180_run8.bind (run row17503Orientation.signs 8 0x83212130321021a932a821a77296927682a5a28597a192a1))).map Grid.toRows)
private def box17503_8_gram180_run16 : Option (Grid 11) := box17503_8_gram180_run16Rows.map Grid.ofRows
private theorem box17503_8_gram180_run16_eq : (box17503_8_gram180_run8.bind (run row17503Orientation.signs 8 0x83212130321021a932a821a77296927682a5a28597a192a1)) = box17503_8_gram180_run16 := by decide +kernel

private def box17503_8_gram180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram180_run16.bind (run row17503Orientation.signs 4 0x83212130321021a9))).map Grid.toRows)
private def box17503_8_gram180_run24 : Option (Grid 11) := box17503_8_gram180_run24Rows.map Grid.ofRows
private theorem box17503_8_gram180_run24_eq : (box17503_8_gram180_run16.bind (run row17503Orientation.signs 4 0x83212130321021a9)) = box17503_8_gram180_run24 := by decide +kernel

private theorem box17503_8_gram180_run : box17503_8_gram178_right.bind (run row17503Orientation.signs 28 0x83212130321021a932a821a77296927682a5a28597a192a172a1a271a251a941823121a05120a31091a851a850a8729697a192a1a081a941) = box17503_8_gram180_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x83212130321021a932a821a77296927682a5a28597a192a172a1a271a251a941823121a05120a31091a851a850a8729697a192a1a081a941 box17503_8_gram180_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x83212130321021a932a821a77296927682a5a28597a192a172a1a271a251a941823121a05120a310 box17503_8_gram180_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x83212130321021a932a821a77296927682a5a28597a192a1 box17503_8_gram180_run16_eq (box17503_8_gram180_run24_eq)))

def box17503_8_gram180 : Tree 11 := .close 28 0x83212130321021a932a821a77296927682a5a28597a192a172a1a271a251a941823121a05120a31091a851a850a8729697a192a1a081a941
private theorem box17503_8_gram180_checked : box17503_8_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram178_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram180_run (by decide +kernel)

def box17503_8_gram178 : Tree 11 := .split 1 0x91a8 1 10 (59235188271882) box17503_8_gram179 box17503_8_gram180
private theorem box17503_8_gram178_checked : box17503_8_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram176_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram178_run box17503_8_gram178_left_eq box17503_8_gram178_right_eq box17503_8_gram179_checked box17503_8_gram180_checked

def box17503_8_gram176 : Tree 11 := .split 12 0x321021a0a041403143819041918484a140a1a08184318031 8 10 (-160217974637285) box17503_8_gram177 box17503_8_gram178
private theorem box17503_8_gram176_checked : box17503_8_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram160_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram176_run box17503_8_gram176_left_eq box17503_8_gram176_right_eq box17503_8_gram177_checked box17503_8_gram178_checked

def box17503_8_gram160 : Tree 11 := .split 2 0xa28582a5 1 8 (173611780115567) box17503_8_gram161 box17503_8_gram176
private theorem box17503_8_gram160_checked : box17503_8_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram154_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram160_run box17503_8_gram160_left_eq box17503_8_gram160_right_eq box17503_8_gram161_checked box17503_8_gram176_checked

def box17503_8_gram154 : Tree 11 := .split 3 0x904140314381 8 10 (-172840822932960) box17503_8_gram155 box17503_8_gram160
private theorem box17503_8_gram154_checked : box17503_8_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram153_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram154_run box17503_8_gram154_left_eq box17503_8_gram154_right_eq box17503_8_gram155_checked box17503_8_gram160_checked

private def box17503_8_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram153_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_8_gram181_run0 : Option (Grid 11) := box17503_8_gram181_run0Rows.map Grid.ofRows
private theorem box17503_8_gram181_run0_eq : (box17503_8_gram153_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_8_gram181_run0 := by decide +kernel

private theorem box17503_8_gram181_run : box17503_8_gram153_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_8_gram181_run0 :=
  box17503_8_gram181_run0_eq

private def box17503_8_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram181_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram181_left : Option (Grid 11) := box17503_8_gram181_leftRows.map Grid.ofRows
private theorem box17503_8_gram181_left_eq : splitChild? row17503Orientation.signs box17503_8_gram181_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram181_left := by decide +kernel

private def box17503_8_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram181_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram181_right : Option (Grid 11) := box17503_8_gram181_rightRows.map Grid.ofRows
private theorem box17503_8_gram181_right_eq : splitChild? row17503Orientation.signs box17503_8_gram181_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram181_right := by decide +kernel

private def box17503_8_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram181_left.bind (run row17503Orientation.signs 6 0x619484a964a961a9a94191a8))).map Grid.toRows)
private def box17503_8_gram182_run0 : Option (Grid 11) := box17503_8_gram182_run0Rows.map Grid.ofRows
private theorem box17503_8_gram182_run0_eq : (box17503_8_gram181_left.bind (run row17503Orientation.signs 6 0x619484a964a961a9a94191a8)) = box17503_8_gram182_run0 := by decide +kernel

private theorem box17503_8_gram182_run : box17503_8_gram181_left.bind (run row17503Orientation.signs 6 0x619484a964a961a9a94191a8) = box17503_8_gram182_run0 :=
  box17503_8_gram182_run0_eq

private def box17503_8_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram182_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram182_left : Option (Grid 11) := box17503_8_gram182_leftRows.map Grid.ofRows
private theorem box17503_8_gram182_left_eq : splitChild? row17503Orientation.signs box17503_8_gram182_run0 0 0 1 8 (173611780115567) false = box17503_8_gram182_left := by decide +kernel

private def box17503_8_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram182_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram182_right : Option (Grid 11) := box17503_8_gram182_rightRows.map Grid.ofRows
private theorem box17503_8_gram182_right_eq : splitChild? row17503Orientation.signs box17503_8_gram182_run0 0 0 1 8 (173611780115567) true = box17503_8_gram182_right := by decide +kernel

private def box17503_8_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram182_left.bind (run row17503Orientation.signs 8 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9729692a1a671a041403121a053a8a69797a174a14381a371a0414031a3987483718387a184a140a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram183_run0 : Option (Grid 11) := box17503_8_gram183_run0Rows.map Grid.ofRows
private theorem box17503_8_gram183_run0_eq : (box17503_8_gram182_left.bind (run row17503Orientation.signs 8 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9729692a1a671a041403121a053a8a69797a174a14381a371a0414031a3987483718387a184a140a193814381a0818031)) = box17503_8_gram183_run0 := by decide +kernel

private def box17503_8_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram183_run0.bind (run row17503Orientation.signs 8 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9729692a1a671a041403121a053a8a69797a174a14381a371a0414031a3987483))).map Grid.toRows)
private def box17503_8_gram183_run8 : Option (Grid 11) := box17503_8_gram183_run8Rows.map Grid.ofRows
private theorem box17503_8_gram183_run8_eq : (box17503_8_gram183_run0.bind (run row17503Orientation.signs 8 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9729692a1a671a041403121a053a8a69797a174a14381a371a0414031a3987483)) = box17503_8_gram183_run8 := by decide +kernel

private def box17503_8_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram183_run8.bind (run row17503Orientation.signs 8 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9729692a1a671a041403121a053a8a697))).map Grid.toRows)
private def box17503_8_gram183_run16 : Option (Grid 11) := box17503_8_gram183_run16Rows.map Grid.ofRows
private theorem box17503_8_gram183_run16_eq : (box17503_8_gram183_run8.bind (run row17503Orientation.signs 8 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9729692a1a671a041403121a053a8a697)) = box17503_8_gram183_run16 := by decide +kernel

private def box17503_8_gram183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram183_run16.bind (run row17503Orientation.signs 8 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9))).map Grid.toRows)
private def box17503_8_gram183_run24 : Option (Grid 11) := box17503_8_gram183_run24Rows.map Grid.ofRows
private theorem box17503_8_gram183_run24_eq : (box17503_8_gram183_run16.bind (run row17503Orientation.signs 8 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9)) = box17503_8_gram183_run24 := by decide +kernel

private def box17503_8_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram183_run24.bind (run row17503Orientation.signs 8 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296))).map Grid.toRows)
private def box17503_8_gram183_run32 : Option (Grid 11) := box17503_8_gram183_run32Rows.map Grid.ofRows
private theorem box17503_8_gram183_run32_eq : (box17503_8_gram183_run24.bind (run row17503Orientation.signs 8 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296)) = box17503_8_gram183_run32 := by decide +kernel

private def box17503_8_gram183_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram183_run32.bind (run row17503Orientation.signs 8 0x321021a992a6a296928682a532a5a285824392a1))).map Grid.toRows)
private def box17503_8_gram183_run40 : Option (Grid 11) := box17503_8_gram183_run40Rows.map Grid.ofRows
private theorem box17503_8_gram183_run40_eq : (box17503_8_gram183_run32.bind (run row17503Orientation.signs 8 0x321021a992a6a296928682a532a5a285824392a1)) = box17503_8_gram183_run40 := by decide +kernel

private def box17503_8_gram183_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram183_run40.bind (run row17503Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box17503_8_gram183_run48 : Option (Grid 11) := box17503_8_gram183_run48Rows.map Grid.ofRows
private theorem box17503_8_gram183_run48_eq : (box17503_8_gram183_run40.bind (run row17503Orientation.signs 2 0x321021a9)) = box17503_8_gram183_run48 := by decide +kernel

private theorem box17503_8_gram183_run : box17503_8_gram182_left.bind (run row17503Orientation.signs 50 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9729692a1a671a041403121a053a8a69797a174a14381a371a0414031a3987483718387a184a140a193814381a0818031) = box17503_8_gram183_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9729692a1a671a041403121a053a8a69797a174a14381a371a0414031a3987483718387a184a140a193814381a0818031 box17503_8_gram183_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9729692a1a671a041403121a053a8a69797a174a14381a371a0414031a3987483 box17503_8_gram183_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9729692a1a671a041403121a053a8a697 box17503_8_gram183_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9 box17503_8_gram183_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296 box17503_8_gram183_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a992a6a296928682a532a5a285824392a1 box17503_8_gram183_run40_eq (box17503_8_gram183_run48_eq))))))

def box17503_8_gram183 : Tree 11 := .close 50 0x321021a992a6a296928682a532a5a285824392a1a671a271726142a021a0321061a9a296427682a592a172a1a671a27121a061a9729692a1a671a041403121a053a8a69797a174a14381a371a0414031a3987483718387a184a140a193814381a0818031
private theorem box17503_8_gram183_checked : box17503_8_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram182_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram183_run (by decide +kernel)

private def box17503_8_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram182_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_8_gram184_run0 : Option (Grid 11) := box17503_8_gram184_run0Rows.map Grid.ofRows
private theorem box17503_8_gram184_run0_eq : (box17503_8_gram182_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_8_gram184_run0 := by decide +kernel

private theorem box17503_8_gram184_run : box17503_8_gram182_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_8_gram184_run0 :=
  box17503_8_gram184_run0_eq

def box17503_8_gram184 : Tree 11 := .close 1 0xa081
private theorem box17503_8_gram184_checked : box17503_8_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram182_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram184_run (by decide +kernel)

def box17503_8_gram182 : Tree 11 := .split 6 0x619484a964a961a9a94191a8 1 8 (173611780115567) box17503_8_gram183 box17503_8_gram184
private theorem box17503_8_gram182_checked : box17503_8_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram181_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram182_run box17503_8_gram182_left_eq box17503_8_gram182_right_eq box17503_8_gram183_checked box17503_8_gram184_checked

private theorem box17503_8_gram185_run : box17503_8_gram181_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram181_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram181_right

private def box17503_8_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram181_right 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram185_left : Option (Grid 11) := box17503_8_gram185_leftRows.map Grid.ofRows
private theorem box17503_8_gram185_left_eq : splitChild? row17503Orientation.signs box17503_8_gram181_right 0 0 1 8 (173611780115567) false = box17503_8_gram185_left := by decide +kernel

private def box17503_8_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram181_right 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram185_right : Option (Grid 11) := box17503_8_gram185_rightRows.map Grid.ofRows
private theorem box17503_8_gram185_right_eq : splitChild? row17503Orientation.signs box17503_8_gram181_right 0 0 1 8 (173611780115567) true = box17503_8_gram185_right := by decide +kernel

private def box17503_8_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram185_left.bind (run row17503Orientation.signs 2 0x43818031))).map Grid.toRows)
private def box17503_8_gram186_run0 : Option (Grid 11) := box17503_8_gram186_run0Rows.map Grid.ofRows
private theorem box17503_8_gram186_run0_eq : (box17503_8_gram185_left.bind (run row17503Orientation.signs 2 0x43818031)) = box17503_8_gram186_run0 := by decide +kernel

private theorem box17503_8_gram186_run : box17503_8_gram185_left.bind (run row17503Orientation.signs 2 0x43818031) = box17503_8_gram186_run0 :=
  box17503_8_gram186_run0_eq

private def box17503_8_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram186_run0 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram186_left : Option (Grid 11) := box17503_8_gram186_leftRows.map Grid.ofRows
private theorem box17503_8_gram186_left_eq : splitChild? row17503Orientation.signs box17503_8_gram186_run0 0 0 1 10 (84480884863232) false = box17503_8_gram186_left := by decide +kernel

private def box17503_8_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram186_run0 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram186_right : Option (Grid 11) := box17503_8_gram186_rightRows.map Grid.ofRows
private theorem box17503_8_gram186_right_eq : splitChild? row17503Orientation.signs box17503_8_gram186_run0 0 0 1 10 (84480884863232) true = box17503_8_gram186_right := by decide +kernel

private def box17503_8_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram186_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1))).map Grid.toRows)
private def box17503_8_gram187_run0 : Option (Grid 11) := box17503_8_gram187_run0Rows.map Grid.ofRows
private theorem box17503_8_gram187_run0_eq : (box17503_8_gram186_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1)) = box17503_8_gram187_run0 := by decide +kernel

private theorem box17503_8_gram187_run : box17503_8_gram186_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1) = box17503_8_gram187_run0 :=
  box17503_8_gram187_run0_eq

private def box17503_8_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram187_run0 0 0 8 10 (-160217974637285) false).map Grid.toRows)
private def box17503_8_gram187_left : Option (Grid 11) := box17503_8_gram187_leftRows.map Grid.ofRows
private theorem box17503_8_gram187_left_eq : splitChild? row17503Orientation.signs box17503_8_gram187_run0 0 0 8 10 (-160217974637285) false = box17503_8_gram187_left := by decide +kernel

private def box17503_8_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram187_run0 0 0 8 10 (-160217974637285) true).map Grid.toRows)
private def box17503_8_gram187_right : Option (Grid 11) := box17503_8_gram187_rightRows.map Grid.ofRows
private theorem box17503_8_gram187_right_eq : splitChild? row17503Orientation.signs box17503_8_gram187_run0 0 0 8 10 (-160217974637285) true = box17503_8_gram187_right := by decide +kernel

private def box17503_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram187_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8718387a1a081))).map Grid.toRows)
private def box17503_8_gram188_run0 : Option (Grid 11) := box17503_8_gram188_run0Rows.map Grid.ofRows
private theorem box17503_8_gram188_run0_eq : (box17503_8_gram187_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8718387a1a081)) = box17503_8_gram188_run0 := by decide +kernel

private def box17503_8_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram188_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27132107296))).map Grid.toRows)
private def box17503_8_gram188_run8 : Option (Grid 11) := box17503_8_gram188_run8Rows.map Grid.ofRows
private theorem box17503_8_gram188_run8_eq : (box17503_8_gram188_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27132107296)) = box17503_8_gram188_run8 := by decide +kernel

private def box17503_8_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram188_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_8_gram188_run16 : Option (Grid 11) := box17503_8_gram188_run16Rows.map Grid.ofRows
private theorem box17503_8_gram188_run16_eq : (box17503_8_gram188_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_8_gram188_run16 := by decide +kernel

private theorem box17503_8_gram188_run : box17503_8_gram187_left.bind (run row17503Orientation.signs 18 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8718387a1a081) = box17503_8_gram188_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8718387a1a081 box17503_8_gram188_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28592a18231218082a5a27132107296 box17503_8_gram188_run8_eq (box17503_8_gram188_run16_eq))

def box17503_8_gram188 : Tree 11 := .close 18 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8718387a1a081
private theorem box17503_8_gram188_checked : box17503_8_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram187_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram188_run (by decide +kernel)

private def box17503_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram187_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_8_gram189_run0 : Option (Grid 11) := box17503_8_gram189_run0Rows.map Grid.ofRows
private theorem box17503_8_gram189_run0_eq : (box17503_8_gram187_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_8_gram189_run0 := by decide +kernel

private theorem box17503_8_gram189_run : box17503_8_gram187_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_8_gram189_run0 :=
  box17503_8_gram189_run0_eq

private def box17503_8_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram189_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram189_left : Option (Grid 11) := box17503_8_gram189_leftRows.map Grid.ofRows
private theorem box17503_8_gram189_left_eq : splitChild? row17503Orientation.signs box17503_8_gram189_run0 0 0 1 8 (161374410411196) false = box17503_8_gram189_left := by decide +kernel

private def box17503_8_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram189_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram189_right : Option (Grid 11) := box17503_8_gram189_rightRows.map Grid.ofRows
private theorem box17503_8_gram189_right_eq : splitChild? row17503Orientation.signs box17503_8_gram189_run0 0 0 1 8 (161374410411196) true = box17503_8_gram189_right := by decide +kernel

private def box17503_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram189_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a851a882a5a28597a182a021a0512050a8a381a0818031))).map Grid.toRows)
private def box17503_8_gram190_run0 : Option (Grid 11) := box17503_8_gram190_run0Rows.map Grid.ofRows
private theorem box17503_8_gram190_run0_eq : (box17503_8_gram189_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a851a882a5a28597a182a021a0512050a8a381a0818031)) = box17503_8_gram190_run0 := by decide +kernel

private def box17503_8_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram190_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a851a882a5a285))).map Grid.toRows)
private def box17503_8_gram190_run8 : Option (Grid 11) := box17503_8_gram190_run8Rows.map Grid.ofRows
private theorem box17503_8_gram190_run8_eq : (box17503_8_gram190_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a851a882a5a285)) = box17503_8_gram190_run8 := by decide +kernel

private def box17503_8_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram190_run8.bind (run row17503Orientation.signs 2 0x927692a1))).map Grid.toRows)
private def box17503_8_gram190_run16 : Option (Grid 11) := box17503_8_gram190_run16Rows.map Grid.ofRows
private theorem box17503_8_gram190_run16_eq : (box17503_8_gram190_run8.bind (run row17503Orientation.signs 2 0x927692a1)) = box17503_8_gram190_run16 := by decide +kernel

private theorem box17503_8_gram190_run : box17503_8_gram189_left.bind (run row17503Orientation.signs 18 0x927692a172a1a2512130321032a851a882a5a28597a182a021a0512050a8a381a0818031) = box17503_8_gram190_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927692a172a1a2512130321032a851a882a5a28597a182a021a0512050a8a381a0818031 box17503_8_gram190_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927692a172a1a2512130321032a851a882a5a285 box17503_8_gram190_run8_eq (box17503_8_gram190_run16_eq))

def box17503_8_gram190 : Tree 11 := .close 18 0x927692a172a1a2512130321032a851a882a5a28597a182a021a0512050a8a381a0818031
private theorem box17503_8_gram190_checked : box17503_8_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram189_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram190_run (by decide +kernel)

private def box17503_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram189_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_8_gram191_run0 : Option (Grid 11) := box17503_8_gram191_run0Rows.map Grid.ofRows
private theorem box17503_8_gram191_run0_eq : (box17503_8_gram189_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a140a1a3814381a08184318031)) = box17503_8_gram191_run0 := by decide +kernel

private def box17503_8_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram191_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a87183))).map Grid.toRows)
private def box17503_8_gram191_run8 : Option (Grid 11) := box17503_8_gram191_run8Rows.map Grid.ofRows
private theorem box17503_8_gram191_run8_eq : (box17503_8_gram191_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a87183)) = box17503_8_gram191_run8 := by decide +kernel

private def box17503_8_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram191_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041))).map Grid.toRows)
private def box17503_8_gram191_run16 : Option (Grid 11) := box17503_8_gram191_run16Rows.map Grid.ofRows
private theorem box17503_8_gram191_run16_eq : (box17503_8_gram191_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041)) = box17503_8_gram191_run16 := by decide +kernel

private def box17503_8_gram191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram191_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296))).map Grid.toRows)
private def box17503_8_gram191_run24 : Option (Grid 11) := box17503_8_gram191_run24Rows.map Grid.ofRows
private theorem box17503_8_gram191_run24_eq : (box17503_8_gram191_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296)) = box17503_8_gram191_run24 := by decide +kernel

private def box17503_8_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram191_run24.bind (run row17503Orientation.signs 5 0x21a77296a285824392a1))).map Grid.toRows)
private def box17503_8_gram191_run32 : Option (Grid 11) := box17503_8_gram191_run32Rows.map Grid.ofRows
private theorem box17503_8_gram191_run32_eq : (box17503_8_gram191_run24.bind (run row17503Orientation.signs 5 0x21a77296a285824392a1)) = box17503_8_gram191_run32 := by decide +kernel

private theorem box17503_8_gram191_run : box17503_8_gram189_right.bind (run row17503Orientation.signs 37 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a140a1a3814381a08184318031) = box17503_8_gram191_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a140a1a3814381a08184318031 box17503_8_gram191_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a87183 box17503_8_gram191_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041 box17503_8_gram191_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a285824392a142a1a271a25142a021a0321051987296 box17503_8_gram191_run24_eq (box17503_8_gram191_run32_eq))))

def box17503_8_gram191 : Tree 11 := .close 37 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a0512053a891a851a850a8718387a184a140a1a3814381a08184318031
private theorem box17503_8_gram191_checked : box17503_8_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram189_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram191_run (by decide +kernel)

def box17503_8_gram189 : Tree 11 := .split 2 0xa94191a8 1 8 (161374410411196) box17503_8_gram190 box17503_8_gram191
private theorem box17503_8_gram189_checked : box17503_8_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram187_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram189_run box17503_8_gram189_left_eq box17503_8_gram189_right_eq box17503_8_gram190_checked box17503_8_gram191_checked

def box17503_8_gram187 : Tree 11 := .split 5 0xa341a0414031438184a1 8 10 (-160217974637285) box17503_8_gram188 box17503_8_gram189
private theorem box17503_8_gram187_checked : box17503_8_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram186_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram187_run box17503_8_gram187_left_eq box17503_8_gram187_right_eq box17503_8_gram188_checked box17503_8_gram189_checked

private def box17503_8_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram186_right.bind (run row17503Orientation.signs 8 0xa041403171a474a1438191a451a4748387a184a1))).map Grid.toRows)
private def box17503_8_gram192_run0 : Option (Grid 11) := box17503_8_gram192_run0Rows.map Grid.ofRows
private theorem box17503_8_gram192_run0_eq : (box17503_8_gram186_right.bind (run row17503Orientation.signs 8 0xa041403171a474a1438191a451a4748387a184a1)) = box17503_8_gram192_run0 := by decide +kernel

private def box17503_8_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram192_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_8_gram192_run8 : Option (Grid 11) := box17503_8_gram192_run8Rows.map Grid.ofRows
private theorem box17503_8_gram192_run8_eq : (box17503_8_gram192_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_8_gram192_run8 := by decide +kernel

private theorem box17503_8_gram192_run : box17503_8_gram186_right.bind (run row17503Orientation.signs 10 0xa041403171a474a1438191a451a4748387a184a1) = box17503_8_gram192_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa041403171a474a1438191a451a4748387a184a1 box17503_8_gram192_run0_eq (box17503_8_gram192_run8_eq)

private def box17503_8_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram192_run8 0 0 8 10 (-160217974637285) false).map Grid.toRows)
private def box17503_8_gram192_left : Option (Grid 11) := box17503_8_gram192_leftRows.map Grid.ofRows
private theorem box17503_8_gram192_left_eq : splitChild? row17503Orientation.signs box17503_8_gram192_run8 0 0 8 10 (-160217974637285) false = box17503_8_gram192_left := by decide +kernel

private def box17503_8_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram192_run8 0 0 8 10 (-160217974637285) true).map Grid.toRows)
private def box17503_8_gram192_right : Option (Grid 11) := box17503_8_gram192_rightRows.map Grid.ofRows
private theorem box17503_8_gram192_right_eq : splitChild? row17503Orientation.signs box17503_8_gram192_run8 0 0 8 10 (-160217974637285) true = box17503_8_gram192_right := by decide +kernel

private def box17503_8_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram192_left.bind (run row17503Orientation.signs 8 0xa2858273876286423281a27187214280213032a87296427682a5a38592a172a1a271321064a953a8729697a192a1a94142a021a091a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram193_run0 : Option (Grid 11) := box17503_8_gram193_run0Rows.map Grid.ofRows
private theorem box17503_8_gram193_run0_eq : (box17503_8_gram192_left.bind (run row17503Orientation.signs 8 0xa2858273876286423281a27187214280213032a87296427682a5a38592a172a1a271321064a953a8729697a192a1a94142a021a091a8718387a184a140a1a381a081)) = box17503_8_gram193_run0 := by decide +kernel

private def box17503_8_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram193_run0.bind (run row17503Orientation.signs 8 0xa2858273876286423281a27187214280213032a87296427682a5a38592a172a1a271321064a953a8729697a192a1a94142a0))).map Grid.toRows)
private def box17503_8_gram193_run8 : Option (Grid 11) := box17503_8_gram193_run8Rows.map Grid.ofRows
private theorem box17503_8_gram193_run8_eq : (box17503_8_gram193_run0.bind (run row17503Orientation.signs 8 0xa2858273876286423281a27187214280213032a87296427682a5a38592a172a1a271321064a953a8729697a192a1a94142a0)) = box17503_8_gram193_run8 := by decide +kernel

private def box17503_8_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram193_run8.bind (run row17503Orientation.signs 8 0xa2858273876286423281a27187214280213032a87296427682a5a38592a172a1a271))).map Grid.toRows)
private def box17503_8_gram193_run16 : Option (Grid 11) := box17503_8_gram193_run16Rows.map Grid.ofRows
private theorem box17503_8_gram193_run16_eq : (box17503_8_gram193_run8.bind (run row17503Orientation.signs 8 0xa2858273876286423281a27187214280213032a87296427682a5a38592a172a1a271)) = box17503_8_gram193_run16 := by decide +kernel

private def box17503_8_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram193_run16.bind (run row17503Orientation.signs 8 0xa2858273876286423281a271872142802130))).map Grid.toRows)
private def box17503_8_gram193_run24 : Option (Grid 11) := box17503_8_gram193_run24Rows.map Grid.ofRows
private theorem box17503_8_gram193_run24_eq : (box17503_8_gram193_run16.bind (run row17503Orientation.signs 8 0xa2858273876286423281a271872142802130)) = box17503_8_gram193_run24 := by decide +kernel

private def box17503_8_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram193_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_8_gram193_run32 : Option (Grid 11) := box17503_8_gram193_run32Rows.map Grid.ofRows
private theorem box17503_8_gram193_run32_eq : (box17503_8_gram193_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_8_gram193_run32 := by decide +kernel

private theorem box17503_8_gram193_run : box17503_8_gram192_left.bind (run row17503Orientation.signs 33 0xa2858273876286423281a27187214280213032a87296427682a5a38592a172a1a271321064a953a8729697a192a1a94142a021a091a8718387a184a140a1a381a081) = box17503_8_gram193_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa2858273876286423281a27187214280213032a87296427682a5a38592a172a1a271321064a953a8729697a192a1a94142a021a091a8718387a184a140a1a381a081 box17503_8_gram193_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa2858273876286423281a27187214280213032a87296427682a5a38592a172a1a271321064a953a8729697a192a1a94142a0 box17503_8_gram193_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa2858273876286423281a27187214280213032a87296427682a5a38592a172a1a271 box17503_8_gram193_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa2858273876286423281a271872142802130 box17503_8_gram193_run24_eq (box17503_8_gram193_run32_eq))))

def box17503_8_gram193 : Tree 11 := .close 33 0xa2858273876286423281a27187214280213032a87296427682a5a38592a172a1a271321064a953a8729697a192a1a94142a021a091a8718387a184a140a1a381a081
private theorem box17503_8_gram193_checked : box17503_8_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram192_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram193_run (by decide +kernel)

private def box17503_8_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram192_right.bind (run row17503Orientation.signs 8 0x53a8a385a28554a1a94153a891a851a882a5a381))).map Grid.toRows)
private def box17503_8_gram194_run0 : Option (Grid 11) := box17503_8_gram194_run0Rows.map Grid.ofRows
private theorem box17503_8_gram194_run0_eq : (box17503_8_gram192_right.bind (run row17503Orientation.signs 8 0x53a8a385a28554a1a94153a891a851a882a5a381)) = box17503_8_gram194_run0 := by decide +kernel

private def box17503_8_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram194_run0.bind (run row17503Orientation.signs 2 0x53a8a385))).map Grid.toRows)
private def box17503_8_gram194_run8 : Option (Grid 11) := box17503_8_gram194_run8Rows.map Grid.ofRows
private theorem box17503_8_gram194_run8_eq : (box17503_8_gram194_run0.bind (run row17503Orientation.signs 2 0x53a8a385)) = box17503_8_gram194_run8 := by decide +kernel

private theorem box17503_8_gram194_run : box17503_8_gram192_right.bind (run row17503Orientation.signs 10 0x53a8a385a28554a1a94153a891a851a882a5a381) = box17503_8_gram194_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a8a385a28554a1a94153a891a851a882a5a381 box17503_8_gram194_run0_eq (box17503_8_gram194_run8_eq)

private def box17503_8_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram194_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram194_left : Option (Grid 11) := box17503_8_gram194_leftRows.map Grid.ofRows
private theorem box17503_8_gram194_left_eq : splitChild? row17503Orientation.signs box17503_8_gram194_run8 0 0 1 8 (161374410411196) false = box17503_8_gram194_left := by decide +kernel

private def box17503_8_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram194_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram194_right : Option (Grid 11) := box17503_8_gram194_rightRows.map Grid.ofRows
private theorem box17503_8_gram194_right_eq : splitChild? row17503Orientation.signs box17503_8_gram194_run8 0 0 1 8 (161374410411196) true = box17503_8_gram194_right := by decide +kernel

private def box17503_8_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram194_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183954387a184a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram195_run0 : Option (Grid 11) := box17503_8_gram195_run0Rows.map Grid.ofRows
private theorem box17503_8_gram195_run0_eq : (box17503_8_gram194_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183954387a184a140a1a38193814381a0818031)) = box17503_8_gram195_run0 := by decide +kernel

private def box17503_8_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram195_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a8519871839543))).map Grid.toRows)
private def box17503_8_gram195_run8 : Option (Grid 11) := box17503_8_gram195_run8Rows.map Grid.ofRows
private theorem box17503_8_gram195_run8_eq : (box17503_8_gram195_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a8519871839543)) = box17503_8_gram195_run8 := by decide +kernel

private def box17503_8_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram195_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381))).map Grid.toRows)
private def box17503_8_gram195_run16 : Option (Grid 11) := box17503_8_gram195_run16Rows.map Grid.ofRows
private theorem box17503_8_gram195_run16_eq : (box17503_8_gram195_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381)) = box17503_8_gram195_run16 := by decide +kernel

private def box17503_8_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram195_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a0))).map Grid.toRows)
private def box17503_8_gram195_run24 : Option (Grid 11) := box17503_8_gram195_run24Rows.map Grid.ofRows
private theorem box17503_8_gram195_run24_eq : (box17503_8_gram195_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a0)) = box17503_8_gram195_run24 := by decide +kernel

private def box17503_8_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram195_run24.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296))).map Grid.toRows)
private def box17503_8_gram195_run32 : Option (Grid 11) := box17503_8_gram195_run32Rows.map Grid.ofRows
private theorem box17503_8_gram195_run32_eq : (box17503_8_gram195_run24.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296)) = box17503_8_gram195_run32 := by decide +kernel

private def box17503_8_gram195_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram195_run32.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a1))).map Grid.toRows)
private def box17503_8_gram195_run40 : Option (Grid 11) := box17503_8_gram195_run40Rows.map Grid.ofRows
private theorem box17503_8_gram195_run40_eq : (box17503_8_gram195_run32.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a1)) = box17503_8_gram195_run40 := by decide +kernel

private def box17503_8_gram195_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram195_run40.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1))).map Grid.toRows)
private def box17503_8_gram195_run48 : Option (Grid 11) := box17503_8_gram195_run48Rows.map Grid.ofRows
private theorem box17503_8_gram195_run48_eq : (box17503_8_gram195_run40.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1)) = box17503_8_gram195_run48 := by decide +kernel

private def box17503_8_gram195_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram195_run48.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a05198))).map Grid.toRows)
private def box17503_8_gram195_run56 : Option (Grid 11) := box17503_8_gram195_run56Rows.map Grid.ofRows
private theorem box17503_8_gram195_run56_eq : (box17503_8_gram195_run48.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2858243a271725142a021a05198)) = box17503_8_gram195_run56 := by decide +kernel

private def box17503_8_gram195_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram195_run56.bind (run row17503Orientation.signs 4 0x312021a932a89276))).map Grid.toRows)
private def box17503_8_gram195_run64 : Option (Grid 11) := box17503_8_gram195_run64Rows.map Grid.ofRows
private theorem box17503_8_gram195_run64_eq : (box17503_8_gram195_run56.bind (run row17503Orientation.signs 4 0x312021a932a89276)) = box17503_8_gram195_run64 := by decide +kernel

private theorem box17503_8_gram195_run : box17503_8_gram194_left.bind (run row17503Orientation.signs 68 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183954387a184a140a1a38193814381a0818031) = box17503_8_gram195_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183954387a184a140a1a38193814381a0818031 box17503_8_gram195_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a8519871839543 box17503_8_gram195_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381 box17503_8_gram195_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a0 box17503_8_gram195_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296 box17503_8_gram195_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a1 box17503_8_gram195_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1 box17503_8_gram195_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a932a8927682a5a2858243a271725142a021a05198 box17503_8_gram195_run56_eq (box17503_8_gram195_run64_eq))))))))

def box17503_8_gram195 : Tree 11 := .close 68 0x312021a932a8927682a5a2858243a271725142a021a0519872964276a2859543824375a154a192a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a851987183954387a184a140a1a38193814381a0818031
private theorem box17503_8_gram195_checked : box17503_8_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram194_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram195_run (by decide +kernel)

private def box17503_8_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram194_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a14381a941a041403121a091a851a8718387a184a140a193814381a08184318031))).map Grid.toRows)
private def box17503_8_gram196_run0 : Option (Grid 11) := box17503_8_gram196_run0Rows.map Grid.ofRows
private theorem box17503_8_gram196_run0_eq : (box17503_8_gram194_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a14381a941a041403121a091a851a8718387a184a140a193814381a08184318031)) = box17503_8_gram196_run0 := by decide +kernel

private def box17503_8_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram196_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a14381a941a041403121a091a851a87183))).map Grid.toRows)
private def box17503_8_gram196_run8 : Option (Grid 11) := box17503_8_gram196_run8Rows.map Grid.ofRows
private theorem box17503_8_gram196_run8_eq : (box17503_8_gram196_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a14381a941a041403121a091a851a87183)) = box17503_8_gram196_run8 := by decide +kernel

private def box17503_8_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram196_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a1))).map Grid.toRows)
private def box17503_8_gram196_run16 : Option (Grid 11) := box17503_8_gram196_run16Rows.map Grid.ofRows
private theorem box17503_8_gram196_run16_eq : (box17503_8_gram196_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a1)) = box17503_8_gram196_run16 := by decide +kernel

private def box17503_8_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram196_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a0))).map Grid.toRows)
private def box17503_8_gram196_run24 : Option (Grid 11) := box17503_8_gram196_run24Rows.map Grid.ofRows
private theorem box17503_8_gram196_run24_eq : (box17503_8_gram196_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a0)) = box17503_8_gram196_run24 := by decide +kernel

private def box17503_8_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram196_run24.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_8_gram196_run32 : Option (Grid 11) := box17503_8_gram196_run32Rows.map Grid.ofRows
private theorem box17503_8_gram196_run32_eq : (box17503_8_gram196_run24.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_8_gram196_run32 := by decide +kernel

private theorem box17503_8_gram196_run : box17503_8_gram194_right.bind (run row17503Orientation.signs 33 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a14381a941a041403121a091a851a8718387a184a140a193814381a08184318031) = box17503_8_gram196_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a14381a941a041403121a091a851a8718387a184a140a193814381a08184318031 box17503_8_gram196_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a14381a941a041403121a091a851a87183 box17503_8_gram196_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a1 box17503_8_gram196_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a285824392a142a1a271a25142a0 box17503_8_gram196_run24_eq (box17503_8_gram196_run32_eq))))

def box17503_8_gram196 : Tree 11 := .close 33 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a14381a941a041403121a091a851a8718387a184a140a193814381a08184318031
private theorem box17503_8_gram196_checked : box17503_8_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram194_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram196_run (by decide +kernel)

def box17503_8_gram194 : Tree 11 := .split 10 0x53a8a385a28554a1a94153a891a851a882a5a381 1 8 (161374410411196) box17503_8_gram195 box17503_8_gram196
private theorem box17503_8_gram194_checked : box17503_8_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram192_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram194_run box17503_8_gram194_left_eq box17503_8_gram194_right_eq box17503_8_gram195_checked box17503_8_gram196_checked

def box17503_8_gram192 : Tree 11 := .split 10 0xa041403171a474a1438191a451a4748387a184a1 8 10 (-160217974637285) box17503_8_gram193 box17503_8_gram194
private theorem box17503_8_gram192_checked : box17503_8_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram186_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram192_run box17503_8_gram192_left_eq box17503_8_gram192_right_eq box17503_8_gram193_checked box17503_8_gram194_checked

def box17503_8_gram186 : Tree 11 := .split 2 0x43818031 1 10 (84480884863232) box17503_8_gram187 box17503_8_gram192
private theorem box17503_8_gram186_checked : box17503_8_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram185_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram186_run box17503_8_gram186_left_eq box17503_8_gram186_right_eq box17503_8_gram187_checked box17503_8_gram192_checked

private def box17503_8_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram185_right.bind (run row17503Orientation.signs 8 0xa0414031438191a8748387a184a14381a08184318031))).map Grid.toRows)
private def box17503_8_gram197_run0 : Option (Grid 11) := box17503_8_gram197_run0Rows.map Grid.ofRows
private theorem box17503_8_gram197_run0_eq : (box17503_8_gram185_right.bind (run row17503Orientation.signs 8 0xa0414031438191a8748387a184a14381a08184318031)) = box17503_8_gram197_run0 := by decide +kernel

private def box17503_8_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram197_run0.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_8_gram197_run8 : Option (Grid 11) := box17503_8_gram197_run8Rows.map Grid.ofRows
private theorem box17503_8_gram197_run8_eq : (box17503_8_gram197_run0.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_8_gram197_run8 := by decide +kernel

private theorem box17503_8_gram197_run : box17503_8_gram185_right.bind (run row17503Orientation.signs 11 0xa0414031438191a8748387a184a14381a08184318031) = box17503_8_gram197_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa0414031438191a8748387a184a14381a08184318031 box17503_8_gram197_run0_eq (box17503_8_gram197_run8_eq)

private def box17503_8_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram197_run8 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram197_left : Option (Grid 11) := box17503_8_gram197_leftRows.map Grid.ofRows
private theorem box17503_8_gram197_left_eq : splitChild? row17503Orientation.signs box17503_8_gram197_run8 0 0 1 10 (84480884863232) false = box17503_8_gram197_left := by decide +kernel

private def box17503_8_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram197_run8 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram197_right : Option (Grid 11) := box17503_8_gram197_rightRows.map Grid.ofRows
private theorem box17503_8_gram197_right_eq : splitChild? row17503Orientation.signs box17503_8_gram197_run8 0 0 1 10 (84480884863232) true = box17503_8_gram197_right := by decide +kernel

private def box17503_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram197_left.bind (run row17503Orientation.signs 8 0x824082304230321032a8427682a5a28572a1a271823142a021a0a310321064a9729697a174a192a1a941a04121a0a210))).map Grid.toRows)
private def box17503_8_gram198_run0 : Option (Grid 11) := box17503_8_gram198_run0Rows.map Grid.ofRows
private theorem box17503_8_gram198_run0_eq : (box17503_8_gram197_left.bind (run row17503Orientation.signs 8 0x824082304230321032a8427682a5a28572a1a271823142a021a0a310321064a9729697a174a192a1a941a04121a0a210)) = box17503_8_gram198_run0 := by decide +kernel

private def box17503_8_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram198_run0.bind (run row17503Orientation.signs 8 0x824082304230321032a8427682a5a28572a1a271823142a021a0a310321064a9))).map Grid.toRows)
private def box17503_8_gram198_run8 : Option (Grid 11) := box17503_8_gram198_run8Rows.map Grid.ofRows
private theorem box17503_8_gram198_run8_eq : (box17503_8_gram198_run0.bind (run row17503Orientation.signs 8 0x824082304230321032a8427682a5a28572a1a271823142a021a0a310321064a9)) = box17503_8_gram198_run8 := by decide +kernel

private def box17503_8_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram198_run8.bind (run row17503Orientation.signs 8 0x824082304230321032a8427682a5a285))).map Grid.toRows)
private def box17503_8_gram198_run16 : Option (Grid 11) := box17503_8_gram198_run16Rows.map Grid.ofRows
private theorem box17503_8_gram198_run16_eq : (box17503_8_gram198_run8.bind (run row17503Orientation.signs 8 0x824082304230321032a8427682a5a285)) = box17503_8_gram198_run16 := by decide +kernel

private theorem box17503_8_gram198_run : box17503_8_gram197_left.bind (run row17503Orientation.signs 24 0x824082304230321032a8427682a5a28572a1a271823142a021a0a310321064a9729697a174a192a1a941a04121a0a210) = box17503_8_gram198_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x824082304230321032a8427682a5a28572a1a271823142a021a0a310321064a9729697a174a192a1a941a04121a0a210 box17503_8_gram198_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x824082304230321032a8427682a5a28572a1a271823142a021a0a310321064a9 box17503_8_gram198_run8_eq (box17503_8_gram198_run16_eq))

def box17503_8_gram198 : Tree 11 := .close 24 0x824082304230321032a8427682a5a28572a1a271823142a021a0a310321064a9729697a174a192a1a941a04121a0a210
private theorem box17503_8_gram198_checked : box17503_8_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram197_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram198_run (by decide +kernel)

private def box17503_8_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram197_right.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a285a384824397a192a142a1a94142a021a0a3104310a2104210321091a484a140a1a08121a0))).map Grid.toRows)
private def box17503_8_gram199_run0 : Option (Grid 11) := box17503_8_gram199_run0Rows.map Grid.ofRows
private theorem box17503_8_gram199_run0_eq : (box17503_8_gram197_right.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a285a384824397a192a142a1a94142a021a0a3104310a2104210321091a484a140a1a08121a0)) = box17503_8_gram199_run0 := by decide +kernel

private def box17503_8_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram199_run0.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a285a384824397a192a142a1a94142a021a0a3104310))).map Grid.toRows)
private def box17503_8_gram199_run8 : Option (Grid 11) := box17503_8_gram199_run8Rows.map Grid.ofRows
private theorem box17503_8_gram199_run8_eq : (box17503_8_gram199_run0.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a285a384824397a192a142a1a94142a021a0a3104310)) = box17503_8_gram199_run8 := by decide +kernel

private def box17503_8_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram199_run8.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a285a3848243))).map Grid.toRows)
private def box17503_8_gram199_run16 : Option (Grid 11) := box17503_8_gram199_run16Rows.map Grid.ofRows
private theorem box17503_8_gram199_run16_eq : (box17503_8_gram199_run8.bind (run row17503Orientation.signs 8 0x321032a821a7729682a5a285a3848243)) = box17503_8_gram199_run16 := by decide +kernel

private theorem box17503_8_gram199_run : box17503_8_gram197_right.bind (run row17503Orientation.signs 24 0x321032a821a7729682a5a285a384824397a192a142a1a94142a021a0a3104310a2104210321091a484a140a1a08121a0) = box17503_8_gram199_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a821a7729682a5a285a384824397a192a142a1a94142a021a0a3104310a2104210321091a484a140a1a08121a0 box17503_8_gram199_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a821a7729682a5a285a384824397a192a142a1a94142a021a0a3104310 box17503_8_gram199_run8_eq (box17503_8_gram199_run16_eq))

def box17503_8_gram199 : Tree 11 := .close 24 0x321032a821a7729682a5a285a384824397a192a142a1a94142a021a0a3104310a2104210321091a484a140a1a08121a0
private theorem box17503_8_gram199_checked : box17503_8_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram197_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram199_run (by decide +kernel)

def box17503_8_gram197 : Tree 11 := .split 11 0xa0414031438191a8748387a184a14381a08184318031 1 10 (84480884863232) box17503_8_gram198 box17503_8_gram199
private theorem box17503_8_gram197_checked : box17503_8_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram185_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram197_run box17503_8_gram197_left_eq box17503_8_gram197_right_eq box17503_8_gram198_checked box17503_8_gram199_checked

def box17503_8_gram185 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram186 box17503_8_gram197
private theorem box17503_8_gram185_checked : box17503_8_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram181_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram185_run box17503_8_gram185_left_eq box17503_8_gram185_right_eq box17503_8_gram186_checked box17503_8_gram197_checked

def box17503_8_gram181 : Tree 11 := .split 1 0x84a1 8 10 (-172840822932960) box17503_8_gram182 box17503_8_gram185
private theorem box17503_8_gram181_checked : box17503_8_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram153_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram181_run box17503_8_gram181_left_eq box17503_8_gram181_right_eq box17503_8_gram182_checked box17503_8_gram185_checked

def box17503_8_gram153 : Tree 11 := .split 1 0x8431 1 10 (71858036567557) box17503_8_gram154 box17503_8_gram181
theorem box17503_8_gram153_checked : box17503_8_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram105_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram153_run box17503_8_gram153_left_eq box17503_8_gram153_right_eq box17503_8_gram154_checked box17503_8_gram181_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

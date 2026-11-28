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
private def box30328_7_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram233_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_7_gram234_run0 : Option (Grid 12) := box30328_7_gram234_run0Rows.map Grid.ofRows
private theorem box30328_7_gram234_run0_eq : (box30328_7_gram233_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_7_gram234_run0 := by decide +kernel

private theorem box30328_7_gram234_run : box30328_7_gram233_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_7_gram234_run0 :=
  box30328_7_gram234_run0_eq

private def box30328_7_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram234_run0 0 0 0 5 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram234_left : Option (Grid 12) := box30328_7_gram234_leftRows.map Grid.ofRows
private theorem box30328_7_gram234_left_eq : splitChild? row30328Orientation.signs box30328_7_gram234_run0 0 0 0 5 (134803401766387) false = box30328_7_gram234_left := by decide +kernel

private def box30328_7_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram234_run0 0 0 0 5 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram234_right : Option (Grid 12) := box30328_7_gram234_rightRows.map Grid.ofRows
private theorem box30328_7_gram234_right_eq : splitChild? row30328Orientation.signs box30328_7_gram234_run0 0 0 0 5 (134803401766387) true = box30328_7_gram234_right := by decide +kernel

private def box30328_7_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram234_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_7_gram235_run0 : Option (Grid 12) := box30328_7_gram235_run0Rows.map Grid.ofRows
private theorem box30328_7_gram235_run0_eq : (box30328_7_gram234_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_7_gram235_run0 := by decide +kernel

private theorem box30328_7_gram235_run : box30328_7_gram234_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_7_gram235_run0 :=
  box30328_7_gram235_run0_eq

private def box30328_7_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram235_run0 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram235_left : Option (Grid 12) := box30328_7_gram235_leftRows.map Grid.ofRows
private theorem box30328_7_gram235_left_eq : splitChild? row30328Orientation.signs box30328_7_gram235_run0 0 0 0 7 (134803401766387) false = box30328_7_gram235_left := by decide +kernel

private def box30328_7_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram235_run0 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram235_right : Option (Grid 12) := box30328_7_gram235_rightRows.map Grid.ofRows
private theorem box30328_7_gram235_right_eq : splitChild? row30328Orientation.signs box30328_7_gram235_run0 0 0 0 7 (134803401766387) true = box30328_7_gram235_right := by decide +kernel

private def box30328_7_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram235_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_7_gram236_run0 : Option (Grid 12) := box30328_7_gram236_run0Rows.map Grid.ofRows
private theorem box30328_7_gram236_run0_eq : (box30328_7_gram235_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_7_gram236_run0 := by decide +kernel

private theorem box30328_7_gram236_run : box30328_7_gram235_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_7_gram236_run0 :=
  box30328_7_gram236_run0_eq

private def box30328_7_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram236_run0 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram236_left : Option (Grid 12) := box30328_7_gram236_leftRows.map Grid.ofRows
private theorem box30328_7_gram236_left_eq : splitChild? row30328Orientation.signs box30328_7_gram236_run0 0 0 5 7 (-182710436419843) false = box30328_7_gram236_left := by decide +kernel

private def box30328_7_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram236_run0 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram236_right : Option (Grid 12) := box30328_7_gram236_rightRows.map Grid.ofRows
private theorem box30328_7_gram236_right_eq : splitChild? row30328Orientation.signs box30328_7_gram236_run0 0 0 5 7 (-182710436419843) true = box30328_7_gram236_right := by decide +kernel

private def box30328_7_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram236_left.bind (run row30328Orientation.signs 32 0x762060737063605263b88653657265b063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b210b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250))).map Grid.toRows)
private def box30328_7_gram237_run0 : Option (Grid 12) := box30328_7_gram237_run0Rows.map Grid.ofRows
private theorem box30328_7_gram237_run0_eq : (box30328_7_gram236_left.bind (run row30328Orientation.signs 32 0x762060737063605263b88653657265b063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b210b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250)) = box30328_7_gram237_run0 := by decide +kernel

private def box30328_7_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram237_run0.bind (run row30328Orientation.signs 9 0x762060737063605263b88653657265b063b8))).map Grid.toRows)
private def box30328_7_gram237_run32 : Option (Grid 12) := box30328_7_gram237_run32Rows.map Grid.ofRows
private theorem box30328_7_gram237_run32_eq : (box30328_7_gram237_run0.bind (run row30328Orientation.signs 9 0x762060737063605263b88653657265b063b8)) = box30328_7_gram237_run32 := by decide +kernel

private theorem box30328_7_gram237_run : box30328_7_gram236_left.bind (run row30328Orientation.signs 41 0x762060737063605263b88653657265b063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b210b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250) = box30328_7_gram237_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x762060737063605263b88653657265b063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b210b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250 box30328_7_gram237_run0_eq (box30328_7_gram237_run32_eq)

def box30328_7_gram237 : Tree 12 := .close 41 0x762060737063605263b88653657265b063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b210b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250
private theorem box30328_7_gram237_checked : box30328_7_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram236_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram237_run (by decide +kernel)

private def box30328_7_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram236_right.bind (run row30328Orientation.signs 15 0xb073b3a0b073b3a0a0b571a5b073b3a2a372b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram238_run0 : Option (Grid 12) := box30328_7_gram238_run0Rows.map Grid.ofRows
private theorem box30328_7_gram238_run0_eq : (box30328_7_gram236_right.bind (run row30328Orientation.signs 15 0xb073b3a0b073b3a0a0b571a5b073b3a2a372b052327072b5a1b5b2a5ba75)) = box30328_7_gram238_run0 := by decide +kernel

private theorem box30328_7_gram238_run : box30328_7_gram236_right.bind (run row30328Orientation.signs 15 0xb073b3a0b073b3a0a0b571a5b073b3a2a372b052327072b5a1b5b2a5ba75) = box30328_7_gram238_run0 :=
  box30328_7_gram238_run0_eq

private def box30328_7_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram238_run0 0 0 0 5 (123059697599744) false).map Grid.toRows)
private def box30328_7_gram238_left : Option (Grid 12) := box30328_7_gram238_leftRows.map Grid.ofRows
private theorem box30328_7_gram238_left_eq : splitChild? row30328Orientation.signs box30328_7_gram238_run0 0 0 0 5 (123059697599744) false = box30328_7_gram238_left := by decide +kernel

private def box30328_7_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram238_run0 0 0 0 5 (123059697599744) true).map Grid.toRows)
private def box30328_7_gram238_right : Option (Grid 12) := box30328_7_gram238_rightRows.map Grid.ofRows
private theorem box30328_7_gram238_right_eq : splitChild? row30328Orientation.signs box30328_7_gram238_run0 0 0 0 5 (123059697599744) true = box30328_7_gram238_right := by decide +kernel

private def box30328_7_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram238_left.bind (run row30328Orientation.signs 32 0x20b5b26565838653637265b08650b2505320321063b853b772b5b073805365b2b2503150b310531053b731b771a5b073a172b3a0865072b5a0b571a5b0736572a372a1726072b052a051b3a03270b250b21072b5a0b571a5b073a372a172b052b3a072a071203120b210a0b5a372b052a05172502150))).map Grid.toRows)
private def box30328_7_gram239_run0 : Option (Grid 12) := box30328_7_gram239_run0Rows.map Grid.ofRows
private theorem box30328_7_gram239_run0_eq : (box30328_7_gram238_left.bind (run row30328Orientation.signs 32 0x20b5b26565838653637265b08650b2505320321063b853b772b5b073805365b2b2503150b310531053b731b771a5b073a172b3a0865072b5a0b571a5b0736572a372a1726072b052a051b3a03270b250b21072b5a0b571a5b073a372a172b052b3a072a071203120b210a0b5a372b052a05172502150)) = box30328_7_gram239_run0 := by decide +kernel

private def box30328_7_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram239_run0.bind (run row30328Orientation.signs 27 0x20b5b26565838653637265b08650b2505320321063b853b772b5b073805365b2b2503150b310531053b731b771a5b073a172b3a08650))).map Grid.toRows)
private def box30328_7_gram239_run32 : Option (Grid 12) := box30328_7_gram239_run32Rows.map Grid.ofRows
private theorem box30328_7_gram239_run32_eq : (box30328_7_gram239_run0.bind (run row30328Orientation.signs 27 0x20b5b26565838653637265b08650b2505320321063b853b772b5b073805365b2b2503150b310531053b731b771a5b073a172b3a08650)) = box30328_7_gram239_run32 := by decide +kernel

private theorem box30328_7_gram239_run : box30328_7_gram238_left.bind (run row30328Orientation.signs 59 0x20b5b26565838653637265b08650b2505320321063b853b772b5b073805365b2b2503150b310531053b731b771a5b073a172b3a0865072b5a0b571a5b0736572a372a1726072b052a051b3a03270b250b21072b5a0b571a5b073a372a172b052b3a072a071203120b210a0b5a372b052a05172502150) = box30328_7_gram239_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x20b5b26565838653637265b08650b2505320321063b853b772b5b073805365b2b2503150b310531053b731b771a5b073a172b3a0865072b5a0b571a5b0736572a372a1726072b052a051b3a03270b250b21072b5a0b571a5b073a372a172b052b3a072a071203120b210a0b5a372b052a05172502150 box30328_7_gram239_run0_eq (box30328_7_gram239_run32_eq)

def box30328_7_gram239 : Tree 12 := .close 59 0x20b5b26565838653637265b08650b2505320321063b853b772b5b073805365b2b2503150b310531053b731b771a5b073a172b3a0865072b5a0b571a5b0736572a372a1726072b052a051b3a03270b250b21072b5a0b571a5b073a372a172b052b3a072a071203120b210a0b5a372b052a05172502150
private theorem box30328_7_gram239_checked : box30328_7_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram238_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram239_run (by decide +kernel)

private def box30328_7_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram238_right.bind (run row30328Orientation.signs 32 0x80b660b565838673807365a28762603286a063b882b6a853a25382538053a672a37263728650823053103210a8b772b5807387536072b2503150531053b7b0733172b3a072a032a0a0b571a5a372b052a051a1b072a032a0b210a0b5b073b052a051a1b0b3a0b2a03120a0b5b0a56572a372b052a05172502150))).map Grid.toRows)
private def box30328_7_gram240_run0 : Option (Grid 12) := box30328_7_gram240_run0Rows.map Grid.ofRows
private theorem box30328_7_gram240_run0_eq : (box30328_7_gram238_right.bind (run row30328Orientation.signs 32 0x80b660b565838673807365a28762603286a063b882b6a853a25382538053a672a37263728650823053103210a8b772b5807387536072b2503150531053b7b0733172b3a072a032a0a0b571a5a372b052a051a1b072a032a0b210a0b5b073b052a051a1b0b3a0b2a03120a0b5b0a56572a372b052a05172502150)) = box30328_7_gram240_run0 := by decide +kernel

private def box30328_7_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram240_run0.bind (run row30328Orientation.signs 29 0x80b660b565838673807365a28762603286a063b882b6a853a25382538053a672a37263728650823053103210a8b772b5807387536072b2503150))).map Grid.toRows)
private def box30328_7_gram240_run32 : Option (Grid 12) := box30328_7_gram240_run32Rows.map Grid.ofRows
private theorem box30328_7_gram240_run32_eq : (box30328_7_gram240_run0.bind (run row30328Orientation.signs 29 0x80b660b565838673807365a28762603286a063b882b6a853a25382538053a672a37263728650823053103210a8b772b5807387536072b2503150)) = box30328_7_gram240_run32 := by decide +kernel

private theorem box30328_7_gram240_run : box30328_7_gram238_right.bind (run row30328Orientation.signs 61 0x80b660b565838673807365a28762603286a063b882b6a853a25382538053a672a37263728650823053103210a8b772b5807387536072b2503150531053b7b0733172b3a072a032a0a0b571a5a372b052a051a1b072a032a0b210a0b5b073b052a051a1b0b3a0b2a03120a0b5b0a56572a372b052a05172502150) = box30328_7_gram240_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x80b660b565838673807365a28762603286a063b882b6a853a25382538053a672a37263728650823053103210a8b772b5807387536072b2503150531053b7b0733172b3a072a032a0a0b571a5a372b052a051a1b072a032a0b210a0b5b073b052a051a1b0b3a0b2a03120a0b5b0a56572a372b052a05172502150 box30328_7_gram240_run0_eq (box30328_7_gram240_run32_eq)

def box30328_7_gram240 : Tree 12 := .close 61 0x80b660b565838673807365a28762603286a063b882b6a853a25382538053a672a37263728650823053103210a8b772b5807387536072b2503150531053b7b0733172b3a072a032a0a0b571a5a372b052a051a1b072a032a0b210a0b5b073b052a051a1b0b3a0b2a03120a0b5b0a56572a372b052a05172502150
private theorem box30328_7_gram240_checked : box30328_7_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram238_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram240_run (by decide +kernel)

def box30328_7_gram238 : Tree 12 := .split 15 0xb073b3a0b073b3a0a0b571a5b073b3a2a372b052327072b5a1b5b2a5ba75 0 5 (123059697599744) box30328_7_gram239 box30328_7_gram240
private theorem box30328_7_gram238_checked : box30328_7_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram236_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram238_run box30328_7_gram238_left_eq box30328_7_gram238_right_eq box30328_7_gram239_checked box30328_7_gram240_checked

def box30328_7_gram236 : Tree 12 := .split 2 0x63723270 5 7 (-182710436419843) box30328_7_gram237 box30328_7_gram238
private theorem box30328_7_gram236_checked : box30328_7_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram235_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram236_run box30328_7_gram236_left_eq box30328_7_gram236_right_eq box30328_7_gram237_checked box30328_7_gram238_checked

private def box30328_7_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram235_right.bind (run row30328Orientation.signs 21 0x763063b886506520607363b86052b3a08650b073a0738073b3a26572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_7_gram241_run0 : Option (Grid 12) := box30328_7_gram241_run0Rows.map Grid.ofRows
private theorem box30328_7_gram241_run0_eq : (box30328_7_gram235_right.bind (run row30328Orientation.signs 21 0x763063b886506520607363b86052b3a08650b073a0738073b3a26572a3726372a0726072327072507230)) = box30328_7_gram241_run0 := by decide +kernel

private theorem box30328_7_gram241_run : box30328_7_gram235_right.bind (run row30328Orientation.signs 21 0x763063b886506520607363b86052b3a08650b073a0738073b3a26572a3726372a0726072327072507230) = box30328_7_gram241_run0 :=
  box30328_7_gram241_run0_eq

def box30328_7_gram241 : Tree 12 := .close 21 0x763063b886506520607363b86052b3a08650b073a0738073b3a26572a3726372a0726072327072507230
private theorem box30328_7_gram241_checked : box30328_7_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram235_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram241_run (by decide +kernel)

def box30328_7_gram235 : Tree 12 := .split 2 0xb0522150 0 7 (134803401766387) box30328_7_gram236 box30328_7_gram241
private theorem box30328_7_gram235_checked : box30328_7_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram234_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram235_run box30328_7_gram235_left_eq box30328_7_gram235_right_eq box30328_7_gram236_checked box30328_7_gram241_checked

private theorem box30328_7_gram242_run : box30328_7_gram234_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram234_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram234_right

private def box30328_7_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram234_right 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram242_left : Option (Grid 12) := box30328_7_gram242_leftRows.map Grid.ofRows
private theorem box30328_7_gram242_left_eq : splitChild? row30328Orientation.signs box30328_7_gram234_right 0 0 0 7 (134803401766387) false = box30328_7_gram242_left := by decide +kernel

private def box30328_7_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram234_right 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram242_right : Option (Grid 12) := box30328_7_gram242_rightRows.map Grid.ofRows
private theorem box30328_7_gram242_right_eq : splitChild? row30328Orientation.signs box30328_7_gram234_right 0 0 0 7 (134803401766387) true = box30328_7_gram242_right := by decide +kernel

private def box30328_7_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram242_left.bind (run row30328Orientation.signs 2 0xb0523270))).map Grid.toRows)
private def box30328_7_gram243_run0 : Option (Grid 12) := box30328_7_gram243_run0Rows.map Grid.ofRows
private theorem box30328_7_gram243_run0_eq : (box30328_7_gram242_left.bind (run row30328Orientation.signs 2 0xb0523270)) = box30328_7_gram243_run0 := by decide +kernel

private theorem box30328_7_gram243_run : box30328_7_gram242_left.bind (run row30328Orientation.signs 2 0xb0523270) = box30328_7_gram243_run0 :=
  box30328_7_gram243_run0_eq

private def box30328_7_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram243_run0 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram243_left : Option (Grid 12) := box30328_7_gram243_leftRows.map Grid.ofRows
private theorem box30328_7_gram243_left_eq : splitChild? row30328Orientation.signs box30328_7_gram243_run0 0 0 5 7 (-182710436419843) false = box30328_7_gram243_left := by decide +kernel

private def box30328_7_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram243_run0 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram243_right : Option (Grid 12) := box30328_7_gram243_rightRows.map Grid.ofRows
private theorem box30328_7_gram243_right_eq : splitChild? row30328Orientation.signs box30328_7_gram243_run0 0 0 5 7 (-182710436419843) true = box30328_7_gram243_right := by decide +kernel

private def box30328_7_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram243_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram244_run0 : Option (Grid 12) := box30328_7_gram244_run0Rows.map Grid.ofRows
private theorem box30328_7_gram244_run0_eq : (box30328_7_gram243_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram244_run0 := by decide +kernel

private theorem box30328_7_gram244_run : box30328_7_gram243_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram244_run0 :=
  box30328_7_gram244_run0_eq

def box30328_7_gram244 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram244_checked : box30328_7_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram243_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram244_run (by decide +kernel)

private def box30328_7_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram243_right.bind (run row30328Orientation.signs 26 0x60526572a37253b772b5b2a032a071a5b073b3a0a0b5a372b052a051a1b0b2a032a072b5a0b5a372b052b2a072a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_7_gram245_run0 : Option (Grid 12) := box30328_7_gram245_run0Rows.map Grid.ofRows
private theorem box30328_7_gram245_run0_eq : (box30328_7_gram243_right.bind (run row30328Orientation.signs 26 0x60526572a37253b772b5b2a032a071a5b073b3a0a0b5a372b052a051a1b0b2a032a072b5a0b5a372b052b2a072a0a0b5b0a5ba75)) = box30328_7_gram245_run0 := by decide +kernel

private theorem box30328_7_gram245_run : box30328_7_gram243_right.bind (run row30328Orientation.signs 26 0x60526572a37253b772b5b2a032a071a5b073b3a0a0b5a372b052a051a1b0b2a032a072b5a0b5a372b052b2a072a0a0b5b0a5ba75) = box30328_7_gram245_run0 :=
  box30328_7_gram245_run0_eq

private def box30328_7_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram245_run0 0 0 0 5 (146547105933030) false).map Grid.toRows)
private def box30328_7_gram245_left : Option (Grid 12) := box30328_7_gram245_leftRows.map Grid.ofRows
private theorem box30328_7_gram245_left_eq : splitChild? row30328Orientation.signs box30328_7_gram245_run0 0 0 0 5 (146547105933030) false = box30328_7_gram245_left := by decide +kernel

private def box30328_7_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram245_run0 0 0 0 5 (146547105933030) true).map Grid.toRows)
private def box30328_7_gram245_right : Option (Grid 12) := box30328_7_gram245_rightRows.map Grid.ofRows
private theorem box30328_7_gram245_right_eq : splitChild? row30328Orientation.signs box30328_7_gram245_run0 0 0 0 5 (146547105933030) true = box30328_7_gram245_right := by decide +kernel

private def box30328_7_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram245_left.bind (run row30328Orientation.signs 32 0x807686738073876286526052873232a0873063b882b680b672b56583a2538253a3726052b2a032a0865063b86583a25365a032a0865063b880738753a253a3726372605232a08650531080738753a2536572a372605265a032a0317082307130531072b56572a3723172a6b0b2a072a032a03120a0b5b052a0512150))).map Grid.toRows)
private def box30328_7_gram246_run0 : Option (Grid 12) := box30328_7_gram246_run0Rows.map Grid.ofRows
private theorem box30328_7_gram246_run0_eq : (box30328_7_gram245_left.bind (run row30328Orientation.signs 32 0x807686738073876286526052873232a0873063b882b680b672b56583a2538253a3726052b2a032a0865063b86583a25365a032a0865063b880738753a253a3726372605232a08650531080738753a2536572a372605265a032a0317082307130531072b56572a3723172a6b0b2a072a032a03120a0b5b052a0512150)) = box30328_7_gram246_run0 := by decide +kernel

private def box30328_7_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram246_run0.bind (run row30328Orientation.signs 30 0x807686738073876286526052873232a0873063b882b680b672b56583a2538253a3726052b2a032a0865063b86583a25365a032a0865063b880738753))).map Grid.toRows)
private def box30328_7_gram246_run32 : Option (Grid 12) := box30328_7_gram246_run32Rows.map Grid.ofRows
private theorem box30328_7_gram246_run32_eq : (box30328_7_gram246_run0.bind (run row30328Orientation.signs 30 0x807686738073876286526052873232a0873063b882b680b672b56583a2538253a3726052b2a032a0865063b86583a25365a032a0865063b880738753)) = box30328_7_gram246_run32 := by decide +kernel

private theorem box30328_7_gram246_run : box30328_7_gram245_left.bind (run row30328Orientation.signs 62 0x807686738073876286526052873232a0873063b882b680b672b56583a2538253a3726052b2a032a0865063b86583a25365a032a0865063b880738753a253a3726372605232a08650531080738753a2536572a372605265a032a0317082307130531072b56572a3723172a6b0b2a072a032a03120a0b5b052a0512150) = box30328_7_gram246_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x807686738073876286526052873232a0873063b882b680b672b56583a2538253a3726052b2a032a0865063b86583a25365a032a0865063b880738753a253a3726372605232a08650531080738753a2536572a372605265a032a0317082307130531072b56572a3723172a6b0b2a072a032a03120a0b5b052a0512150 box30328_7_gram246_run0_eq (box30328_7_gram246_run32_eq)

def box30328_7_gram246 : Tree 12 := .close 62 0x807686738073876286526052873232a0873063b882b680b672b56583a2538253a3726052b2a032a0865063b86583a25365a032a0865063b880738753a253a3726372605232a08650531080738753a2536572a372605265a032a0317082307130531072b56572a3723172a6b0b2a072a032a03120a0b5b052a0512150
private theorem box30328_7_gram246_checked : box30328_7_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram245_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram246_run (by decide +kernel)

private def box30328_7_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram245_right.bind (run row30328Orientation.signs 32 0x80b6608565838673807363728762b0526532b2a032a0865063b853b782b6a0b58073a2538253a3726372b052a05187b065b0a1b065a0b3a0b2a032a0865053b7a0b5b0a58073a253a372b0526052a05187b0a6b0a1b086a065a0b3a0b2a032a0823053b7a0b5b0a5a372b0526052a051a6b0a1b0b3a0b2a032a06520a8b7a0b5b0a58073a8538753a6726572a3726052a05132a053707250))).map Grid.toRows)
private def box30328_7_gram247_run0 : Option (Grid 12) := box30328_7_gram247_run0Rows.map Grid.ofRows
private theorem box30328_7_gram247_run0_eq : (box30328_7_gram245_right.bind (run row30328Orientation.signs 32 0x80b6608565838673807363728762b0526532b2a032a0865063b853b782b6a0b58073a2538253a3726372b052a05187b065b0a1b065a0b3a0b2a032a0865053b7a0b5b0a58073a253a372b0526052a05187b0a6b0a1b086a065a0b3a0b2a032a0823053b7a0b5b0a5a372b0526052a051a6b0a1b0b3a0b2a032a06520a8b7a0b5b0a58073a8538753a6726572a3726052a05132a053707250)) = box30328_7_gram247_run0 := by decide +kernel

private def box30328_7_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram247_run0.bind (run row30328Orientation.signs 32 0x80b6608565838673807363728762b0526532b2a032a0865063b853b782b6a0b58073a2538253a3726372b052a05187b065b0a1b065a0b3a0b2a032a0865053b7a0b5b0a58073a253a372b0526052a05187b0a6b0a1b086a0))).map Grid.toRows)
private def box30328_7_gram247_run32 : Option (Grid 12) := box30328_7_gram247_run32Rows.map Grid.ofRows
private theorem box30328_7_gram247_run32_eq : (box30328_7_gram247_run0.bind (run row30328Orientation.signs 32 0x80b6608565838673807363728762b0526532b2a032a0865063b853b782b6a0b58073a2538253a3726372b052a05187b065b0a1b065a0b3a0b2a032a0865053b7a0b5b0a58073a253a372b0526052a05187b0a6b0a1b086a0)) = box30328_7_gram247_run32 := by decide +kernel

private def box30328_7_gram247_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram247_run32.bind (run row30328Orientation.signs 12 0x80b6608565838673807363728762b0526532b2a032a08650))).map Grid.toRows)
private def box30328_7_gram247_run64 : Option (Grid 12) := box30328_7_gram247_run64Rows.map Grid.ofRows
private theorem box30328_7_gram247_run64_eq : (box30328_7_gram247_run32.bind (run row30328Orientation.signs 12 0x80b6608565838673807363728762b0526532b2a032a08650)) = box30328_7_gram247_run64 := by decide +kernel

private theorem box30328_7_gram247_run : box30328_7_gram245_right.bind (run row30328Orientation.signs 76 0x80b6608565838673807363728762b0526532b2a032a0865063b853b782b6a0b58073a2538253a3726372b052a05187b065b0a1b065a0b3a0b2a032a0865053b7a0b5b0a58073a253a372b0526052a05187b0a6b0a1b086a065a0b3a0b2a032a0823053b7a0b5b0a5a372b0526052a051a6b0a1b0b3a0b2a032a06520a8b7a0b5b0a58073a8538753a6726572a3726052a05132a053707250) = box30328_7_gram247_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x80b6608565838673807363728762b0526532b2a032a0865063b853b782b6a0b58073a2538253a3726372b052a05187b065b0a1b065a0b3a0b2a032a0865053b7a0b5b0a58073a253a372b0526052a05187b0a6b0a1b086a065a0b3a0b2a032a0823053b7a0b5b0a5a372b0526052a051a6b0a1b0b3a0b2a032a06520a8b7a0b5b0a58073a8538753a6726572a3726052a05132a053707250 box30328_7_gram247_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x80b6608565838673807363728762b0526532b2a032a0865063b853b782b6a0b58073a2538253a3726372b052a05187b065b0a1b065a0b3a0b2a032a0865053b7a0b5b0a58073a253a372b0526052a05187b0a6b0a1b086a0 box30328_7_gram247_run32_eq (box30328_7_gram247_run64_eq))

def box30328_7_gram247 : Tree 12 := .close 76 0x80b6608565838673807363728762b0526532b2a032a0865063b853b782b6a0b58073a2538253a3726372b052a05187b065b0a1b065a0b3a0b2a032a0865053b7a0b5b0a58073a253a372b0526052a05187b0a6b0a1b086a065a0b3a0b2a032a0823053b7a0b5b0a5a372b0526052a051a6b0a1b0b3a0b2a032a06520a8b7a0b5b0a58073a8538753a6726572a3726052a05132a053707250
private theorem box30328_7_gram247_checked : box30328_7_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram245_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram247_run (by decide +kernel)

def box30328_7_gram245 : Tree 12 := .split 26 0x60526572a37253b772b5b2a032a071a5b073b3a0a0b5a372b052a051a1b0b2a032a072b5a0b5a372b052b2a072a0a0b5b0a5ba75 0 5 (146547105933030) box30328_7_gram246 box30328_7_gram247
private theorem box30328_7_gram245_checked : box30328_7_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram243_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram245_run box30328_7_gram245_left_eq box30328_7_gram245_right_eq box30328_7_gram246_checked box30328_7_gram247_checked

def box30328_7_gram243 : Tree 12 := .split 2 0xb0523270 5 7 (-182710436419843) box30328_7_gram244 box30328_7_gram245
private theorem box30328_7_gram243_checked : box30328_7_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram242_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram243_run box30328_7_gram243_left_eq box30328_7_gram243_right_eq box30328_7_gram244_checked box30328_7_gram245_checked

private def box30328_7_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram242_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram248_run0 : Option (Grid 12) := box30328_7_gram248_run0Rows.map Grid.ofRows
private theorem box30328_7_gram248_run0_eq : (box30328_7_gram242_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram248_run0 := by decide +kernel

private theorem box30328_7_gram248_run : box30328_7_gram242_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram248_run0 :=
  box30328_7_gram248_run0_eq

def box30328_7_gram248 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram248_checked : box30328_7_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram242_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram248_run (by decide +kernel)

def box30328_7_gram242 : Tree 12 := .split 0 0x0 0 7 (134803401766387) box30328_7_gram243 box30328_7_gram248
private theorem box30328_7_gram242_checked : box30328_7_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram234_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram242_run box30328_7_gram242_left_eq box30328_7_gram242_right_eq box30328_7_gram243_checked box30328_7_gram248_checked

def box30328_7_gram234 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (134803401766387) box30328_7_gram235 box30328_7_gram242
theorem box30328_7_gram234_checked : box30328_7_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram233_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram234_run box30328_7_gram234_left_eq box30328_7_gram234_right_eq box30328_7_gram235_checked box30328_7_gram242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

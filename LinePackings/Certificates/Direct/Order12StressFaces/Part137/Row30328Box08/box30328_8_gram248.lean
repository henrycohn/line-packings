module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_8_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram247_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_8_gram248_run0 : Option (Grid 12) := box30328_8_gram248_run0Rows.map Grid.ofRows
private theorem box30328_8_gram248_run0_eq : (box30328_8_gram247_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_8_gram248_run0 := by decide +kernel

private theorem box30328_8_gram248_run : box30328_8_gram247_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_8_gram248_run0 :=
  box30328_8_gram248_run0_eq

private def box30328_8_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram248_run0 0 0 0 5 (135120817922785) false).map Grid.toRows)
private def box30328_8_gram248_left : Option (Grid 12) := box30328_8_gram248_leftRows.map Grid.ofRows
private theorem box30328_8_gram248_left_eq : splitChild? row30328Orientation.signs box30328_8_gram248_run0 0 0 0 5 (135120817922785) false = box30328_8_gram248_left := by decide +kernel

private def box30328_8_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram248_run0 0 0 0 5 (135120817922785) true).map Grid.toRows)
private def box30328_8_gram248_right : Option (Grid 12) := box30328_8_gram248_rightRows.map Grid.ofRows
private theorem box30328_8_gram248_right_eq : splitChild? row30328Orientation.signs box30328_8_gram248_run0 0 0 0 5 (135120817922785) true = box30328_8_gram248_right := by decide +kernel

private def box30328_8_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram248_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_8_gram249_run0 : Option (Grid 12) := box30328_8_gram249_run0Rows.map Grid.ofRows
private theorem box30328_8_gram249_run0_eq : (box30328_8_gram248_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_8_gram249_run0 := by decide +kernel

private theorem box30328_8_gram249_run : box30328_8_gram248_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_8_gram249_run0 :=
  box30328_8_gram249_run0_eq

private def box30328_8_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram249_run0 0 0 0 7 (135120817922785) false).map Grid.toRows)
private def box30328_8_gram249_left : Option (Grid 12) := box30328_8_gram249_leftRows.map Grid.ofRows
private theorem box30328_8_gram249_left_eq : splitChild? row30328Orientation.signs box30328_8_gram249_run0 0 0 0 7 (135120817922785) false = box30328_8_gram249_left := by decide +kernel

private def box30328_8_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram249_run0 0 0 0 7 (135120817922785) true).map Grid.toRows)
private def box30328_8_gram249_right : Option (Grid 12) := box30328_8_gram249_rightRows.map Grid.ofRows
private theorem box30328_8_gram249_right_eq : splitChild? row30328Orientation.signs box30328_8_gram249_run0 0 0 0 7 (135120817922785) true = box30328_8_gram249_right := by decide +kernel

private def box30328_8_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram249_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_8_gram250_run0 : Option (Grid 12) := box30328_8_gram250_run0Rows.map Grid.ofRows
private theorem box30328_8_gram250_run0_eq : (box30328_8_gram249_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_8_gram250_run0 := by decide +kernel

private theorem box30328_8_gram250_run : box30328_8_gram249_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_8_gram250_run0 :=
  box30328_8_gram250_run0_eq

private def box30328_8_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram250_run0 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram250_left : Option (Grid 12) := box30328_8_gram250_leftRows.map Grid.ofRows
private theorem box30328_8_gram250_left_eq : splitChild? row30328Orientation.signs box30328_8_gram250_run0 0 0 5 7 (-182993752662158) false = box30328_8_gram250_left := by decide +kernel

private def box30328_8_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram250_run0 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram250_right : Option (Grid 12) := box30328_8_gram250_rightRows.map Grid.ofRows
private theorem box30328_8_gram250_right_eq : splitChild? row30328Orientation.signs box30328_8_gram250_run0 0 0 5 7 (-182993752662158) true = box30328_8_gram250_right := by decide +kernel

private def box30328_8_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram250_left.bind (run row30328Orientation.signs 32 0x762060737063605263b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b2a0b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250))).map Grid.toRows)
private def box30328_8_gram251_run0 : Option (Grid 12) := box30328_8_gram251_run0Rows.map Grid.ofRows
private theorem box30328_8_gram251_run0_eq : (box30328_8_gram250_left.bind (run row30328Orientation.signs 32 0x762060737063605263b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b2a0b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250)) = box30328_8_gram251_run0 := by decide +kernel

private def box30328_8_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram251_run0.bind (run row30328Orientation.signs 10 0x762060737063605263b88653657265b0865063b8))).map Grid.toRows)
private def box30328_8_gram251_run32 : Option (Grid 12) := box30328_8_gram251_run32Rows.map Grid.ofRows
private theorem box30328_8_gram251_run32_eq : (box30328_8_gram251_run0.bind (run row30328Orientation.signs 10 0x762060737063605263b88653657265b0865063b8)) = box30328_8_gram251_run32 := by decide +kernel

private theorem box30328_8_gram251_run : box30328_8_gram250_left.bind (run row30328Orientation.signs 42 0x762060737063605263b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b2a0b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250) = box30328_8_gram251_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x762060737063605263b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b2a0b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250 box30328_8_gram251_run0_eq (box30328_8_gram251_run32_eq)

def box30328_8_gram251 : Tree 12 := .close 42 0x762060737063605263b88653657265b0865063b853b772b565a2a6b0b37063708650b250b07365a2b0526052a6b0b3a0b2a0b073b3a26572a372b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250
private theorem box30328_8_gram251_checked : box30328_8_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram250_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram251_run (by decide +kernel)

private def box30328_8_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram250_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0a0b571a5b073b3a2a372b05272b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram252_run0 : Option (Grid 12) := box30328_8_gram252_run0Rows.map Grid.ofRows
private theorem box30328_8_gram252_run0_eq : (box30328_8_gram250_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0a0b571a5b073b3a2a372b05272b5a1b5b2a5ba75)) = box30328_8_gram252_run0 := by decide +kernel

private theorem box30328_8_gram252_run : box30328_8_gram250_right.bind (run row30328Orientation.signs 14 0xb073b3a0b073b3a0a0b571a5b073b3a2a372b05272b5a1b5b2a5ba75) = box30328_8_gram252_run0 :=
  box30328_8_gram252_run0_eq

private def box30328_8_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram252_run0 0 0 0 5 (123399230123297) false).map Grid.toRows)
private def box30328_8_gram252_left : Option (Grid 12) := box30328_8_gram252_leftRows.map Grid.ofRows
private theorem box30328_8_gram252_left_eq : splitChild? row30328Orientation.signs box30328_8_gram252_run0 0 0 0 5 (123399230123297) false = box30328_8_gram252_left := by decide +kernel

private def box30328_8_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram252_run0 0 0 0 5 (123399230123297) true).map Grid.toRows)
private def box30328_8_gram252_right : Option (Grid 12) := box30328_8_gram252_rightRows.map Grid.ofRows
private theorem box30328_8_gram252_right_eq : splitChild? row30328Orientation.signs box30328_8_gram252_run0 0 0 0 5 (123399230123297) true = box30328_8_gram252_right := by decide +kernel

private def box30328_8_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram252_left.bind (run row30328Orientation.signs 32 0x20b5b2656583637286b0865053203210805365b0b250315053b7b07331726072b370b3105310321031b772b571a5b073a172b3a0b25072b5a0b571a5b073a372b052a051b3a03270b21072b5a0b5b073a372a172b052b3a072a071203120b210a0b5a372b052a051327072502150))).map Grid.toRows)
private def box30328_8_gram253_run0 : Option (Grid 12) := box30328_8_gram253_run0Rows.map Grid.ofRows
private theorem box30328_8_gram253_run0_eq : (box30328_8_gram252_left.bind (run row30328Orientation.signs 32 0x20b5b2656583637286b0865053203210805365b0b250315053b7b07331726072b370b3105310321031b772b571a5b073a172b3a0b25072b5a0b571a5b073a372b052a051b3a03270b21072b5a0b5b073a372a172b052b3a072a071203120b210a0b5a372b052a051327072502150)) = box30328_8_gram253_run0 := by decide +kernel

private def box30328_8_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram253_run0.bind (run row30328Orientation.signs 23 0x20b5b2656583637286b0865053203210805365b0b250315053b7b07331726072b370b3105310321031b772b571a5))).map Grid.toRows)
private def box30328_8_gram253_run32 : Option (Grid 12) := box30328_8_gram253_run32Rows.map Grid.ofRows
private theorem box30328_8_gram253_run32_eq : (box30328_8_gram253_run0.bind (run row30328Orientation.signs 23 0x20b5b2656583637286b0865053203210805365b0b250315053b7b07331726072b370b3105310321031b772b571a5)) = box30328_8_gram253_run32 := by decide +kernel

private theorem box30328_8_gram253_run : box30328_8_gram252_left.bind (run row30328Orientation.signs 55 0x20b5b2656583637286b0865053203210805365b0b250315053b7b07331726072b370b3105310321031b772b571a5b073a172b3a0b25072b5a0b571a5b073a372b052a051b3a03270b21072b5a0b5b073a372a172b052b3a072a071203120b210a0b5a372b052a051327072502150) = box30328_8_gram253_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x20b5b2656583637286b0865053203210805365b0b250315053b7b07331726072b370b3105310321031b772b571a5b073a172b3a0b25072b5a0b571a5b073a372b052a051b3a03270b21072b5a0b5b073a372a172b052b3a072a071203120b210a0b5a372b052a051327072502150 box30328_8_gram253_run0_eq (box30328_8_gram253_run32_eq)

def box30328_8_gram253 : Tree 12 := .close 55 0x20b5b2656583637286b0865053203210805365b0b250315053b7b07331726072b370b3105310321031b772b571a5b073a172b3a0b25072b5a0b571a5b073a372b052a051b3a03270b21072b5a0b5b073a372a172b052b3a072a071203120b210a0b5a372b052a051327072502150
private theorem box30328_8_gram253_checked : box30328_8_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram252_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram253_run (by decide +kernel)

private def box30328_8_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram252_right.bind (run row30328Orientation.signs 32 0x80b660b565838673807365a28762605286a082b665838673a8538753a25382538053a37263725310321063b8a8b78753865031508230531072b58073875331726052b2505310321053b771a5b073a67265723172a1b0b3a072a032a071a5a372b052a051a1b072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052a051327072502150))).map Grid.toRows)
private def box30328_8_gram254_run0 : Option (Grid 12) := box30328_8_gram254_run0Rows.map Grid.ofRows
private theorem box30328_8_gram254_run0_eq : (box30328_8_gram252_right.bind (run row30328Orientation.signs 32 0x80b660b565838673807365a28762605286a082b665838673a8538753a25382538053a37263725310321063b8a8b78753865031508230531072b58073875331726052b2505310321053b771a5b073a67265723172a1b0b3a072a032a071a5a372b052a051a1b072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052a051327072502150)) = box30328_8_gram254_run0 := by decide +kernel

private def box30328_8_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram254_run0.bind (run row30328Orientation.signs 32 0x80b660b565838673807365a28762605286a082b665838673a8538753a25382538053a37263725310321063b8a8b78753865031508230531072b58073875331726052b2505310321053b771a5b073a672))).map Grid.toRows)
private def box30328_8_gram254_run32 : Option (Grid 12) := box30328_8_gram254_run32Rows.map Grid.ofRows
private theorem box30328_8_gram254_run32_eq : (box30328_8_gram254_run0.bind (run row30328Orientation.signs 32 0x80b660b565838673807365a28762605286a082b665838673a8538753a25382538053a37263725310321063b8a8b78753865031508230531072b58073875331726052b2505310321053b771a5b073a672)) = box30328_8_gram254_run32 := by decide +kernel

private def box30328_8_gram254_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram254_run32.bind (run row30328Orientation.signs 8 0x80b660b565838673807365a287626052))).map Grid.toRows)
private def box30328_8_gram254_run64 : Option (Grid 12) := box30328_8_gram254_run64Rows.map Grid.ofRows
private theorem box30328_8_gram254_run64_eq : (box30328_8_gram254_run32.bind (run row30328Orientation.signs 8 0x80b660b565838673807365a287626052)) = box30328_8_gram254_run64 := by decide +kernel

private theorem box30328_8_gram254_run : box30328_8_gram252_right.bind (run row30328Orientation.signs 72 0x80b660b565838673807365a28762605286a082b665838673a8538753a25382538053a37263725310321063b8a8b78753865031508230531072b58073875331726052b2505310321053b771a5b073a67265723172a1b0b3a072a032a071a5a372b052a051a1b072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052a051327072502150) = box30328_8_gram254_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x80b660b565838673807365a28762605286a082b665838673a8538753a25382538053a37263725310321063b8a8b78753865031508230531072b58073875331726052b2505310321053b771a5b073a67265723172a1b0b3a072a032a071a5a372b052a051a1b072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052a051327072502150 box30328_8_gram254_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x80b660b565838673807365a28762605286a082b665838673a8538753a25382538053a37263725310321063b8a8b78753865031508230531072b58073875331726052b2505310321053b771a5b073a672 box30328_8_gram254_run32_eq (box30328_8_gram254_run64_eq))

def box30328_8_gram254 : Tree 12 := .close 72 0x80b660b565838673807365a28762605286a082b665838673a8538753a25382538053a37263725310321063b8a8b78753865031508230531072b58073875331726052b2505310321053b771a5b073a67265723172a1b0b3a072a032a071a5a372b052a051a1b072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a032a03120a0b5b0a5a372b052a051327072502150
private theorem box30328_8_gram254_checked : box30328_8_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram252_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram254_run (by decide +kernel)

def box30328_8_gram252 : Tree 12 := .split 14 0xb073b3a0b073b3a0a0b571a5b073b3a2a372b05272b5a1b5b2a5ba75 0 5 (123399230123297) box30328_8_gram253 box30328_8_gram254
private theorem box30328_8_gram252_checked : box30328_8_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram250_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram252_run box30328_8_gram252_left_eq box30328_8_gram252_right_eq box30328_8_gram253_checked box30328_8_gram254_checked

def box30328_8_gram250 : Tree 12 := .split 2 0x63723270 5 7 (-182993752662158) box30328_8_gram251 box30328_8_gram252
private theorem box30328_8_gram250_checked : box30328_8_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram249_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram250_run box30328_8_gram250_left_eq box30328_8_gram250_right_eq box30328_8_gram251_checked box30328_8_gram252_checked

private def box30328_8_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram249_right.bind (run row30328Orientation.signs 32 0x8520821080b68276b073807360738763706387b0b3a0637087308630763063b882b680b6b0736073b052b3a063708650b21063b8b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_8_gram255_run0 : Option (Grid 12) := box30328_8_gram255_run0Rows.map Grid.ofRows
private theorem box30328_8_gram255_run0_eq : (box30328_8_gram249_right.bind (run row30328Orientation.signs 32 0x8520821080b68276b073807360738763706387b0b3a0637087308630763063b882b680b6b0736073b052b3a063708650b21063b8b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230)) = box30328_8_gram255_run0 := by decide +kernel

private def box30328_8_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram255_run0.bind (run row30328Orientation.signs 14 0x8520821080b68276b073807360738763706387b0b3a0637087308630))).map Grid.toRows)
private def box30328_8_gram255_run32 : Option (Grid 12) := box30328_8_gram255_run32Rows.map Grid.ofRows
private theorem box30328_8_gram255_run32_eq : (box30328_8_gram255_run0.bind (run row30328Orientation.signs 14 0x8520821080b68276b073807360738763706387b0b3a0637087308630)) = box30328_8_gram255_run32 := by decide +kernel

private theorem box30328_8_gram255_run : box30328_8_gram249_right.bind (run row30328Orientation.signs 46 0x8520821080b68276b073807360738763706387b0b3a0637087308630763063b882b680b6b0736073b052b3a063708650b21063b8b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230) = box30328_8_gram255_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x8520821080b68276b073807360738763706387b0b3a0637087308630763063b882b680b6b0736073b052b3a063708650b21063b8b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230 box30328_8_gram255_run0_eq (box30328_8_gram255_run32_eq)

def box30328_8_gram255 : Tree 12 := .close 46 0x8520821080b68276b073807360738763706387b0b3a0637087308630763063b882b680b6b0736073b052b3a063708650b21063b8b073a3726372b0526052b3a0b2a032a08650b2a7b0a5a07380736572a372a0726072327072507230
private theorem box30328_8_gram255_checked : box30328_8_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram249_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram255_run (by decide +kernel)

def box30328_8_gram249 : Tree 12 := .split 2 0xb0522150 0 7 (135120817922785) box30328_8_gram250 box30328_8_gram255
private theorem box30328_8_gram249_checked : box30328_8_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram248_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram249_run box30328_8_gram249_left_eq box30328_8_gram249_right_eq box30328_8_gram250_checked box30328_8_gram255_checked

private def box30328_8_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram248_right.bind (run row30328Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30328_8_gram256_run0 : Option (Grid 12) := box30328_8_gram256_run0Rows.map Grid.ofRows
private theorem box30328_8_gram256_run0_eq : (box30328_8_gram248_right.bind (run row30328Orientation.signs 1 0x3270)) = box30328_8_gram256_run0 := by decide +kernel

private theorem box30328_8_gram256_run : box30328_8_gram248_right.bind (run row30328Orientation.signs 1 0x3270) = box30328_8_gram256_run0 :=
  box30328_8_gram256_run0_eq

private def box30328_8_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram256_run0 0 0 0 7 (135120817922785) false).map Grid.toRows)
private def box30328_8_gram256_left : Option (Grid 12) := box30328_8_gram256_leftRows.map Grid.ofRows
private theorem box30328_8_gram256_left_eq : splitChild? row30328Orientation.signs box30328_8_gram256_run0 0 0 0 7 (135120817922785) false = box30328_8_gram256_left := by decide +kernel

private def box30328_8_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram256_run0 0 0 0 7 (135120817922785) true).map Grid.toRows)
private def box30328_8_gram256_right : Option (Grid 12) := box30328_8_gram256_rightRows.map Grid.ofRows
private theorem box30328_8_gram256_right_eq : splitChild? row30328Orientation.signs box30328_8_gram256_run0 0 0 0 7 (135120817922785) true = box30328_8_gram256_right := by decide +kernel

private def box30328_8_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram256_left.bind (run row30328Orientation.signs 4 0xa0b5a372b0527250))).map Grid.toRows)
private def box30328_8_gram257_run0 : Option (Grid 12) := box30328_8_gram257_run0Rows.map Grid.ofRows
private theorem box30328_8_gram257_run0_eq : (box30328_8_gram256_left.bind (run row30328Orientation.signs 4 0xa0b5a372b0527250)) = box30328_8_gram257_run0 := by decide +kernel

private theorem box30328_8_gram257_run : box30328_8_gram256_left.bind (run row30328Orientation.signs 4 0xa0b5a372b0527250) = box30328_8_gram257_run0 :=
  box30328_8_gram257_run0_eq

private def box30328_8_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram257_run0 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram257_left : Option (Grid 12) := box30328_8_gram257_leftRows.map Grid.ofRows
private theorem box30328_8_gram257_left_eq : splitChild? row30328Orientation.signs box30328_8_gram257_run0 0 0 5 7 (-182993752662158) false = box30328_8_gram257_left := by decide +kernel

private def box30328_8_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram257_run0 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram257_right : Option (Grid 12) := box30328_8_gram257_rightRows.map Grid.ofRows
private theorem box30328_8_gram257_right_eq : splitChild? row30328Orientation.signs box30328_8_gram257_run0 0 0 5 7 (-182993752662158) true = box30328_8_gram257_right := by decide +kernel

private def box30328_8_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram257_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram258_run0 : Option (Grid 12) := box30328_8_gram258_run0Rows.map Grid.ofRows
private theorem box30328_8_gram258_run0_eq : (box30328_8_gram257_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram258_run0 := by decide +kernel

private theorem box30328_8_gram258_run : box30328_8_gram257_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram258_run0 :=
  box30328_8_gram258_run0_eq

def box30328_8_gram258 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram258_checked : box30328_8_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram257_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram258_run (by decide +kernel)

private def box30328_8_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram257_right.bind (run row30328Orientation.signs 28 0x53b760526572a37272b571a5b2a0b073b3a032a0a0b5a372b052a051a1b0b2a032a072b5a0b5a372b052b2a032a0a0b5b0a5ba75a37232a0))).map Grid.toRows)
private def box30328_8_gram259_run0 : Option (Grid 12) := box30328_8_gram259_run0Rows.map Grid.ofRows
private theorem box30328_8_gram259_run0_eq : (box30328_8_gram257_right.bind (run row30328Orientation.signs 28 0x53b760526572a37272b571a5b2a0b073b3a032a0a0b5a372b052a051a1b0b2a032a072b5a0b5a372b052b2a032a0a0b5b0a5ba75a37232a0)) = box30328_8_gram259_run0 := by decide +kernel

private theorem box30328_8_gram259_run : box30328_8_gram257_right.bind (run row30328Orientation.signs 28 0x53b760526572a37272b571a5b2a0b073b3a032a0a0b5a372b052a051a1b0b2a032a072b5a0b5a372b052b2a032a0a0b5b0a5ba75a37232a0) = box30328_8_gram259_run0 :=
  box30328_8_gram259_run0_eq

private def box30328_8_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram259_run0 0 0 0 5 (146842405722272) false).map Grid.toRows)
private def box30328_8_gram259_left : Option (Grid 12) := box30328_8_gram259_leftRows.map Grid.ofRows
private theorem box30328_8_gram259_left_eq : splitChild? row30328Orientation.signs box30328_8_gram259_run0 0 0 0 5 (146842405722272) false = box30328_8_gram259_left := by decide +kernel

private def box30328_8_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram259_run0 0 0 0 5 (146842405722272) true).map Grid.toRows)
private def box30328_8_gram259_right : Option (Grid 12) := box30328_8_gram259_rightRows.map Grid.ofRows
private theorem box30328_8_gram259_right_eq : splitChild? row30328Orientation.signs box30328_8_gram259_run0 0 0 0 5 (146842405722272) true = box30328_8_gram259_right := by decide +kernel

private def box30328_8_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram259_left.bind (run row30328Orientation.signs 32 0x608565838673807387628652605287b065b06370873063b882b680b672b5658382536052b2a032a08650531063b8658380738753a253a37263723172805232a08650531063b882b672b580738753a2538253a372b2a032a0317086507130531080738753a2536572a372317265a032a08230531053b772b5a3723172a6b0b3a0b2a032a03120a0b5b052a0512150))).map Grid.toRows)
private def box30328_8_gram260_run0 : Option (Grid 12) := box30328_8_gram260_run0Rows.map Grid.ofRows
private theorem box30328_8_gram260_run0_eq : (box30328_8_gram259_left.bind (run row30328Orientation.signs 32 0x608565838673807387628652605287b065b06370873063b882b680b672b5658382536052b2a032a08650531063b8658380738753a253a37263723172805232a08650531063b882b672b580738753a2538253a372b2a032a0317086507130531080738753a2536572a372317265a032a08230531053b772b5a3723172a6b0b3a0b2a032a03120a0b5b052a0512150)) = box30328_8_gram260_run0 := by decide +kernel

private def box30328_8_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram260_run0.bind (run row30328Orientation.signs 32 0x608565838673807387628652605287b065b06370873063b882b680b672b5658382536052b2a032a08650531063b8658380738753a253a37263723172805232a08650531063b882b672b580738753))).map Grid.toRows)
private def box30328_8_gram260_run32 : Option (Grid 12) := box30328_8_gram260_run32Rows.map Grid.ofRows
private theorem box30328_8_gram260_run32_eq : (box30328_8_gram260_run0.bind (run row30328Orientation.signs 32 0x608565838673807387628652605287b065b06370873063b882b680b672b5658382536052b2a032a08650531063b8658380738753a253a37263723172805232a08650531063b882b672b580738753)) = box30328_8_gram260_run32 := by decide +kernel

private def box30328_8_gram260_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram260_run32.bind (run row30328Orientation.signs 7 0x6085658386738073876286526052))).map Grid.toRows)
private def box30328_8_gram260_run64 : Option (Grid 12) := box30328_8_gram260_run64Rows.map Grid.ofRows
private theorem box30328_8_gram260_run64_eq : (box30328_8_gram260_run32.bind (run row30328Orientation.signs 7 0x6085658386738073876286526052)) = box30328_8_gram260_run64 := by decide +kernel

private theorem box30328_8_gram260_run : box30328_8_gram259_left.bind (run row30328Orientation.signs 71 0x608565838673807387628652605287b065b06370873063b882b680b672b5658382536052b2a032a08650531063b8658380738753a253a37263723172805232a08650531063b882b672b580738753a2538253a372b2a032a0317086507130531080738753a2536572a372317265a032a08230531053b772b5a3723172a6b0b3a0b2a032a03120a0b5b052a0512150) = box30328_8_gram260_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x608565838673807387628652605287b065b06370873063b882b680b672b5658382536052b2a032a08650531063b8658380738753a253a37263723172805232a08650531063b882b672b580738753a2538253a372b2a032a0317086507130531080738753a2536572a372317265a032a08230531053b772b5a3723172a6b0b3a0b2a032a03120a0b5b052a0512150 box30328_8_gram260_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x608565838673807387628652605287b065b06370873063b882b680b672b5658382536052b2a032a08650531063b8658380738753a253a37263723172805232a08650531063b882b672b580738753 box30328_8_gram260_run32_eq (box30328_8_gram260_run64_eq))

def box30328_8_gram260 : Tree 12 := .close 71 0x608565838673807387628652605287b065b06370873063b882b680b672b5658382536052b2a032a08650531063b8658380738753a253a37263723172805232a08650531063b882b672b580738753a2538253a372b2a032a0317086507130531080738753a2536572a372317265a032a08230531053b772b5a3723172a6b0b3a0b2a032a03120a0b5b052a0512150
private theorem box30328_8_gram260_checked : box30328_8_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram259_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram260_run (by decide +kernel)

private def box30328_8_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram259_right.bind (run row30328Orientation.signs 32 0x80767683708386738073637287628052873232a08650873063b882b680b68073a2538253b05287b0b2a032a0865053b7a253a37265b065a0b3a032a0a0b5b0a58073a372b0526052a05187b0a6b0a1b0b2a032a082306520a0b5b0a5807387536572a372b0526052a05132a0537072506520))).map Grid.toRows)
private def box30328_8_gram261_run0 : Option (Grid 12) := box30328_8_gram261_run0Rows.map Grid.ofRows
private theorem box30328_8_gram261_run0_eq : (box30328_8_gram259_right.bind (run row30328Orientation.signs 32 0x80767683708386738073637287628052873232a08650873063b882b680b68073a2538253b05287b0b2a032a0865053b7a253a37265b065a0b3a032a0a0b5b0a58073a372b0526052a05187b0a6b0a1b0b2a032a082306520a0b5b0a5807387536572a372b0526052a05132a0537072506520)) = box30328_8_gram261_run0 := by decide +kernel

private def box30328_8_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram261_run0.bind (run row30328Orientation.signs 25 0x80767683708386738073637287628052873232a08650873063b882b680b68073a2538253b05287b0b2a032a0865053b7a253))).map Grid.toRows)
private def box30328_8_gram261_run32 : Option (Grid 12) := box30328_8_gram261_run32Rows.map Grid.ofRows
private theorem box30328_8_gram261_run32_eq : (box30328_8_gram261_run0.bind (run row30328Orientation.signs 25 0x80767683708386738073637287628052873232a08650873063b882b680b68073a2538253b05287b0b2a032a0865053b7a253)) = box30328_8_gram261_run32 := by decide +kernel

private theorem box30328_8_gram261_run : box30328_8_gram259_right.bind (run row30328Orientation.signs 57 0x80767683708386738073637287628052873232a08650873063b882b680b68073a2538253b05287b0b2a032a0865053b7a253a37265b065a0b3a032a0a0b5b0a58073a372b0526052a05187b0a6b0a1b0b2a032a082306520a0b5b0a5807387536572a372b0526052a05132a0537072506520) = box30328_8_gram261_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x80767683708386738073637287628052873232a08650873063b882b680b68073a2538253b05287b0b2a032a0865053b7a253a37265b065a0b3a032a0a0b5b0a58073a372b0526052a05187b0a6b0a1b0b2a032a082306520a0b5b0a5807387536572a372b0526052a05132a0537072506520 box30328_8_gram261_run0_eq (box30328_8_gram261_run32_eq)

def box30328_8_gram261 : Tree 12 := .close 57 0x80767683708386738073637287628052873232a08650873063b882b680b68073a2538253b05287b0b2a032a0865053b7a253a37265b065a0b3a032a0a0b5b0a58073a372b0526052a05187b0a6b0a1b0b2a032a082306520a0b5b0a5807387536572a372b0526052a05132a0537072506520
private theorem box30328_8_gram261_checked : box30328_8_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram259_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram261_run (by decide +kernel)

def box30328_8_gram259 : Tree 12 := .split 28 0x53b760526572a37272b571a5b2a0b073b3a032a0a0b5a372b052a051a1b0b2a032a072b5a0b5a372b052b2a032a0a0b5b0a5ba75a37232a0 0 5 (146842405722272) box30328_8_gram260 box30328_8_gram261
private theorem box30328_8_gram259_checked : box30328_8_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram257_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram259_run box30328_8_gram259_left_eq box30328_8_gram259_right_eq box30328_8_gram260_checked box30328_8_gram261_checked

def box30328_8_gram257 : Tree 12 := .split 4 0xa0b5a372b0527250 5 7 (-182993752662158) box30328_8_gram258 box30328_8_gram259
private theorem box30328_8_gram257_checked : box30328_8_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram256_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram257_run box30328_8_gram257_left_eq box30328_8_gram257_right_eq box30328_8_gram258_checked box30328_8_gram259_checked

private def box30328_8_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram256_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_8_gram262_run0 : Option (Grid 12) := box30328_8_gram262_run0Rows.map Grid.ofRows
private theorem box30328_8_gram262_run0_eq : (box30328_8_gram256_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_8_gram262_run0 := by decide +kernel

private theorem box30328_8_gram262_run : box30328_8_gram256_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_8_gram262_run0 :=
  box30328_8_gram262_run0_eq

def box30328_8_gram262 : Tree 12 := .close 1 0x7150
private theorem box30328_8_gram262_checked : box30328_8_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram256_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram262_run (by decide +kernel)

def box30328_8_gram256 : Tree 12 := .split 1 0x3270 0 7 (135120817922785) box30328_8_gram257 box30328_8_gram262
private theorem box30328_8_gram256_checked : box30328_8_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram248_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram256_run box30328_8_gram256_left_eq box30328_8_gram256_right_eq box30328_8_gram257_checked box30328_8_gram262_checked

def box30328_8_gram248 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (135120817922785) box30328_8_gram249 box30328_8_gram256
theorem box30328_8_gram248_checked : box30328_8_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram247_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram248_run box30328_8_gram248_left_eq box30328_8_gram248_right_eq box30328_8_gram249_checked box30328_8_gram256_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram187_run : box17503_7_gram186_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram186_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram186_left

private def box17503_7_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram186_left 0 0 1 10 (70943010843551) false).map Grid.toRows)
private def box17503_7_gram187_left : Option (Grid 11) := box17503_7_gram187_leftRows.map Grid.ofRows
private theorem box17503_7_gram187_left_eq : splitChild? row17503Orientation.signs box17503_7_gram186_left 0 0 1 10 (70943010843551) false = box17503_7_gram187_left := by decide +kernel

private def box17503_7_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram186_left 0 0 1 10 (70943010843551) true).map Grid.toRows)
private def box17503_7_gram187_right : Option (Grid 11) := box17503_7_gram187_rightRows.map Grid.ofRows
private theorem box17503_7_gram187_right_eq : splitChild? row17503Orientation.signs box17503_7_gram186_left 0 0 1 10 (70943010843551) true = box17503_7_gram187_right := by decide +kernel

private def box17503_7_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram187_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_7_gram188_run0 : Option (Grid 11) := box17503_7_gram188_run0Rows.map Grid.ofRows
private theorem box17503_7_gram188_run0_eq : (box17503_7_gram187_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_7_gram188_run0 := by decide +kernel

private theorem box17503_7_gram188_run : box17503_7_gram187_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_7_gram188_run0 :=
  box17503_7_gram188_run0_eq

private def box17503_7_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram188_run0 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram188_left : Option (Grid 11) := box17503_7_gram188_leftRows.map Grid.ofRows
private theorem box17503_7_gram188_left_eq : splitChild? row17503Orientation.signs box17503_7_gram188_run0 0 0 8 10 (-121628468289458) false = box17503_7_gram188_left := by decide +kernel

private def box17503_7_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram188_run0 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram188_right : Option (Grid 11) := box17503_7_gram188_rightRows.map Grid.ofRows
private theorem box17503_7_gram188_right_eq : splitChild? row17503Orientation.signs box17503_7_gram188_run0 0 0 8 10 (-121628468289458) true = box17503_7_gram188_right := by decide +kernel

private def box17503_7_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram188_left.bind (run row17503Orientation.signs 2 0x53a882a5))).map Grid.toRows)
private def box17503_7_gram189_run0 : Option (Grid 11) := box17503_7_gram189_run0Rows.map Grid.ofRows
private theorem box17503_7_gram189_run0_eq : (box17503_7_gram188_left.bind (run row17503Orientation.signs 2 0x53a882a5)) = box17503_7_gram189_run0 := by decide +kernel

private theorem box17503_7_gram189_run : box17503_7_gram188_left.bind (run row17503Orientation.signs 2 0x53a882a5) = box17503_7_gram189_run0 :=
  box17503_7_gram189_run0_eq

private def box17503_7_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram189_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram189_left : Option (Grid 11) := box17503_7_gram189_leftRows.map Grid.ofRows
private theorem box17503_7_gram189_left_eq : splitChild? row17503Orientation.signs box17503_7_gram189_run0 0 0 1 8 (123978338667382) false = box17503_7_gram189_left := by decide +kernel

private def box17503_7_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram189_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram189_right : Option (Grid 11) := box17503_7_gram189_rightRows.map Grid.ofRows
private theorem box17503_7_gram189_right_eq : splitChild? row17503Orientation.signs box17503_7_gram189_run0 0 0 1 8 (123978338667382) true = box17503_7_gram189_right := by decide +kernel

private def box17503_7_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram189_left.bind (run row17503Orientation.signs 8 0x1083805282a1a28182a021808270a2502150723050a85187a08775835183708350a287a1a08187318031))).map Grid.toRows)
private def box17503_7_gram190_run0 : Option (Grid 11) := box17503_7_gram190_run0Rows.map Grid.ofRows
private theorem box17503_7_gram190_run0_eq : (box17503_7_gram189_left.bind (run row17503Orientation.signs 8 0x1083805282a1a28182a021808270a2502150723050a85187a08775835183708350a287a1a08187318031)) = box17503_7_gram190_run0 := by decide +kernel

private def box17503_7_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram190_run0.bind (run row17503Orientation.signs 8 0x1083805282a1a28182a021808270a2502150723050a85187a087))).map Grid.toRows)
private def box17503_7_gram190_run8 : Option (Grid 11) := box17503_7_gram190_run8Rows.map Grid.ofRows
private theorem box17503_7_gram190_run8_eq : (box17503_7_gram190_run0.bind (run row17503Orientation.signs 8 0x1083805282a1a28182a021808270a2502150723050a85187a087)) = box17503_7_gram190_run8 := by decide +kernel

private def box17503_7_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram190_run8.bind (run row17503Orientation.signs 5 0x1083805282a1a28182a0))).map Grid.toRows)
private def box17503_7_gram190_run16 : Option (Grid 11) := box17503_7_gram190_run16Rows.map Grid.ofRows
private theorem box17503_7_gram190_run16_eq : (box17503_7_gram190_run8.bind (run row17503Orientation.signs 5 0x1083805282a1a28182a0)) = box17503_7_gram190_run16 := by decide +kernel

private theorem box17503_7_gram190_run : box17503_7_gram189_left.bind (run row17503Orientation.signs 21 0x1083805282a1a28182a021808270a2502150723050a85187a08775835183708350a287a1a08187318031) = box17503_7_gram190_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x1083805282a1a28182a021808270a2502150723050a85187a08775835183708350a287a1a08187318031 box17503_7_gram190_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x1083805282a1a28182a021808270a2502150723050a85187a087 box17503_7_gram190_run8_eq (box17503_7_gram190_run16_eq))

def box17503_7_gram190 : Tree 11 := .close 21 0x1083805282a1a28182a021808270a2502150723050a85187a08775835183708350a287a1a08187318031
private theorem box17503_7_gram190_checked : box17503_7_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram189_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram190_run (by decide +kernel)

private def box17503_7_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram189_right.bind (run row17503Orientation.signs 5 0x75a887a35183a3818031))).map Grid.toRows)
private def box17503_7_gram191_run0 : Option (Grid 11) := box17503_7_gram191_run0Rows.map Grid.ofRows
private theorem box17503_7_gram191_run0_eq : (box17503_7_gram189_right.bind (run row17503Orientation.signs 5 0x75a887a35183a3818031)) = box17503_7_gram191_run0 := by decide +kernel

private theorem box17503_7_gram191_run : box17503_7_gram189_right.bind (run row17503Orientation.signs 5 0x75a887a35183a3818031) = box17503_7_gram191_run0 :=
  box17503_7_gram191_run0_eq

private def box17503_7_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram191_run0 0 0 1 10 (58271646482075) false).map Grid.toRows)
private def box17503_7_gram191_left : Option (Grid 11) := box17503_7_gram191_leftRows.map Grid.ofRows
private theorem box17503_7_gram191_left_eq : splitChild? row17503Orientation.signs box17503_7_gram191_run0 0 0 1 10 (58271646482075) false = box17503_7_gram191_left := by decide +kernel

private def box17503_7_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram191_run0 0 0 1 10 (58271646482075) true).map Grid.toRows)
private def box17503_7_gram191_right : Option (Grid 11) := box17503_7_gram191_rightRows.map Grid.ofRows
private theorem box17503_7_gram191_right_eq : splitChild? row17503Orientation.signs box17503_7_gram191_run0 0 0 1 10 (58271646482075) true = box17503_7_gram191_right := by decide +kernel

private def box17503_7_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram191_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97475a174a182a197817481a2518731518791847183708387a175a184a1))).map Grid.toRows)
private def box17503_7_gram192_run0 : Option (Grid 11) := box17503_7_gram192_run0Rows.map Grid.ofRows
private theorem box17503_7_gram192_run0_eq : (box17503_7_gram191_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97475a174a182a197817481a2518731518791847183708387a175a184a1)) = box17503_7_gram192_run0 := by decide +kernel

private def box17503_7_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram192_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97475a174a182a197817481a251))).map Grid.toRows)
private def box17503_7_gram192_run8 : Option (Grid 11) := box17503_7_gram192_run8Rows.map Grid.ofRows
private theorem box17503_7_gram192_run8_eq : (box17503_7_gram192_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97475a174a182a197817481a251)) = box17503_7_gram192_run8 := by decide +kernel

private def box17503_7_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram192_run8.bind (run row17503Orientation.signs 5 0xa21021a9a0879276a285))).map Grid.toRows)
private def box17503_7_gram192_run16 : Option (Grid 11) := box17503_7_gram192_run16Rows.map Grid.ofRows
private theorem box17503_7_gram192_run16_eq : (box17503_7_gram192_run8.bind (run row17503Orientation.signs 5 0xa21021a9a0879276a285)) = box17503_7_gram192_run16 := by decide +kernel

private theorem box17503_7_gram192_run : box17503_7_gram191_left.bind (run row17503Orientation.signs 21 0xa21021a9a0879276a2857285a97475a174a182a197817481a2518731518791847183708387a175a184a1) = box17503_7_gram192_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a9a0879276a2857285a97475a174a182a197817481a2518731518791847183708387a175a184a1 box17503_7_gram192_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a9a0879276a2857285a97475a174a182a197817481a251 box17503_7_gram192_run8_eq (box17503_7_gram192_run16_eq))

def box17503_7_gram192 : Tree 11 := .close 21 0xa21021a9a0879276a2857285a97475a174a182a197817481a2518731518791847183708387a175a184a1
private theorem box17503_7_gram192_checked : box17503_7_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram191_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram192_run (by decide +kernel)

private def box17503_7_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram191_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285728582a021a0a285a97475a174a182a197817481a25151a85187a08791847183708387a175a184a1a081))).map Grid.toRows)
private def box17503_7_gram193_run0 : Option (Grid 11) := box17503_7_gram193_run0Rows.map Grid.ofRows
private theorem box17503_7_gram193_run0_eq : (box17503_7_gram191_right.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285728582a021a0a285a97475a174a182a197817481a25151a85187a08791847183708387a175a184a1a081)) = box17503_7_gram193_run0 := by decide +kernel

private def box17503_7_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram193_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285728582a021a0a285a97475a174a182a197817481a25151a85187))).map Grid.toRows)
private def box17503_7_gram193_run8 : Option (Grid 11) := box17503_7_gram193_run8Rows.map Grid.ofRows
private theorem box17503_7_gram193_run8_eq : (box17503_7_gram193_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285728582a021a0a285a97475a174a182a197817481a25151a85187)) = box17503_7_gram193_run8 := by decide +kernel

private def box17503_7_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram193_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285728582a021a0a285a974))).map Grid.toRows)
private def box17503_7_gram193_run16 : Option (Grid 11) := box17503_7_gram193_run16Rows.map Grid.ofRows
private theorem box17503_7_gram193_run16_eq : (box17503_7_gram193_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285728582a021a0a285a974)) = box17503_7_gram193_run16 := by decide +kernel

private def box17503_7_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram193_run16.bind (run row17503Orientation.signs 4 0x2180213082103210))).map Grid.toRows)
private def box17503_7_gram193_run24 : Option (Grid 11) := box17503_7_gram193_run24Rows.map Grid.ofRows
private theorem box17503_7_gram193_run24_eq : (box17503_7_gram193_run16.bind (run row17503Orientation.signs 4 0x2180213082103210)) = box17503_7_gram193_run24 := by decide +kernel

private theorem box17503_7_gram193_run : box17503_7_gram191_right.bind (run row17503Orientation.signs 28 0x218021308210321021a99276a285728582a021a0a285a97475a174a182a197817481a25151a85187a08791847183708387a175a184a1a081) = box17503_7_gram193_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x218021308210321021a99276a285728582a021a0a285a97475a174a182a197817481a25151a85187a08791847183708387a175a184a1a081 box17503_7_gram193_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x218021308210321021a99276a285728582a021a0a285a97475a174a182a197817481a25151a85187 box17503_7_gram193_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x218021308210321021a99276a285728582a021a0a285a974 box17503_7_gram193_run16_eq (box17503_7_gram193_run24_eq)))

def box17503_7_gram193 : Tree 11 := .close 28 0x218021308210321021a99276a285728582a021a0a285a97475a174a182a197817481a25151a85187a08791847183708387a175a184a1a081
private theorem box17503_7_gram193_checked : box17503_7_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram191_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram193_run (by decide +kernel)

def box17503_7_gram191 : Tree 11 := .split 5 0x75a887a35183a3818031 1 10 (58271646482075) box17503_7_gram192 box17503_7_gram193
private theorem box17503_7_gram191_checked : box17503_7_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram189_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram191_run box17503_7_gram191_left_eq box17503_7_gram191_right_eq box17503_7_gram192_checked box17503_7_gram193_checked

def box17503_7_gram189 : Tree 11 := .split 2 0x53a882a5 1 8 (123978338667382) box17503_7_gram190 box17503_7_gram191
private theorem box17503_7_gram189_checked : box17503_7_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram188_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram189_run box17503_7_gram189_left_eq box17503_7_gram189_right_eq box17503_7_gram190_checked box17503_7_gram191_checked

private def box17503_7_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram188_right.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_7_gram194_run0 : Option (Grid 11) := box17503_7_gram194_run0Rows.map Grid.ofRows
private theorem box17503_7_gram194_run0_eq : (box17503_7_gram188_right.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a25151a8518353a8a381)) = box17503_7_gram194_run0 := by decide +kernel

private def box17503_7_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram194_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_7_gram194_run8 : Option (Grid 11) := box17503_7_gram194_run8Rows.map Grid.ofRows
private theorem box17503_7_gram194_run8_eq : (box17503_7_gram194_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_7_gram194_run8 := by decide +kernel

private theorem box17503_7_gram194_run : box17503_7_gram188_right.bind (run row17503Orientation.signs 9 0xa28582a1a28582a1a25151a8518353a8a381) = box17503_7_gram194_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a1a28582a1a25151a8518353a8a381 box17503_7_gram194_run0_eq (box17503_7_gram194_run8_eq)

private def box17503_7_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram194_run8 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram194_left : Option (Grid 11) := box17503_7_gram194_leftRows.map Grid.ofRows
private theorem box17503_7_gram194_left_eq : splitChild? row17503Orientation.signs box17503_7_gram194_run8 0 0 1 8 (123978338667382) false = box17503_7_gram194_left := by decide +kernel

private def box17503_7_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram194_run8 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram194_right : Option (Grid 11) := box17503_7_gram194_rightRows.map Grid.ofRows
private theorem box17503_7_gram194_right_eq : splitChild? row17503Orientation.signs box17503_7_gram194_run8 0 0 1 8 (123978338667382) true = box17503_7_gram194_right := by decide +kernel

private def box17503_7_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram194_left.bind (run row17503Orientation.signs 6 0xa871873171a887a3a3818731))).map Grid.toRows)
private def box17503_7_gram195_run0 : Option (Grid 11) := box17503_7_gram195_run0Rows.map Grid.ofRows
private theorem box17503_7_gram195_run0_eq : (box17503_7_gram194_left.bind (run row17503Orientation.signs 6 0xa871873171a887a3a3818731)) = box17503_7_gram195_run0 := by decide +kernel

private theorem box17503_7_gram195_run : box17503_7_gram194_left.bind (run row17503Orientation.signs 6 0xa871873171a887a3a3818731) = box17503_7_gram195_run0 :=
  box17503_7_gram195_run0_eq

def box17503_7_gram195 : Tree 11 := .close 6 0xa871873171a887a3a3818731
private theorem box17503_7_gram195_checked : box17503_7_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram194_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram195_run (by decide +kernel)

private def box17503_7_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram194_right.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a2857183708387a175a182a075a8a28587a382a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram196_run0 : Option (Grid 11) := box17503_7_gram196_run0Rows.map Grid.ofRows
private theorem box17503_7_gram196_run0_eq : (box17503_7_gram194_right.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a2857183708387a175a182a075a8a28587a382a1a381a0818031)) = box17503_7_gram196_run0 := by decide +kernel

private def box17503_7_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram196_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a2857183708387a175a1))).map Grid.toRows)
private def box17503_7_gram196_run8 : Option (Grid 11) := box17503_7_gram196_run8Rows.map Grid.ofRows
private theorem box17503_7_gram196_run8_eq : (box17503_7_gram196_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a2857183708387a175a1)) = box17503_7_gram196_run8 := by decide +kernel

private def box17503_7_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram196_run8.bind (run row17503Orientation.signs 7 0x9276976292a172a19781a25121a0))).map Grid.toRows)
private def box17503_7_gram196_run16 : Option (Grid 11) := box17503_7_gram196_run16Rows.map Grid.ofRows
private theorem box17503_7_gram196_run16_eq : (box17503_7_gram196_run8.bind (run row17503Orientation.signs 7 0x9276976292a172a19781a25121a0)) = box17503_7_gram196_run16 := by decide +kernel

private theorem box17503_7_gram196_run : box17503_7_gram194_right.bind (run row17503Orientation.signs 23 0x9276976292a172a19781a25121a0a9805187a087a2857183708387a175a182a075a8a28587a382a1a381a0818031) = box17503_7_gram196_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9276976292a172a19781a25121a0a9805187a087a2857183708387a175a182a075a8a28587a382a1a381a0818031 box17503_7_gram196_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9276976292a172a19781a25121a0a9805187a087a2857183708387a175a1 box17503_7_gram196_run8_eq (box17503_7_gram196_run16_eq))

def box17503_7_gram196 : Tree 11 := .close 23 0x9276976292a172a19781a25121a0a9805187a087a2857183708387a175a182a075a8a28587a382a1a381a0818031
private theorem box17503_7_gram196_checked : box17503_7_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram194_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram196_run (by decide +kernel)

def box17503_7_gram194 : Tree 11 := .split 9 0xa28582a1a28582a1a25151a8518353a8a381 1 8 (123978338667382) box17503_7_gram195 box17503_7_gram196
private theorem box17503_7_gram194_checked : box17503_7_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram188_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram194_run box17503_7_gram194_left_eq box17503_7_gram194_right_eq box17503_7_gram195_checked box17503_7_gram196_checked

def box17503_7_gram188 : Tree 11 := .split 3 0xa041408184a1 8 10 (-121628468289458) box17503_7_gram189 box17503_7_gram194
private theorem box17503_7_gram188_checked : box17503_7_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram187_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram188_run box17503_7_gram188_left_eq box17503_7_gram188_right_eq box17503_7_gram189_checked box17503_7_gram194_checked

private def box17503_7_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram187_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_7_gram197_run0 : Option (Grid 11) := box17503_7_gram197_run0Rows.map Grid.ofRows
private theorem box17503_7_gram197_run0_eq : (box17503_7_gram187_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_7_gram197_run0 := by decide +kernel

private theorem box17503_7_gram197_run : box17503_7_gram187_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_7_gram197_run0 :=
  box17503_7_gram197_run0_eq

private def box17503_7_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram197_run0 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram197_left : Option (Grid 11) := box17503_7_gram197_leftRows.map Grid.ofRows
private theorem box17503_7_gram197_left_eq : splitChild? row17503Orientation.signs box17503_7_gram197_run0 0 0 8 10 (-121628468289458) false = box17503_7_gram197_left := by decide +kernel

private def box17503_7_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram197_run0 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram197_right : Option (Grid 11) := box17503_7_gram197_rightRows.map Grid.ofRows
private theorem box17503_7_gram197_right_eq : splitChild? row17503Orientation.signs box17503_7_gram197_run0 0 0 8 10 (-121628468289458) true = box17503_7_gram197_right := by decide +kernel

private def box17503_7_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram197_left.bind (run row17503Orientation.signs 2 0x53a882a5))).map Grid.toRows)
private def box17503_7_gram198_run0 : Option (Grid 11) := box17503_7_gram198_run0Rows.map Grid.ofRows
private theorem box17503_7_gram198_run0_eq : (box17503_7_gram197_left.bind (run row17503Orientation.signs 2 0x53a882a5)) = box17503_7_gram198_run0 := by decide +kernel

private theorem box17503_7_gram198_run : box17503_7_gram197_left.bind (run row17503Orientation.signs 2 0x53a882a5) = box17503_7_gram198_run0 :=
  box17503_7_gram198_run0_eq

private def box17503_7_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram198_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram198_left : Option (Grid 11) := box17503_7_gram198_leftRows.map Grid.ofRows
private theorem box17503_7_gram198_left_eq : splitChild? row17503Orientation.signs box17503_7_gram198_run0 0 0 1 8 (123978338667382) false = box17503_7_gram198_left := by decide +kernel

private def box17503_7_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram198_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram198_right : Option (Grid 11) := box17503_7_gram198_rightRows.map Grid.ofRows
private theorem box17503_7_gram198_right_eq : splitChild? row17503Orientation.signs box17503_7_gram198_run0 0 0 1 8 (123978338667382) true = box17503_7_gram198_right := by decide +kernel

private def box17503_7_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram198_left.bind (run row17503Orientation.signs 6 0xa04175a851a8518340818031))).map Grid.toRows)
private def box17503_7_gram199_run0 : Option (Grid 11) := box17503_7_gram199_run0Rows.map Grid.ofRows
private theorem box17503_7_gram199_run0_eq : (box17503_7_gram198_left.bind (run row17503Orientation.signs 6 0xa04175a851a8518340818031)) = box17503_7_gram199_run0 := by decide +kernel

private theorem box17503_7_gram199_run : box17503_7_gram198_left.bind (run row17503Orientation.signs 6 0xa04175a851a8518340818031) = box17503_7_gram199_run0 :=
  box17503_7_gram199_run0_eq

private def box17503_7_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram199_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram199_left : Option (Grid 11) := box17503_7_gram199_leftRows.map Grid.ofRows
private theorem box17503_7_gram199_left_eq : splitChild? row17503Orientation.signs box17503_7_gram199_run0 0 0 1 10 (83614375205027) false = box17503_7_gram199_left := by decide +kernel

private def box17503_7_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram199_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram199_right : Option (Grid 11) := box17503_7_gram199_rightRows.map Grid.ofRows
private theorem box17503_7_gram199_right_eq : splitChild? row17503Orientation.signs box17503_7_gram199_run0 0 0 1 10 (83614375205027) true = box17503_7_gram199_right := by decide +kernel

private def box17503_7_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram199_left.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285a97450a275a174a182a197817481a25187317031518791847183708387a175a184a1a081))).map Grid.toRows)
private def box17503_7_gram200_run0 : Option (Grid 11) := box17503_7_gram200_run0Rows.map Grid.ofRows
private theorem box17503_7_gram200_run0_eq : (box17503_7_gram199_left.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285a97450a275a174a182a197817481a25187317031518791847183708387a175a184a1a081)) = box17503_7_gram200_run0 := by decide +kernel

private def box17503_7_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram200_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285a97450a275a174a182a197817481a25187317031))).map Grid.toRows)
private def box17503_7_gram200_run8 : Option (Grid 11) := box17503_7_gram200_run8Rows.map Grid.ofRows
private theorem box17503_7_gram200_run8_eq : (box17503_7_gram200_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285a97450a275a174a182a197817481a25187317031)) = box17503_7_gram200_run8 := by decide +kernel

private def box17503_7_gram200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram200_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285a97450a2))).map Grid.toRows)
private def box17503_7_gram200_run16 : Option (Grid 11) := box17503_7_gram200_run16Rows.map Grid.ofRows
private theorem box17503_7_gram200_run16_eq : (box17503_7_gram200_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a2857285a97450a2)) = box17503_7_gram200_run16 := by decide +kernel

private def box17503_7_gram200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram200_run16.bind (run row17503Orientation.signs 2 0x521021a9))).map Grid.toRows)
private def box17503_7_gram200_run24 : Option (Grid 11) := box17503_7_gram200_run24Rows.map Grid.ofRows
private theorem box17503_7_gram200_run24_eq : (box17503_7_gram200_run16.bind (run row17503Orientation.signs 2 0x521021a9)) = box17503_7_gram200_run24 := by decide +kernel

private theorem box17503_7_gram200_run : box17503_7_gram199_left.bind (run row17503Orientation.signs 26 0x521021a950a85187a0879276a2857285a97450a275a174a182a197817481a25187317031518791847183708387a175a184a1a081) = box17503_7_gram200_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x521021a950a85187a0879276a2857285a97450a275a174a182a197817481a25187317031518791847183708387a175a184a1a081 box17503_7_gram200_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x521021a950a85187a0879276a2857285a97450a275a174a182a197817481a25187317031 box17503_7_gram200_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x521021a950a85187a0879276a2857285a97450a2 box17503_7_gram200_run16_eq (box17503_7_gram200_run24_eq)))

def box17503_7_gram200 : Tree 11 := .close 26 0x521021a950a85187a0879276a2857285a97450a275a174a182a197817481a25187317031518791847183708387a175a184a1a081
private theorem box17503_7_gram200_checked : box17503_7_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram199_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram200_run (by decide +kernel)

private def box17503_7_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram199_right.bind (run row17503Orientation.signs 8 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a0879184a97475a174a154a1978172518731703184a0518791847183708387a175a17481408184a051a887a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram201_run0 : Option (Grid 11) := box17503_7_gram201_run0Rows.map Grid.ofRows
private theorem box17503_7_gram201_run0_eq : (box17503_7_gram199_right.bind (run row17503Orientation.signs 8 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a0879184a97475a174a154a1978172518731703184a0518791847183708387a175a17481408184a051a887a384a1a381a081)) = box17503_7_gram201_run0 := by decide +kernel

private def box17503_7_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram201_run0.bind (run row17503Orientation.signs 8 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a0879184a97475a174a154a1978172518731703184a0518791847183708387a175a1))).map Grid.toRows)
private def box17503_7_gram201_run8 : Option (Grid 11) := box17503_7_gram201_run8Rows.map Grid.ofRows
private theorem box17503_7_gram201_run8_eq : (box17503_7_gram201_run0.bind (run row17503Orientation.signs 8 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a0879184a97475a174a154a1978172518731703184a0518791847183708387a175a1)) = box17503_7_gram201_run8 := by decide +kernel

private def box17503_7_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram201_run8.bind (run row17503Orientation.signs 8 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a0879184a97475a174a154a1978172518731))).map Grid.toRows)
private def box17503_7_gram201_run16 : Option (Grid 11) := box17503_7_gram201_run16Rows.map Grid.ofRows
private theorem box17503_7_gram201_run16_eq : (box17503_7_gram201_run8.bind (run row17503Orientation.signs 8 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a0879184a97475a174a154a1978172518731)) = box17503_7_gram201_run16 := by decide +kernel

private def box17503_7_gram201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram201_run16.bind (run row17503Orientation.signs 8 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a087))).map Grid.toRows)
private def box17503_7_gram201_run24 : Option (Grid 11) := box17503_7_gram201_run24Rows.map Grid.ofRows
private theorem box17503_7_gram201_run24_eq : (box17503_7_gram201_run16.bind (run row17503Orientation.signs 8 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a087)) = box17503_7_gram201_run24 := by decide +kernel

private def box17503_7_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram201_run24.bind (run row17503Orientation.signs 8 0x928192318231218082402130321021a942989276a2859184))).map Grid.toRows)
private def box17503_7_gram201_run32 : Option (Grid 11) := box17503_7_gram201_run32Rows.map Grid.ofRows
private theorem box17503_7_gram201_run32_eq : (box17503_7_gram201_run24.bind (run row17503Orientation.signs 8 0x928192318231218082402130321021a942989276a2859184)) = box17503_7_gram201_run32 := by decide +kernel

private def box17503_7_gram201_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram201_run32.bind (run row17503Orientation.signs 4 0x9281923182312180))).map Grid.toRows)
private def box17503_7_gram201_run40 : Option (Grid 11) := box17503_7_gram201_run40Rows.map Grid.ofRows
private theorem box17503_7_gram201_run40_eq : (box17503_7_gram201_run32.bind (run row17503Orientation.signs 4 0x9281923182312180)) = box17503_7_gram201_run40 := by decide +kernel

private theorem box17503_7_gram201_run : box17503_7_gram199_right.bind (run row17503Orientation.signs 44 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a0879184a97475a174a154a1978172518731703184a0518791847183708387a175a17481408184a051a887a384a1a381a081) = box17503_7_gram201_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a0879184a97475a174a154a1978172518731703184a0518791847183708387a175a17481408184a051a887a384a1a381a081 box17503_7_gram201_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a0879184a97475a174a154a1978172518731703184a0518791847183708387a175a1 box17503_7_gram201_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a0879184a97475a174a154a1978172518731 box17503_7_gram201_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a087 box17503_7_gram201_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x928192318231218082402130321021a942989276a2859184 box17503_7_gram201_run32_eq (box17503_7_gram201_run40_eq)))))

def box17503_7_gram201 : Tree 11 := .close 44 0x928192318231218082402130321021a942989276a2859184978193817251425184a082705187a0879184a97475a174a154a1978172518731703184a0518791847183708387a175a17481408184a051a887a384a1a381a081
private theorem box17503_7_gram201_checked : box17503_7_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram199_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram201_run (by decide +kernel)

def box17503_7_gram199 : Tree 11 := .split 6 0xa04175a851a8518340818031 1 10 (83614375205027) box17503_7_gram200 box17503_7_gram201
private theorem box17503_7_gram199_checked : box17503_7_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram198_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram199_run box17503_7_gram199_left_eq box17503_7_gram199_right_eq box17503_7_gram200_checked box17503_7_gram201_checked

private def box17503_7_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram198_right.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_7_gram202_run0 : Option (Grid 11) := box17503_7_gram202_run0Rows.map Grid.ofRows
private theorem box17503_7_gram202_run0_eq : (box17503_7_gram198_right.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_7_gram202_run0 := by decide +kernel

private theorem box17503_7_gram202_run : box17503_7_gram198_right.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_7_gram202_run0 :=
  box17503_7_gram202_run0_eq

private def box17503_7_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram202_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram202_left : Option (Grid 11) := box17503_7_gram202_leftRows.map Grid.ofRows
private theorem box17503_7_gram202_left_eq : splitChild? row17503Orientation.signs box17503_7_gram202_run0 0 0 1 10 (83614375205027) false = box17503_7_gram202_left := by decide +kernel

private def box17503_7_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram202_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram202_right : Option (Grid 11) := box17503_7_gram202_rightRows.map Grid.ofRows
private theorem box17503_7_gram202_right_eq : splitChild? row17503Orientation.signs box17503_7_gram202_run0 0 0 1 10 (83614375205027) true = box17503_7_gram202_right := by decide +kernel

private def box17503_7_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram202_left.bind (run row17503Orientation.signs 6 0x512075a850a887a3a381a081))).map Grid.toRows)
private def box17503_7_gram203_run0 : Option (Grid 11) := box17503_7_gram203_run0Rows.map Grid.ofRows
private theorem box17503_7_gram203_run0_eq : (box17503_7_gram202_left.bind (run row17503Orientation.signs 6 0x512075a850a887a3a381a081)) = box17503_7_gram203_run0 := by decide +kernel

private theorem box17503_7_gram203_run : box17503_7_gram202_left.bind (run row17503Orientation.signs 6 0x512075a850a887a3a381a081) = box17503_7_gram203_run0 :=
  box17503_7_gram203_run0_eq

private def box17503_7_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram203_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram203_left : Option (Grid 11) := box17503_7_gram203_leftRows.map Grid.ofRows
private theorem box17503_7_gram203_left_eq : splitChild? row17503Orientation.signs box17503_7_gram203_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram203_left := by decide +kernel

private def box17503_7_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram203_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram203_right : Option (Grid 11) := box17503_7_gram203_rightRows.map Grid.ofRows
private theorem box17503_7_gram203_right_eq : splitChild? row17503Orientation.signs box17503_7_gram203_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram203_right := by decide +kernel

private def box17503_7_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram203_left.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28597a175a182a0a9809781a251904151a8518782a5918487a184a1))).map Grid.toRows)
private def box17503_7_gram204_run0 : Option (Grid 11) := box17503_7_gram204_run0Rows.map Grid.ofRows
private theorem box17503_7_gram204_run0_eq : (box17503_7_gram203_left.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28597a175a182a0a9809781a251904151a8518782a5918487a184a1)) = box17503_7_gram204_run0 := by decide +kernel

private def box17503_7_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram204_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28597a175a182a0a9809781))).map Grid.toRows)
private def box17503_7_gram204_run8 : Option (Grid 11) := box17503_7_gram204_run8Rows.map Grid.ofRows
private theorem box17503_7_gram204_run8_eq : (box17503_7_gram204_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28597a175a182a0a9809781)) = box17503_7_gram204_run8 := by decide +kernel

private def box17503_7_gram204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram204_run8.bind (run row17503Orientation.signs 3 0x312021a932a8))).map Grid.toRows)
private def box17503_7_gram204_run16 : Option (Grid 11) := box17503_7_gram204_run16Rows.map Grid.ofRows
private theorem box17503_7_gram204_run16_eq : (box17503_7_gram204_run8.bind (run row17503Orientation.signs 3 0x312021a932a8)) = box17503_7_gram204_run16 := by decide +kernel

private theorem box17503_7_gram204_run : box17503_7_gram203_left.bind (run row17503Orientation.signs 19 0x312021a932a8927672a5a28597a175a182a0a9809781a251904151a8518782a5918487a184a1) = box17503_7_gram204_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312021a932a8927672a5a28597a175a182a0a9809781a251904151a8518782a5918487a184a1 box17503_7_gram204_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a932a8927672a5a28597a175a182a0a9809781 box17503_7_gram204_run8_eq (box17503_7_gram204_run16_eq))

def box17503_7_gram204 : Tree 11 := .close 19 0x312021a932a8927672a5a28597a175a182a0a9809781a251904151a8518782a5918487a184a1
private theorem box17503_7_gram204_checked : box17503_7_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram203_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram204_run (by decide +kernel)

private def box17503_7_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram203_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a2859184a97450a274a182a197817481a251725184a075a851a850a89184718387a184a140a1a081))).map Grid.toRows)
private def box17503_7_gram205_run0 : Option (Grid 11) := box17503_7_gram205_run0Rows.map Grid.ofRows
private theorem box17503_7_gram205_run0_eq : (box17503_7_gram203_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a2859184a97450a274a182a197817481a251725184a075a851a850a89184718387a184a140a1a081)) = box17503_7_gram205_run0 := by decide +kernel

private def box17503_7_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram205_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a2859184a97450a274a182a197817481a251725184a075a8))).map Grid.toRows)
private def box17503_7_gram205_run8 : Option (Grid 11) := box17503_7_gram205_run8Rows.map Grid.ofRows
private theorem box17503_7_gram205_run8_eq : (box17503_7_gram205_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a2859184a97450a274a182a197817481a251725184a075a8)) = box17503_7_gram205_run8 := by decide +kernel

private def box17503_7_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram205_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a2859184a97450a2))).map Grid.toRows)
private def box17503_7_gram205_run16 : Option (Grid 11) := box17503_7_gram205_run16Rows.map Grid.ofRows
private theorem box17503_7_gram205_run16_eq : (box17503_7_gram205_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a2859184a97450a2)) = box17503_7_gram205_run16 := by decide +kernel

private theorem box17503_7_gram205_run : box17503_7_gram203_right.bind (run row17503Orientation.signs 24 0x8051512021a99276a2859184a97450a274a182a197817481a251725184a075a851a850a89184718387a184a140a1a081) = box17503_7_gram205_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8051512021a99276a2859184a97450a274a182a197817481a251725184a075a851a850a89184718387a184a140a1a081 box17503_7_gram205_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8051512021a99276a2859184a97450a274a182a197817481a251725184a075a8 box17503_7_gram205_run8_eq (box17503_7_gram205_run16_eq))

def box17503_7_gram205 : Tree 11 := .close 24 0x8051512021a99276a2859184a97450a274a182a197817481a251725184a075a851a850a89184718387a184a140a1a081
private theorem box17503_7_gram205_checked : box17503_7_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram203_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram205_run (by decide +kernel)

def box17503_7_gram203 : Tree 11 := .split 6 0x512075a850a887a3a381a081 8 10 (-134299832650934) box17503_7_gram204 box17503_7_gram205
private theorem box17503_7_gram203_checked : box17503_7_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram202_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram203_run box17503_7_gram203_left_eq box17503_7_gram203_right_eq box17503_7_gram204_checked box17503_7_gram205_checked

private theorem box17503_7_gram206_run : box17503_7_gram202_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram202_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram202_right

private def box17503_7_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram202_right 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram206_left : Option (Grid 11) := box17503_7_gram206_leftRows.map Grid.ofRows
private theorem box17503_7_gram206_left_eq : splitChild? row17503Orientation.signs box17503_7_gram202_right 0 0 8 10 (-134299832650934) false = box17503_7_gram206_left := by decide +kernel

private def box17503_7_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram202_right 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram206_right : Option (Grid 11) := box17503_7_gram206_rightRows.map Grid.ofRows
private theorem box17503_7_gram206_right_eq : splitChild? row17503Orientation.signs box17503_7_gram202_right 0 0 8 10 (-134299832650934) true = box17503_7_gram206_right := by decide +kernel

private def box17503_7_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram206_left.bind (run row17503Orientation.signs 8 0xa4212130321021a932a842989276a28597a474a192a172a1a32182a042a0213032a8a28582a0745375a154a1a251a98051a89041512053a850a882a584a1a3814381a081))).map Grid.toRows)
private def box17503_7_gram207_run0 : Option (Grid 11) := box17503_7_gram207_run0Rows.map Grid.ofRows
private theorem box17503_7_gram207_run0_eq : (box17503_7_gram206_left.bind (run row17503Orientation.signs 8 0xa4212130321021a932a842989276a28597a474a192a172a1a32182a042a0213032a8a28582a0745375a154a1a251a98051a89041512053a850a882a584a1a3814381a081)) = box17503_7_gram207_run0 := by decide +kernel

private def box17503_7_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram207_run0.bind (run row17503Orientation.signs 8 0xa4212130321021a932a842989276a28597a474a192a172a1a32182a042a0213032a8a28582a0745375a154a1a251a98051a89041))).map Grid.toRows)
private def box17503_7_gram207_run8 : Option (Grid 11) := box17503_7_gram207_run8Rows.map Grid.ofRows
private theorem box17503_7_gram207_run8_eq : (box17503_7_gram207_run0.bind (run row17503Orientation.signs 8 0xa4212130321021a932a842989276a28597a474a192a172a1a32182a042a0213032a8a28582a0745375a154a1a251a98051a89041)) = box17503_7_gram207_run8 := by decide +kernel

private def box17503_7_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram207_run8.bind (run row17503Orientation.signs 8 0xa4212130321021a932a842989276a28597a474a192a172a1a32182a042a0213032a8a285))).map Grid.toRows)
private def box17503_7_gram207_run16 : Option (Grid 11) := box17503_7_gram207_run16Rows.map Grid.ofRows
private theorem box17503_7_gram207_run16_eq : (box17503_7_gram207_run8.bind (run row17503Orientation.signs 8 0xa4212130321021a932a842989276a28597a474a192a172a1a32182a042a0213032a8a285)) = box17503_7_gram207_run16 := by decide +kernel

private def box17503_7_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram207_run16.bind (run row17503Orientation.signs 8 0xa4212130321021a932a842989276a28597a474a1))).map Grid.toRows)
private def box17503_7_gram207_run24 : Option (Grid 11) := box17503_7_gram207_run24Rows.map Grid.ofRows
private theorem box17503_7_gram207_run24_eq : (box17503_7_gram207_run16.bind (run row17503Orientation.signs 8 0xa4212130321021a932a842989276a28597a474a1)) = box17503_7_gram207_run24 := by decide +kernel

private def box17503_7_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram207_run24.bind (run row17503Orientation.signs 2 0xa4212130))).map Grid.toRows)
private def box17503_7_gram207_run32 : Option (Grid 11) := box17503_7_gram207_run32Rows.map Grid.ofRows
private theorem box17503_7_gram207_run32_eq : (box17503_7_gram207_run24.bind (run row17503Orientation.signs 2 0xa4212130)) = box17503_7_gram207_run32 := by decide +kernel

private theorem box17503_7_gram207_run : box17503_7_gram206_left.bind (run row17503Orientation.signs 34 0xa4212130321021a932a842989276a28597a474a192a172a1a32182a042a0213032a8a28582a0745375a154a1a251a98051a89041512053a850a882a584a1a3814381a081) = box17503_7_gram207_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa4212130321021a932a842989276a28597a474a192a172a1a32182a042a0213032a8a28582a0745375a154a1a251a98051a89041512053a850a882a584a1a3814381a081 box17503_7_gram207_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa4212130321021a932a842989276a28597a474a192a172a1a32182a042a0213032a8a28582a0745375a154a1a251a98051a89041 box17503_7_gram207_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa4212130321021a932a842989276a28597a474a192a172a1a32182a042a0213032a8a285 box17503_7_gram207_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa4212130321021a932a842989276a28597a474a1 box17503_7_gram207_run24_eq (box17503_7_gram207_run32_eq))))

def box17503_7_gram207 : Tree 11 := .close 34 0xa4212130321021a932a842989276a28597a474a192a172a1a32182a042a0213032a8a28582a0745375a154a1a251a98051a89041512053a850a882a584a1a3814381a081
private theorem box17503_7_gram207_checked : box17503_7_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram206_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram207_run (by decide +kernel)

private def box17503_7_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram206_right.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285978182a0a98075a1a371a251904151a85187518387a175a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram208_run0 : Option (Grid 11) := box17503_7_gram208_run0Rows.map Grid.ofRows
private theorem box17503_7_gram208_run0_eq : (box17503_7_gram206_right.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285978182a0a98075a1a371a251904151a85187518387a175a8918487a384a1a381a081)) = box17503_7_gram208_run0 := by decide +kernel

private def box17503_7_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram208_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285978182a0a98075a1a371a251904151a85187))).map Grid.toRows)
private def box17503_7_gram208_run8 : Option (Grid 11) := box17503_7_gram208_run8Rows.map Grid.ofRows
private theorem box17503_7_gram208_run8_eq : (box17503_7_gram208_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a285978182a0a98075a1a371a251904151a85187)) = box17503_7_gram208_run8 := by decide +kernel

private def box17503_7_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram208_run8.bind (run row17503Orientation.signs 7 0x312021a932a8927672a5a2859781))).map Grid.toRows)
private def box17503_7_gram208_run16 : Option (Grid 11) := box17503_7_gram208_run16Rows.map Grid.ofRows
private theorem box17503_7_gram208_run16_eq : (box17503_7_gram208_run8.bind (run row17503Orientation.signs 7 0x312021a932a8927672a5a2859781)) = box17503_7_gram208_run16 := by decide +kernel

private theorem box17503_7_gram208_run : box17503_7_gram206_right.bind (run row17503Orientation.signs 23 0x312021a932a8927672a5a285978182a0a98075a1a371a251904151a85187518387a175a8918487a384a1a381a081) = box17503_7_gram208_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312021a932a8927672a5a285978182a0a98075a1a371a251904151a85187518387a175a8918487a384a1a381a081 box17503_7_gram208_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a932a8927672a5a285978182a0a98075a1a371a251904151a85187 box17503_7_gram208_run8_eq (box17503_7_gram208_run16_eq))

def box17503_7_gram208 : Tree 11 := .close 23 0x312021a932a8927672a5a285978182a0a98075a1a371a251904151a85187518387a175a8918487a384a1a381a081
private theorem box17503_7_gram208_checked : box17503_7_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram206_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram208_run (by decide +kernel)

def box17503_7_gram206 : Tree 11 := .split 0 0x0 8 10 (-134299832650934) box17503_7_gram207 box17503_7_gram208
private theorem box17503_7_gram206_checked : box17503_7_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram202_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram206_run box17503_7_gram206_left_eq box17503_7_gram206_right_eq box17503_7_gram207_checked box17503_7_gram208_checked

def box17503_7_gram202 : Tree 11 := .split 4 0xa041408184a18031 1 10 (83614375205027) box17503_7_gram203 box17503_7_gram206
private theorem box17503_7_gram202_checked : box17503_7_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram198_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram202_run box17503_7_gram202_left_eq box17503_7_gram202_right_eq box17503_7_gram203_checked box17503_7_gram206_checked

def box17503_7_gram198 : Tree 11 := .split 2 0x53a882a5 1 8 (123978338667382) box17503_7_gram199 box17503_7_gram202
private theorem box17503_7_gram198_checked : box17503_7_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram197_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram198_run box17503_7_gram198_left_eq box17503_7_gram198_right_eq box17503_7_gram199_checked box17503_7_gram202_checked

private def box17503_7_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram197_right.bind (run row17503Orientation.signs 4 0xa041408175a884a1))).map Grid.toRows)
private def box17503_7_gram209_run0 : Option (Grid 11) := box17503_7_gram209_run0Rows.map Grid.ofRows
private theorem box17503_7_gram209_run0_eq : (box17503_7_gram197_right.bind (run row17503Orientation.signs 4 0xa041408175a884a1)) = box17503_7_gram209_run0 := by decide +kernel

private theorem box17503_7_gram209_run : box17503_7_gram197_right.bind (run row17503Orientation.signs 4 0xa041408175a884a1) = box17503_7_gram209_run0 :=
  box17503_7_gram209_run0_eq

private def box17503_7_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram209_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram209_left : Option (Grid 11) := box17503_7_gram209_leftRows.map Grid.ofRows
private theorem box17503_7_gram209_left_eq : splitChild? row17503Orientation.signs box17503_7_gram209_run0 0 0 1 8 (123978338667382) false = box17503_7_gram209_left := by decide +kernel

private def box17503_7_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram209_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram209_right : Option (Grid 11) := box17503_7_gram209_rightRows.map Grid.ofRows
private theorem box17503_7_gram209_right_eq : splitChild? row17503Orientation.signs box17503_7_gram209_run0 0 0 1 8 (123978338667382) true = box17503_7_gram209_right := by decide +kernel

private def box17503_7_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram209_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a0a250215051a850a85187a08771835183708387a187a350a2a381a081408187318031))).map Grid.toRows)
private def box17503_7_gram210_run0 : Option (Grid 11) := box17503_7_gram210_run0Rows.map Grid.ofRows
private theorem box17503_7_gram210_run0_eq : (box17503_7_gram209_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a0a250215051a850a85187a08771835183708387a187a350a2a381a081408187318031)) = box17503_7_gram210_run0 := by decide +kernel

private def box17503_7_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram210_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a0a250215051a850a85187a087718351837083))).map Grid.toRows)
private def box17503_7_gram210_run8 : Option (Grid 11) := box17503_7_gram210_run8Rows.map Grid.ofRows
private theorem box17503_7_gram210_run8_eq : (box17503_7_gram210_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a0a250215051a850a85187a087718351837083)) = box17503_7_gram210_run8 := by decide +kernel

private def box17503_7_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram210_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a0a250))).map Grid.toRows)
private def box17503_7_gram210_run16 : Option (Grid 11) := box17503_7_gram210_run16Rows.map Grid.ofRows
private theorem box17503_7_gram210_run16_eq : (box17503_7_gram210_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781748184a082a0a250)) = box17503_7_gram210_run16 := by decide +kernel

private def box17503_7_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram210_run16.bind (run row17503Orientation.signs 5 0x21a99276a28572859184))).map Grid.toRows)
private def box17503_7_gram210_run24 : Option (Grid 11) := box17503_7_gram210_run24Rows.map Grid.ofRows
private theorem box17503_7_gram210_run24_eq : (box17503_7_gram210_run16.bind (run row17503Orientation.signs 5 0x21a99276a28572859184)) = box17503_7_gram210_run24 := by decide +kernel

private theorem box17503_7_gram210_run : box17503_7_gram209_left.bind (run row17503Orientation.signs 29 0x21a99276a28572859184a97475a174a19781748184a082a0a250215051a850a85187a08771835183708387a187a350a2a381a081408187318031) = box17503_7_gram210_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a99276a28572859184a97475a174a19781748184a082a0a250215051a850a85187a08771835183708387a187a350a2a381a081408187318031 box17503_7_gram210_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a99276a28572859184a97475a174a19781748184a082a0a250215051a850a85187a087718351837083 box17503_7_gram210_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a99276a28572859184a97475a174a19781748184a082a0a250 box17503_7_gram210_run16_eq (box17503_7_gram210_run24_eq)))

def box17503_7_gram210 : Tree 11 := .close 29 0x21a99276a28572859184a97475a174a19781748184a082a0a250215051a850a85187a08771835183708387a187a350a2a381a081408187318031
private theorem box17503_7_gram210_checked : box17503_7_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram209_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram210_run (by decide +kernel)

private def box17503_7_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram209_right.bind (run row17503Orientation.signs 5 0x51a8518353a8a3818031))).map Grid.toRows)
private def box17503_7_gram211_run0 : Option (Grid 11) := box17503_7_gram211_run0Rows.map Grid.ofRows
private theorem box17503_7_gram211_run0_eq : (box17503_7_gram209_right.bind (run row17503Orientation.signs 5 0x51a8518353a8a3818031)) = box17503_7_gram211_run0 := by decide +kernel

private theorem box17503_7_gram211_run : box17503_7_gram209_right.bind (run row17503Orientation.signs 5 0x51a8518353a8a3818031) = box17503_7_gram211_run0 :=
  box17503_7_gram211_run0_eq

private def box17503_7_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram211_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram211_left : Option (Grid 11) := box17503_7_gram211_leftRows.map Grid.ofRows
private theorem box17503_7_gram211_left_eq : splitChild? row17503Orientation.signs box17503_7_gram211_run0 0 0 1 10 (83614375205027) false = box17503_7_gram211_left := by decide +kernel

private def box17503_7_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram211_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram211_right : Option (Grid 11) := box17503_7_gram211_rightRows.map Grid.ofRows
private theorem box17503_7_gram211_right_eq : splitChild? row17503Orientation.signs box17503_7_gram211_run0 0 0 1 10 (83614375205027) true = box17503_7_gram211_right := by decide +kernel

private def box17503_7_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram211_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a285718387a182a1904187a5a285918475a184a182a1a081a251))).map Grid.toRows)
private def box17503_7_gram212_run0 : Option (Grid 11) := box17503_7_gram212_run0Rows.map Grid.ofRows
private theorem box17503_7_gram212_run0_eq : (box17503_7_gram211_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a285718387a182a1904187a5a285918475a184a182a1a081a251)) = box17503_7_gram212_run0 := by decide +kernel

private def box17503_7_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram212_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a285718387a182a19041))).map Grid.toRows)
private def box17503_7_gram212_run8 : Option (Grid 11) := box17503_7_gram212_run8Rows.map Grid.ofRows
private theorem box17503_7_gram212_run8_eq : (box17503_7_gram212_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a285718387a182a19041)) = box17503_7_gram212_run8 := by decide +kernel

private def box17503_7_gram212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram212_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0))).map Grid.toRows)
private def box17503_7_gram212_run16 : Option (Grid 11) := box17503_7_gram212_run16Rows.map Grid.ofRows
private theorem box17503_7_gram212_run16_eq : (box17503_7_gram212_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0)) = box17503_7_gram212_run16 := by decide +kernel

private theorem box17503_7_gram212_run : box17503_7_gram211_left.bind (run row17503Orientation.signs 24 0x21a77296a28592a19781a25182a021a0a9805187a087a285718387a182a1904187a5a285918475a184a182a1a081a251) = box17503_7_gram212_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a77296a28592a19781a25182a021a0a9805187a087a285718387a182a1904187a5a285918475a184a182a1a081a251 box17503_7_gram212_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a28592a19781a25182a021a0a9805187a087a285718387a182a19041 box17503_7_gram212_run8_eq (box17503_7_gram212_run16_eq))

def box17503_7_gram212 : Tree 11 := .close 24 0x21a77296a28592a19781a25182a021a0a9805187a087a285718387a182a1904187a5a285918475a184a182a1a081a251
private theorem box17503_7_gram212_checked : box17503_7_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram211_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram212_run (by decide +kernel)

private def box17503_7_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram211_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a091a4a97497814081a25150a85187a08782a571a4918487a175a174a1748184a087a384a1a381a081a371))).map Grid.toRows)
private def box17503_7_gram213_run0 : Option (Grid 11) := box17503_7_gram213_run0Rows.map Grid.ofRows
private theorem box17503_7_gram213_run0_eq : (box17503_7_gram211_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a091a4a97497814081a25150a85187a08782a571a4918487a175a174a1748184a087a384a1a381a081a371)) = box17503_7_gram213_run0 := by decide +kernel

private def box17503_7_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram213_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a091a4a97497814081a25150a85187a08782a571a4918487a175a1))).map Grid.toRows)
private def box17503_7_gram213_run8 : Option (Grid 11) := box17503_7_gram213_run8Rows.map Grid.ofRows
private theorem box17503_7_gram213_run8_eq : (box17503_7_gram213_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a091a4a97497814081a25150a85187a08782a571a4918487a175a1)) = box17503_7_gram213_run8 := by decide +kernel

private def box17503_7_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram213_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a091a4a97497814081a251))).map Grid.toRows)
private def box17503_7_gram213_run16 : Option (Grid 11) := box17503_7_gram213_run16Rows.map Grid.ofRows
private theorem box17503_7_gram213_run16_eq : (box17503_7_gram213_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a091a4a97497814081a251)) = box17503_7_gram213_run16 := by decide +kernel

private def box17503_7_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram213_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1))).map Grid.toRows)
private def box17503_7_gram213_run24 : Option (Grid 11) := box17503_7_gram213_run24Rows.map Grid.ofRows
private theorem box17503_7_gram213_run24_eq : (box17503_7_gram213_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28572859184a97475a1)) = box17503_7_gram213_run24 := by decide +kernel

private def box17503_7_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram213_run24.bind (run row17503Orientation.signs 3 0xa52121a05120))).map Grid.toRows)
private def box17503_7_gram213_run32 : Option (Grid 11) := box17503_7_gram213_run32Rows.map Grid.ofRows
private theorem box17503_7_gram213_run32_eq : (box17503_7_gram213_run24.bind (run row17503Orientation.signs 3 0xa52121a05120)) = box17503_7_gram213_run32 := by decide +kernel

private theorem box17503_7_gram213_run : box17503_7_gram211_right.bind (run row17503Orientation.signs 35 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a091a4a97497814081a25150a85187a08782a571a4918487a175a174a1748184a087a384a1a381a081a371) = box17503_7_gram213_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a091a4a97497814081a25150a85187a08782a571a4918487a175a174a1748184a087a384a1a381a081a371 box17503_7_gram213_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a091a4a97497814081a25150a85187a08782a571a4918487a175a1 box17503_7_gram213_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a091a4a97497814081a251 box17503_7_gram213_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121a05120a21021a99276a28572859184a97475a1 box17503_7_gram213_run24_eq (box17503_7_gram213_run32_eq))))

def box17503_7_gram213 : Tree 11 := .close 35 0xa52121a05120a21021a99276a28572859184a97475a1978184a082a091a4a97497814081a25150a85187a08782a571a4918487a175a174a1748184a087a384a1a381a081a371
private theorem box17503_7_gram213_checked : box17503_7_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram211_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram213_run (by decide +kernel)

def box17503_7_gram211 : Tree 11 := .split 5 0x51a8518353a8a3818031 1 10 (83614375205027) box17503_7_gram212 box17503_7_gram213
private theorem box17503_7_gram211_checked : box17503_7_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram209_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram211_run box17503_7_gram211_left_eq box17503_7_gram211_right_eq box17503_7_gram212_checked box17503_7_gram213_checked

def box17503_7_gram209 : Tree 11 := .split 4 0xa041408175a884a1 1 8 (123978338667382) box17503_7_gram210 box17503_7_gram211
private theorem box17503_7_gram209_checked : box17503_7_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram197_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram209_run box17503_7_gram209_left_eq box17503_7_gram209_right_eq box17503_7_gram210_checked box17503_7_gram211_checked

def box17503_7_gram197 : Tree 11 := .split 1 0xa371 8 10 (-121628468289458) box17503_7_gram198 box17503_7_gram209
private theorem box17503_7_gram197_checked : box17503_7_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram187_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram197_run box17503_7_gram197_left_eq box17503_7_gram197_right_eq box17503_7_gram198_checked box17503_7_gram209_checked

def box17503_7_gram187 : Tree 11 := .split 0 0x0 1 10 (70943010843551) box17503_7_gram188 box17503_7_gram197
theorem box17503_7_gram187_checked : box17503_7_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram186_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram187_run box17503_7_gram187_left_eq box17503_7_gram187_right_eq box17503_7_gram188_checked box17503_7_gram197_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

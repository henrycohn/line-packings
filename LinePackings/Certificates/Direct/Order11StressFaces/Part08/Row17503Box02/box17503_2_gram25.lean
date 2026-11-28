module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram25_run : box17503_2_gram24_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram24_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram24_left

private def box17503_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram24_left 0 0 8 10 (-143861397634744) false).map Grid.toRows)
private def box17503_2_gram25_left : Option (Grid 11) := box17503_2_gram25_leftRows.map Grid.ofRows
private theorem box17503_2_gram25_left_eq : splitChild? row17503Orientation.signs box17503_2_gram24_left 0 0 8 10 (-143861397634744) false = box17503_2_gram25_left := by decide +kernel

private def box17503_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram24_left 0 0 8 10 (-143861397634744) true).map Grid.toRows)
private def box17503_2_gram25_right : Option (Grid 11) := box17503_2_gram25_rightRows.map Grid.ofRows
private theorem box17503_2_gram25_right_eq : splitChild? row17503Orientation.signs box17503_2_gram24_left 0 0 8 10 (-143861397634744) true = box17503_2_gram25_right := by decide +kernel

private def box17503_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram25_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28584a1))).map Grid.toRows)
private def box17503_2_gram26_run0 : Option (Grid 11) := box17503_2_gram26_run0Rows.map Grid.ofRows
private theorem box17503_2_gram26_run0_eq : (box17503_2_gram25_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28584a1)) = box17503_2_gram26_run0 := by decide +kernel

private def box17503_2_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram26_run0.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5))).map Grid.toRows)
private def box17503_2_gram26_run8 : Option (Grid 11) := box17503_2_gram26_run8Rows.map Grid.ofRows
private theorem box17503_2_gram26_run8_eq : (box17503_2_gram26_run0.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5)) = box17503_2_gram26_run8 := by decide +kernel

private theorem box17503_2_gram26_run : box17503_2_gram25_left.bind (run row17503Orientation.signs 12 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28584a1) = box17503_2_gram26_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28584a1 box17503_2_gram26_run0_eq (box17503_2_gram26_run8_eq)

private def box17503_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram26_run8 0 0 1 8 (145555394350447) false).map Grid.toRows)
private def box17503_2_gram26_left : Option (Grid 11) := box17503_2_gram26_leftRows.map Grid.ofRows
private theorem box17503_2_gram26_left_eq : splitChild? row17503Orientation.signs box17503_2_gram26_run8 0 0 1 8 (145555394350447) false = box17503_2_gram26_left := by decide +kernel

private def box17503_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram26_run8 0 0 1 8 (145555394350447) true).map Grid.toRows)
private def box17503_2_gram26_right : Option (Grid 11) := box17503_2_gram26_rightRows.map Grid.ofRows
private theorem box17503_2_gram26_right_eq : splitChild? row17503Orientation.signs box17503_2_gram26_run8 0 0 1 8 (145555394350447) true = box17503_2_gram26_right := by decide +kernel

private def box17503_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram26_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_2_gram27_run0 : Option (Grid 11) := box17503_2_gram27_run0Rows.map Grid.ofRows
private theorem box17503_2_gram27_run0_eq : (box17503_2_gram26_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_2_gram27_run0 := by decide +kernel

private theorem box17503_2_gram27_run : box17503_2_gram26_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_2_gram27_run0 :=
  box17503_2_gram27_run0_eq

private def box17503_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram27_run0 0 0 1 10 (14746568900760) false).map Grid.toRows)
private def box17503_2_gram27_left : Option (Grid 11) := box17503_2_gram27_leftRows.map Grid.ofRows
private theorem box17503_2_gram27_left_eq : splitChild? row17503Orientation.signs box17503_2_gram27_run0 0 0 1 10 (14746568900760) false = box17503_2_gram27_left := by decide +kernel

private def box17503_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram27_run0 0 0 1 10 (14746568900760) true).map Grid.toRows)
private def box17503_2_gram27_right : Option (Grid 11) := box17503_2_gram27_rightRows.map Grid.ofRows
private theorem box17503_2_gram27_right_eq : splitChild? row17503Orientation.signs box17503_2_gram27_run0 0 0 1 10 (14746568900760) true = box17503_2_gram27_right := by decide +kernel

private def box17503_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram27_left.bind (run row17503Orientation.signs 4 0x518350a2a081a041))).map Grid.toRows)
private def box17503_2_gram28_run0 : Option (Grid 11) := box17503_2_gram28_run0Rows.map Grid.ofRows
private theorem box17503_2_gram28_run0_eq : (box17503_2_gram27_left.bind (run row17503Orientation.signs 4 0x518350a2a081a041)) = box17503_2_gram28_run0 := by decide +kernel

private theorem box17503_2_gram28_run : box17503_2_gram27_left.bind (run row17503Orientation.signs 4 0x518350a2a081a041) = box17503_2_gram28_run0 :=
  box17503_2_gram28_run0_eq

private def box17503_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram28_run0 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram28_left : Option (Grid 11) := box17503_2_gram28_leftRows.map Grid.ofRows
private theorem box17503_2_gram28_left_eq : splitChild? row17503Orientation.signs box17503_2_gram28_run0 0 0 8 10 (-169684363381541) false = box17503_2_gram28_left := by decide +kernel

private def box17503_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram28_run0 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram28_right : Option (Grid 11) := box17503_2_gram28_rightRows.map Grid.ofRows
private theorem box17503_2_gram28_right_eq : splitChild? row17503Orientation.signs box17503_2_gram28_run0 0 0 8 10 (-169684363381541) true = box17503_2_gram28_right := by decide +kernel

private def box17503_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram28_left.bind (run row17503Orientation.signs 8 0x905295a192a190a1a281a25190418231a921a98021802130321021a950a85187927687a5a07397a175a172a175a8a387518791a4a98490847183708387a184a1))).map Grid.toRows)
private def box17503_2_gram29_run0 : Option (Grid 11) := box17503_2_gram29_run0Rows.map Grid.ofRows
private theorem box17503_2_gram29_run0_eq : (box17503_2_gram28_left.bind (run row17503Orientation.signs 8 0x905295a192a190a1a281a25190418231a921a98021802130321021a950a85187927687a5a07397a175a172a175a8a387518791a4a98490847183708387a184a1)) = box17503_2_gram29_run0 := by decide +kernel

private def box17503_2_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram29_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a1a281a25190418231a921a98021802130321021a950a85187927687a5a07397a175a172a175a8a387))).map Grid.toRows)
private def box17503_2_gram29_run8 : Option (Grid 11) := box17503_2_gram29_run8Rows.map Grid.ofRows
private theorem box17503_2_gram29_run8_eq : (box17503_2_gram29_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a1a281a25190418231a921a98021802130321021a950a85187927687a5a07397a175a172a175a8a387)) = box17503_2_gram29_run8 := by decide +kernel

private def box17503_2_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram29_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a1a281a25190418231a921a98021802130321021a950a85187))).map Grid.toRows)
private def box17503_2_gram29_run16 : Option (Grid 11) := box17503_2_gram29_run16Rows.map Grid.ofRows
private theorem box17503_2_gram29_run16_eq : (box17503_2_gram29_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a1a281a25190418231a921a98021802130321021a950a85187)) = box17503_2_gram29_run16 := by decide +kernel

private def box17503_2_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram29_run16.bind (run row17503Orientation.signs 8 0x905295a192a190a1a281a25190418231))).map Grid.toRows)
private def box17503_2_gram29_run24 : Option (Grid 11) := box17503_2_gram29_run24Rows.map Grid.ofRows
private theorem box17503_2_gram29_run24_eq : (box17503_2_gram29_run16.bind (run row17503Orientation.signs 8 0x905295a192a190a1a281a25190418231)) = box17503_2_gram29_run24 := by decide +kernel

private theorem box17503_2_gram29_run : box17503_2_gram28_left.bind (run row17503Orientation.signs 32 0x905295a192a190a1a281a25190418231a921a98021802130321021a950a85187927687a5a07397a175a172a175a8a387518791a4a98490847183708387a184a1) = box17503_2_gram29_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x905295a192a190a1a281a25190418231a921a98021802130321021a950a85187927687a5a07397a175a172a175a8a387518791a4a98490847183708387a184a1 box17503_2_gram29_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x905295a192a190a1a281a25190418231a921a98021802130321021a950a85187927687a5a07397a175a172a175a8a387 box17503_2_gram29_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x905295a192a190a1a281a25190418231a921a98021802130321021a950a85187 box17503_2_gram29_run16_eq (box17503_2_gram29_run24_eq)))

def box17503_2_gram29 : Tree 11 := .close 32 0x905295a192a190a1a281a25190418231a921a98021802130321021a950a85187927687a5a07397a175a172a175a8a387518791a4a98490847183708387a184a1
private theorem box17503_2_gram29_checked : box17503_2_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram29_run (by decide +kernel)

private def box17503_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram28_right.bind (run row17503Orientation.signs 8 0x312032a8a387218782a5a28587a182a1))).map Grid.toRows)
private def box17503_2_gram30_run0 : Option (Grid 11) := box17503_2_gram30_run0Rows.map Grid.ofRows
private theorem box17503_2_gram30_run0_eq : (box17503_2_gram28_right.bind (run row17503Orientation.signs 8 0x312032a8a387218782a5a28587a182a1)) = box17503_2_gram30_run0 := by decide +kernel

private theorem box17503_2_gram30_run : box17503_2_gram28_right.bind (run row17503Orientation.signs 8 0x312032a8a387218782a5a28587a182a1) = box17503_2_gram30_run0 :=
  box17503_2_gram30_run0_eq

def box17503_2_gram30 : Tree 11 := .close 8 0x312032a8a387218782a5a28587a182a1
private theorem box17503_2_gram30_checked : box17503_2_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram30_run (by decide +kernel)

def box17503_2_gram28 : Tree 11 := .split 4 0x518350a2a081a041 8 10 (-169684363381541) box17503_2_gram29 box17503_2_gram30
private theorem box17503_2_gram28_checked : box17503_2_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram28_run box17503_2_gram28_left_eq box17503_2_gram28_right_eq box17503_2_gram29_checked box17503_2_gram30_checked

private def box17503_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram27_right.bind (run row17503Orientation.signs 5 0xa341438184a172a1a041))).map Grid.toRows)
private def box17503_2_gram31_run0 : Option (Grid 11) := box17503_2_gram31_run0Rows.map Grid.ofRows
private theorem box17503_2_gram31_run0_eq : (box17503_2_gram27_right.bind (run row17503Orientation.signs 5 0xa341438184a172a1a041)) = box17503_2_gram31_run0 := by decide +kernel

private theorem box17503_2_gram31_run : box17503_2_gram27_right.bind (run row17503Orientation.signs 5 0xa341438184a172a1a041) = box17503_2_gram31_run0 :=
  box17503_2_gram31_run0_eq

private def box17503_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram31_run0 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram31_left : Option (Grid 11) := box17503_2_gram31_leftRows.map Grid.ofRows
private theorem box17503_2_gram31_left_eq : splitChild? row17503Orientation.signs box17503_2_gram31_run0 0 0 8 10 (-169684363381541) false = box17503_2_gram31_left := by decide +kernel

private def box17503_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram31_run0 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram31_right : Option (Grid 11) := box17503_2_gram31_rightRows.map Grid.ofRows
private theorem box17503_2_gram31_right_eq : splitChild? row17503Orientation.signs box17503_2_gram31_run0 0 0 8 10 (-169684363381541) true = box17503_2_gram31_right := by decide +kernel

private def box17503_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram31_left.bind (run row17503Orientation.signs 5 0x9052927697a1a98484a1))).map Grid.toRows)
private def box17503_2_gram32_run0 : Option (Grid 11) := box17503_2_gram32_run0Rows.map Grid.ofRows
private theorem box17503_2_gram32_run0_eq : (box17503_2_gram31_left.bind (run row17503Orientation.signs 5 0x9052927697a1a98484a1)) = box17503_2_gram32_run0 := by decide +kernel

private theorem box17503_2_gram32_run : box17503_2_gram31_left.bind (run row17503Orientation.signs 5 0x9052927697a1a98484a1) = box17503_2_gram32_run0 :=
  box17503_2_gram32_run0_eq

private def box17503_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram32_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram32_left : Option (Grid 11) := box17503_2_gram32_leftRows.map Grid.ofRows
private theorem box17503_2_gram32_left_eq : splitChild? row17503Orientation.signs box17503_2_gram32_run0 0 0 1 8 (120579426961502) false = box17503_2_gram32_left := by decide +kernel

private def box17503_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram32_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram32_right : Option (Grid 11) := box17503_2_gram32_rightRows.map Grid.ofRows
private theorem box17503_2_gram32_right_eq : splitChild? row17503Orientation.signs box17503_2_gram32_run0 0 0 1 8 (120579426961502) true = box17503_2_gram32_right := by decide +kernel

private def box17503_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram32_left.bind (run row17503Orientation.signs 8 0x92a1a2818271218082709276a984708397a187a184a1a9818031))).map Grid.toRows)
private def box17503_2_gram33_run0 : Option (Grid 11) := box17503_2_gram33_run0Rows.map Grid.ofRows
private theorem box17503_2_gram33_run0_eq : (box17503_2_gram32_left.bind (run row17503Orientation.signs 8 0x92a1a2818271218082709276a984708397a187a184a1a9818031)) = box17503_2_gram33_run0 := by decide +kernel

private def box17503_2_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram33_run0.bind (run row17503Orientation.signs 5 0x92a1a281827121808270))).map Grid.toRows)
private def box17503_2_gram33_run8 : Option (Grid 11) := box17503_2_gram33_run8Rows.map Grid.ofRows
private theorem box17503_2_gram33_run8_eq : (box17503_2_gram33_run0.bind (run row17503Orientation.signs 5 0x92a1a281827121808270)) = box17503_2_gram33_run8 := by decide +kernel

private theorem box17503_2_gram33_run : box17503_2_gram32_left.bind (run row17503Orientation.signs 13 0x92a1a2818271218082709276a984708397a187a184a1a9818031) = box17503_2_gram33_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x92a1a2818271218082709276a984708397a187a184a1a9818031 box17503_2_gram33_run0_eq (box17503_2_gram33_run8_eq)

def box17503_2_gram33 : Tree 11 := .close 13 0x92a1a2818271218082709276a984708397a187a184a1a9818031
private theorem box17503_2_gram33_checked : box17503_2_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram33_run (by decide +kernel)

private def box17503_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram32_right.bind (run row17503Orientation.signs 8 0xa852a291823121802130321021a9927697a1a980918490839381a0818031))).map Grid.toRows)
private def box17503_2_gram34_run0 : Option (Grid 11) := box17503_2_gram34_run0Rows.map Grid.ofRows
private theorem box17503_2_gram34_run0_eq : (box17503_2_gram32_right.bind (run row17503Orientation.signs 8 0xa852a291823121802130321021a9927697a1a980918490839381a0818031)) = box17503_2_gram34_run0 := by decide +kernel

private def box17503_2_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram34_run0.bind (run row17503Orientation.signs 7 0xa852a291823121802130321021a9))).map Grid.toRows)
private def box17503_2_gram34_run8 : Option (Grid 11) := box17503_2_gram34_run8Rows.map Grid.ofRows
private theorem box17503_2_gram34_run8_eq : (box17503_2_gram34_run0.bind (run row17503Orientation.signs 7 0xa852a291823121802130321021a9)) = box17503_2_gram34_run8 := by decide +kernel

private theorem box17503_2_gram34_run : box17503_2_gram32_right.bind (run row17503Orientation.signs 15 0xa852a291823121802130321021a9927697a1a980918490839381a0818031) = box17503_2_gram34_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa852a291823121802130321021a9927697a1a980918490839381a0818031 box17503_2_gram34_run0_eq (box17503_2_gram34_run8_eq)

def box17503_2_gram34 : Tree 11 := .close 15 0xa852a291823121802130321021a9927697a1a980918490839381a0818031
private theorem box17503_2_gram34_checked : box17503_2_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram34_run (by decide +kernel)

def box17503_2_gram32 : Tree 11 := .split 5 0x9052927697a1a98484a1 1 8 (120579426961502) box17503_2_gram33 box17503_2_gram34
private theorem box17503_2_gram32_checked : box17503_2_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram32_run box17503_2_gram32_left_eq box17503_2_gram32_right_eq box17503_2_gram33_checked box17503_2_gram34_checked

private def box17503_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram31_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_2_gram35_run0 : Option (Grid 11) := box17503_2_gram35_run0Rows.map Grid.ofRows
private theorem box17503_2_gram35_run0_eq : (box17503_2_gram31_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_2_gram35_run0 := by decide +kernel

private theorem box17503_2_gram35_run : box17503_2_gram31_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_2_gram35_run0 :=
  box17503_2_gram35_run0_eq

private def box17503_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram35_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram35_left : Option (Grid 11) := box17503_2_gram35_leftRows.map Grid.ofRows
private theorem box17503_2_gram35_left_eq : splitChild? row17503Orientation.signs box17503_2_gram35_run0 0 0 1 8 (120579426961502) false = box17503_2_gram35_left := by decide +kernel

private def box17503_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram35_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram35_right : Option (Grid 11) := box17503_2_gram35_rightRows.map Grid.ofRows
private theorem box17503_2_gram35_right_eq : splitChild? row17503Orientation.signs box17503_2_gram35_run0 0 0 1 8 (120579426961502) true = box17503_2_gram35_right := by decide +kernel

private def box17503_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram35_left.bind (run row17503Orientation.signs 8 0xa2102187a087a28571837083a07387a182a1a3818731))).map Grid.toRows)
private def box17503_2_gram36_run0 : Option (Grid 11) := box17503_2_gram36_run0Rows.map Grid.ofRows
private theorem box17503_2_gram36_run0_eq : (box17503_2_gram35_left.bind (run row17503Orientation.signs 8 0xa2102187a087a28571837083a07387a182a1a3818731)) = box17503_2_gram36_run0 := by decide +kernel

private def box17503_2_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram36_run0.bind (run row17503Orientation.signs 3 0xa2102187a087))).map Grid.toRows)
private def box17503_2_gram36_run8 : Option (Grid 11) := box17503_2_gram36_run8Rows.map Grid.ofRows
private theorem box17503_2_gram36_run8_eq : (box17503_2_gram36_run0.bind (run row17503Orientation.signs 3 0xa2102187a087)) = box17503_2_gram36_run8 := by decide +kernel

private theorem box17503_2_gram36_run : box17503_2_gram35_left.bind (run row17503Orientation.signs 11 0xa2102187a087a28571837083a07387a182a1a3818731) = box17503_2_gram36_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa2102187a087a28571837083a07387a182a1a3818731 box17503_2_gram36_run0_eq (box17503_2_gram36_run8_eq)

def box17503_2_gram36 : Tree 11 := .close 11 0xa2102187a087a28571837083a07387a182a1a3818731
private theorem box17503_2_gram36_checked : box17503_2_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram36_run (by decide +kernel)

private def box17503_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram35_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a19781a251a980215050a85187a07387a175a170a1708175a851a8918487a3518350a2a381a0818031))).map Grid.toRows)
private def box17503_2_gram37_run0 : Option (Grid 11) := box17503_2_gram37_run0Rows.map Grid.ofRows
private theorem box17503_2_gram37_run0_eq : (box17503_2_gram35_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a19781a251a980215050a85187a07387a175a170a1708175a851a8918487a3518350a2a381a0818031)) = box17503_2_gram37_run0 := by decide +kernel

private def box17503_2_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram37_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a19781a251a980215050a85187a07387a175a170a1708175a8))).map Grid.toRows)
private def box17503_2_gram37_run8 : Option (Grid 11) := box17503_2_gram37_run8Rows.map Grid.ofRows
private theorem box17503_2_gram37_run8_eq : (box17503_2_gram37_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a19781a251a980215050a85187a07387a175a170a1708175a8)) = box17503_2_gram37_run8 := by decide +kernel

private def box17503_2_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram37_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a19781a251a9802150))).map Grid.toRows)
private def box17503_2_gram37_run16 : Option (Grid 11) := box17503_2_gram37_run16Rows.map Grid.ofRows
private theorem box17503_2_gram37_run16_eq : (box17503_2_gram37_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a19781a251a9802150)) = box17503_2_gram37_run16 := by decide +kernel

private def box17503_2_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram37_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_2_gram37_run24 : Option (Grid 11) := box17503_2_gram37_run24Rows.map Grid.ofRows
private theorem box17503_2_gram37_run24_eq : (box17503_2_gram37_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_2_gram37_run24 := by decide +kernel

private theorem box17503_2_gram37_run : box17503_2_gram35_right.bind (run row17503Orientation.signs 25 0x21a77296a28592a182a19781a251a980215050a85187a07387a175a170a1708175a851a8918487a3518350a2a381a0818031) = box17503_2_gram37_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a77296a28592a182a19781a251a980215050a85187a07387a175a170a1708175a851a8918487a3518350a2a381a0818031 box17503_2_gram37_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a182a19781a251a980215050a85187a07387a175a170a1708175a8 box17503_2_gram37_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a182a19781a251a9802150 box17503_2_gram37_run16_eq (box17503_2_gram37_run24_eq)))

def box17503_2_gram37 : Tree 11 := .close 25 0x21a77296a28592a182a19781a251a980215050a85187a07387a175a170a1708175a851a8918487a3518350a2a381a0818031
private theorem box17503_2_gram37_checked : box17503_2_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram37_run (by decide +kernel)

def box17503_2_gram35 : Tree 11 := .split 1 0x53a8 1 8 (120579426961502) box17503_2_gram36 box17503_2_gram37
private theorem box17503_2_gram35_checked : box17503_2_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram31_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram35_run box17503_2_gram35_left_eq box17503_2_gram35_right_eq box17503_2_gram36_checked box17503_2_gram37_checked

def box17503_2_gram31 : Tree 11 := .split 5 0xa341438184a172a1a041 8 10 (-169684363381541) box17503_2_gram32 box17503_2_gram35
private theorem box17503_2_gram31_checked : box17503_2_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram31_run box17503_2_gram31_left_eq box17503_2_gram31_right_eq box17503_2_gram32_checked box17503_2_gram35_checked

def box17503_2_gram27 : Tree 11 := .split 2 0x40818031 1 10 (14746568900760) box17503_2_gram28 box17503_2_gram31
private theorem box17503_2_gram27_checked : box17503_2_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram27_run box17503_2_gram27_left_eq box17503_2_gram27_right_eq box17503_2_gram28_checked box17503_2_gram31_checked

private def box17503_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram26_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_2_gram38_run0 : Option (Grid 11) := box17503_2_gram38_run0Rows.map Grid.ofRows
private theorem box17503_2_gram38_run0_eq : (box17503_2_gram26_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_2_gram38_run0 := by decide +kernel

private theorem box17503_2_gram38_run : box17503_2_gram26_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_2_gram38_run0 :=
  box17503_2_gram38_run0_eq

private def box17503_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram38_run0 0 0 1 10 (14746568900760) false).map Grid.toRows)
private def box17503_2_gram38_left : Option (Grid 11) := box17503_2_gram38_leftRows.map Grid.ofRows
private theorem box17503_2_gram38_left_eq : splitChild? row17503Orientation.signs box17503_2_gram38_run0 0 0 1 10 (14746568900760) false = box17503_2_gram38_left := by decide +kernel

private def box17503_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram38_run0 0 0 1 10 (14746568900760) true).map Grid.toRows)
private def box17503_2_gram38_right : Option (Grid 11) := box17503_2_gram38_rightRows.map Grid.ofRows
private theorem box17503_2_gram38_right_eq : splitChild? row17503Orientation.signs box17503_2_gram38_run0 0 0 1 10 (14746568900760) true = box17503_2_gram38_right := by decide +kernel

private def box17503_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram38_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_2_gram39_run0 : Option (Grid 11) := box17503_2_gram39_run0Rows.map Grid.ofRows
private theorem box17503_2_gram39_run0_eq : (box17503_2_gram38_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_2_gram39_run0 := by decide +kernel

private theorem box17503_2_gram39_run : box17503_2_gram38_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_2_gram39_run0 :=
  box17503_2_gram39_run0_eq

private def box17503_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram39_run0 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram39_left : Option (Grid 11) := box17503_2_gram39_leftRows.map Grid.ofRows
private theorem box17503_2_gram39_left_eq : splitChild? row17503Orientation.signs box17503_2_gram39_run0 0 0 8 10 (-169684363381541) false = box17503_2_gram39_left := by decide +kernel

private def box17503_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram39_run0 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram39_right : Option (Grid 11) := box17503_2_gram39_rightRows.map Grid.ofRows
private theorem box17503_2_gram39_right_eq : splitChild? row17503Orientation.signs box17503_2_gram39_run0 0 0 8 10 (-169684363381541) true = box17503_2_gram39_right := by decide +kernel

private def box17503_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram39_left.bind (run row17503Orientation.signs 8 0x72a172312130321021a99276a28572a182312130321021a9927697a1a98484a1))).map Grid.toRows)
private def box17503_2_gram40_run0 : Option (Grid 11) := box17503_2_gram40_run0Rows.map Grid.ofRows
private theorem box17503_2_gram40_run0_eq : (box17503_2_gram39_left.bind (run row17503Orientation.signs 8 0x72a172312130321021a99276a28572a182312130321021a9927697a1a98484a1)) = box17503_2_gram40_run0 := by decide +kernel

private def box17503_2_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram40_run0.bind (run row17503Orientation.signs 8 0x72a172312130321021a99276a28572a1))).map Grid.toRows)
private def box17503_2_gram40_run8 : Option (Grid 11) := box17503_2_gram40_run8Rows.map Grid.ofRows
private theorem box17503_2_gram40_run8_eq : (box17503_2_gram40_run0.bind (run row17503Orientation.signs 8 0x72a172312130321021a99276a28572a1)) = box17503_2_gram40_run8 := by decide +kernel

private theorem box17503_2_gram40_run : box17503_2_gram39_left.bind (run row17503Orientation.signs 16 0x72a172312130321021a99276a28572a182312130321021a9927697a1a98484a1) = box17503_2_gram40_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x72a172312130321021a99276a28572a182312130321021a9927697a1a98484a1 box17503_2_gram40_run0_eq (box17503_2_gram40_run8_eq)

def box17503_2_gram40 : Tree 11 := .close 16 0x72a172312130321021a99276a28572a182312130321021a9927697a1a98484a1
private theorem box17503_2_gram40_checked : box17503_2_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram40_run (by decide +kernel)

private def box17503_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram39_right.bind (run row17503Orientation.signs 8 0x75a1a341a04140315183438175a853a884a1))).map Grid.toRows)
private def box17503_2_gram41_run0 : Option (Grid 11) := box17503_2_gram41_run0Rows.map Grid.ofRows
private theorem box17503_2_gram41_run0_eq : (box17503_2_gram39_right.bind (run row17503Orientation.signs 8 0x75a1a341a04140315183438175a853a884a1)) = box17503_2_gram41_run0 := by decide +kernel

private def box17503_2_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram41_run0.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_2_gram41_run8 : Option (Grid 11) := box17503_2_gram41_run8Rows.map Grid.ofRows
private theorem box17503_2_gram41_run8_eq : (box17503_2_gram41_run0.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_2_gram41_run8 := by decide +kernel

private theorem box17503_2_gram41_run : box17503_2_gram39_right.bind (run row17503Orientation.signs 9 0x75a1a341a04140315183438175a853a884a1) = box17503_2_gram41_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a1a341a04140315183438175a853a884a1 box17503_2_gram41_run0_eq (box17503_2_gram41_run8_eq)

private def box17503_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram41_run8 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram41_left : Option (Grid 11) := box17503_2_gram41_leftRows.map Grid.ofRows
private theorem box17503_2_gram41_left_eq : splitChild? row17503Orientation.signs box17503_2_gram41_run8 0 0 1 8 (170531361739392) false = box17503_2_gram41_left := by decide +kernel

private def box17503_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram41_run8 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram41_right : Option (Grid 11) := box17503_2_gram41_rightRows.map Grid.ofRows
private theorem box17503_2_gram41_right_eq : splitChild? row17503Orientation.signs box17503_2_gram41_run8 0 0 1 8 (170531361739392) true = box17503_2_gram41_right := by decide +kernel

private def box17503_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram41_left.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a08787a5a2857083a07387a175a182a17081a25151a85187a984918487a3518384a1a3818031))).map Grid.toRows)
private def box17503_2_gram42_run0 : Option (Grid 11) := box17503_2_gram42_run0Rows.map Grid.ofRows
private theorem box17503_2_gram42_run0_eq : (box17503_2_gram41_left.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a08787a5a2857083a07387a175a182a17081a25151a85187a984918487a3518384a1a3818031)) = box17503_2_gram42_run0 := by decide +kernel

private def box17503_2_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram42_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a08787a5a2857083a07387a175a182a17081a25151a8))).map Grid.toRows)
private def box17503_2_gram42_run8 : Option (Grid 11) := box17503_2_gram42_run8Rows.map Grid.ofRows
private theorem box17503_2_gram42_run8_eq : (box17503_2_gram42_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a08787a5a2857083a07387a175a182a17081a25151a8)) = box17503_2_gram42_run8 := by decide +kernel

private def box17503_2_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram42_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a08787a5a285))).map Grid.toRows)
private def box17503_2_gram42_run16 : Option (Grid 11) := box17503_2_gram42_run16Rows.map Grid.ofRows
private theorem box17503_2_gram42_run16_eq : (box17503_2_gram42_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a08787a5a285)) = box17503_2_gram42_run16 := by decide +kernel

private def box17503_2_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram42_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_2_gram42_run24 : Option (Grid 11) := box17503_2_gram42_run24Rows.map Grid.ofRows
private theorem box17503_2_gram42_run24_eq : (box17503_2_gram42_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_2_gram42_run24 := by decide +kernel

private theorem box17503_2_gram42_run : box17503_2_gram41_left.bind (run row17503Orientation.signs 25 0x9276976292a172a1978121a0a08787a5a2857083a07387a175a182a17081a25151a85187a984918487a3518384a1a3818031) = box17503_2_gram42_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9276976292a172a1978121a0a08787a5a2857083a07387a175a182a17081a25151a85187a984918487a3518384a1a3818031 box17503_2_gram42_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9276976292a172a1978121a0a08787a5a2857083a07387a175a182a17081a25151a8 box17503_2_gram42_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9276976292a172a1978121a0a08787a5a285 box17503_2_gram42_run16_eq (box17503_2_gram42_run24_eq)))

def box17503_2_gram42 : Tree 11 := .close 25 0x9276976292a172a1978121a0a08787a5a2857083a07387a175a182a17081a25151a85187a984918487a3518384a1a3818031
private theorem box17503_2_gram42_checked : box17503_2_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram41_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram42_run (by decide +kernel)

private def box17503_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram41_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a190a140a1a25121a0a31051a8a07397a170a1a04190414031512050a8a9849184a07384a170a1a3814381a08184318031))).map Grid.toRows)
private def box17503_2_gram43_run0 : Option (Grid 11) := box17503_2_gram43_run0Rows.map Grid.ofRows
private theorem box17503_2_gram43_run0_eq : (box17503_2_gram41_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a190a140a1a25121a0a31051a8a07397a170a1a04190414031512050a8a9849184a07384a170a1a3814381a08184318031)) = box17503_2_gram43_run0 := by decide +kernel

private def box17503_2_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram43_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a190a140a1a25121a0a31051a8a07397a170a1a04190414031512050a8a9849184))).map Grid.toRows)
private def box17503_2_gram43_run8 : Option (Grid 11) := box17503_2_gram43_run8Rows.map Grid.ofRows
private theorem box17503_2_gram43_run8_eq : (box17503_2_gram43_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a190a140a1a25121a0a31051a8a07397a170a1a04190414031512050a8a9849184)) = box17503_2_gram43_run8 := by decide +kernel

private def box17503_2_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram43_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a190a140a1a25121a0a31051a8a07397a1))).map Grid.toRows)
private def box17503_2_gram43_run16 : Option (Grid 11) := box17503_2_gram43_run16Rows.map Grid.ofRows
private theorem box17503_2_gram43_run16_eq : (box17503_2_gram43_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a190a140a1a25121a0a31051a8a07397a1)) = box17503_2_gram43_run16 := by decide +kernel

private def box17503_2_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram43_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a1))).map Grid.toRows)
private def box17503_2_gram43_run24 : Option (Grid 11) := box17503_2_gram43_run24Rows.map Grid.ofRows
private theorem box17503_2_gram43_run24_eq : (box17503_2_gram43_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a1)) = box17503_2_gram43_run24 := by decide +kernel

private def box17503_2_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram43_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121305120321021a950a8))).map Grid.toRows)
private def box17503_2_gram43_run32 : Option (Grid 11) := box17503_2_gram43_run32Rows.map Grid.ofRows
private theorem box17503_2_gram43_run32_eq : (box17503_2_gram43_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121305120321021a950a8)) = box17503_2_gram43_run32 := by decide +kernel

private def box17503_2_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram43_run32.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_2_gram43_run40 : Option (Grid 11) := box17503_2_gram43_run40Rows.map Grid.ofRows
private theorem box17503_2_gram43_run40_eq : (box17503_2_gram43_run32.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_2_gram43_run40 := by decide +kernel

private theorem box17503_2_gram43_run : box17503_2_gram41_right.bind (run row17503Orientation.signs 42 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a190a140a1a25121a0a31051a8a07397a170a1a04190414031512050a8a9849184a07384a170a1a3814381a08184318031) = box17503_2_gram43_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a190a140a1a25121a0a31051a8a07397a170a1a04190414031512050a8a9849184a07384a170a1a3814381a08184318031 box17503_2_gram43_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a190a140a1a25121a0a31051a8a07397a170a1a04190414031512050a8a9849184 box17503_2_gram43_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a190a140a1a25121a0a31051a8a07397a1 box17503_2_gram43_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a1 box17503_2_gram43_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a192a1a251a92121305120321021a950a8 box17503_2_gram43_run32_eq (box17503_2_gram43_run40_eq)))))

def box17503_2_gram43 : Tree 11 := .close 42 0x905295a192a1a251a92121305120321021a950a851879276908487a3a07350a275a172a190a140a1a25121a0a31051a8a07397a170a1a04190414031512050a8a9849184a07384a170a1a3814381a08184318031
private theorem box17503_2_gram43_checked : box17503_2_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram43_run (by decide +kernel)

def box17503_2_gram41 : Tree 11 := .split 9 0x75a1a341a04140315183438175a853a884a1 1 8 (170531361739392) box17503_2_gram42 box17503_2_gram43
private theorem box17503_2_gram41_checked : box17503_2_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram39_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram41_run box17503_2_gram41_left_eq box17503_2_gram41_right_eq box17503_2_gram42_checked box17503_2_gram43_checked

def box17503_2_gram39 : Tree 11 := .split 1 0x72a1 8 10 (-169684363381541) box17503_2_gram40 box17503_2_gram41
private theorem box17503_2_gram39_checked : box17503_2_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram39_run box17503_2_gram39_left_eq box17503_2_gram39_right_eq box17503_2_gram40_checked box17503_2_gram41_checked

private def box17503_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram38_right.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_2_gram44_run0 : Option (Grid 11) := box17503_2_gram44_run0Rows.map Grid.ofRows
private theorem box17503_2_gram44_run0_eq : (box17503_2_gram38_right.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_2_gram44_run0 := by decide +kernel

private theorem box17503_2_gram44_run : box17503_2_gram38_right.bind (run row17503Orientation.signs 1 0x72a1) = box17503_2_gram44_run0 :=
  box17503_2_gram44_run0_eq

private def box17503_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram44_run0 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram44_left : Option (Grid 11) := box17503_2_gram44_leftRows.map Grid.ofRows
private theorem box17503_2_gram44_left_eq : splitChild? row17503Orientation.signs box17503_2_gram44_run0 0 0 8 10 (-169684363381541) false = box17503_2_gram44_left := by decide +kernel

private def box17503_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram44_run0 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram44_right : Option (Grid 11) := box17503_2_gram44_rightRows.map Grid.ofRows
private theorem box17503_2_gram44_right_eq : splitChild? row17503Orientation.signs box17503_2_gram44_run0 0 0 8 10 (-169684363381541) true = box17503_2_gram44_right := by decide +kernel

private def box17503_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram44_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1))).map Grid.toRows)
private def box17503_2_gram45_run0 : Option (Grid 11) := box17503_2_gram45_run0Rows.map Grid.ofRows
private theorem box17503_2_gram45_run0_eq : (box17503_2_gram44_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1)) = box17503_2_gram45_run0 := by decide +kernel

private theorem box17503_2_gram45_run : box17503_2_gram44_left.bind (run row17503Orientation.signs 5 0xa04140314381918484a1) = box17503_2_gram45_run0 :=
  box17503_2_gram45_run0_eq

private def box17503_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram45_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram45_left : Option (Grid 11) := box17503_2_gram45_leftRows.map Grid.ofRows
private theorem box17503_2_gram45_left_eq : splitChild? row17503Orientation.signs box17503_2_gram45_run0 0 0 1 8 (170531361739392) false = box17503_2_gram45_left := by decide +kernel

private def box17503_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram45_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram45_right : Option (Grid 11) := box17503_2_gram45_rightRows.map Grid.ofRows
private theorem box17503_2_gram45_right_eq : splitChild? row17503Orientation.signs box17503_2_gram45_run0 0 0 1 8 (170531361739392) true = box17503_2_gram45_right := by decide +kernel

private def box17503_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram45_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28572a182312130321021a99276a98497a184a1a9818031))).map Grid.toRows)
private def box17503_2_gram46_run0 : Option (Grid 11) := box17503_2_gram46_run0Rows.map Grid.ofRows
private theorem box17503_2_gram46_run0_eq : (box17503_2_gram45_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28572a182312130321021a99276a98497a184a1a9818031)) = box17503_2_gram46_run0 := by decide +kernel

private def box17503_2_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram46_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28572a182312130))).map Grid.toRows)
private def box17503_2_gram46_run8 : Option (Grid 11) := box17503_2_gram46_run8Rows.map Grid.ofRows
private theorem box17503_2_gram46_run8_eq : (box17503_2_gram46_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927682a5a28572a182312130)) = box17503_2_gram46_run8 := by decide +kernel

private def box17503_2_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram46_run8.bind (run row17503Orientation.signs 3 0x218021308210))).map Grid.toRows)
private def box17503_2_gram46_run16 : Option (Grid 11) := box17503_2_gram46_run16Rows.map Grid.ofRows
private theorem box17503_2_gram46_run16_eq : (box17503_2_gram46_run8.bind (run row17503Orientation.signs 3 0x218021308210)) = box17503_2_gram46_run16 := by decide +kernel

private theorem box17503_2_gram46_run : box17503_2_gram45_left.bind (run row17503Orientation.signs 19 0x218021308210321021a9927682a5a28572a182312130321021a99276a98497a184a1a9818031) = box17503_2_gram46_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x218021308210321021a9927682a5a28572a182312130321021a99276a98497a184a1a9818031 box17503_2_gram46_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x218021308210321021a9927682a5a28572a182312130 box17503_2_gram46_run8_eq (box17503_2_gram46_run16_eq))

def box17503_2_gram46 : Tree 11 := .close 19 0x218021308210321021a9927682a5a28572a182312130321021a99276a98497a184a1a9818031
private theorem box17503_2_gram46_checked : box17503_2_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram46_run (by decide +kernel)

private def box17503_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram45_right.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a98497a184a1a981a08184318031))).map Grid.toRows)
private def box17503_2_gram47_run0 : Option (Grid 11) := box17503_2_gram47_run0Rows.map Grid.ofRows
private theorem box17503_2_gram47_run0_eq : (box17503_2_gram45_right.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a98497a184a1a981a08184318031)) = box17503_2_gram47_run0 := by decide +kernel

private def box17503_2_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram47_run0.bind (run row17503Orientation.signs 4 0x8051512021a950a8))).map Grid.toRows)
private def box17503_2_gram47_run8 : Option (Grid 11) := box17503_2_gram47_run8Rows.map Grid.ofRows
private theorem box17503_2_gram47_run8_eq : (box17503_2_gram47_run0.bind (run row17503Orientation.signs 4 0x8051512021a950a8)) = box17503_2_gram47_run8 := by decide +kernel

private theorem box17503_2_gram47_run : box17503_2_gram45_right.bind (run row17503Orientation.signs 12 0x8051512021a950a89276a98497a184a1a981a08184318031) = box17503_2_gram47_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8051512021a950a89276a98497a184a1a981a08184318031 box17503_2_gram47_run0_eq (box17503_2_gram47_run8_eq)

def box17503_2_gram47 : Tree 11 := .close 12 0x8051512021a950a89276a98497a184a1a981a08184318031
private theorem box17503_2_gram47_checked : box17503_2_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram47_run (by decide +kernel)

def box17503_2_gram45 : Tree 11 := .split 5 0xa04140314381918484a1 1 8 (170531361739392) box17503_2_gram46 box17503_2_gram47
private theorem box17503_2_gram45_checked : box17503_2_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram44_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram45_run box17503_2_gram45_left_eq box17503_2_gram45_right_eq box17503_2_gram46_checked box17503_2_gram47_checked

private def box17503_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram44_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_2_gram48_run0 : Option (Grid 11) := box17503_2_gram48_run0Rows.map Grid.ofRows
private theorem box17503_2_gram48_run0_eq : (box17503_2_gram44_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_2_gram48_run0 := by decide +kernel

private theorem box17503_2_gram48_run : box17503_2_gram44_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_2_gram48_run0 :=
  box17503_2_gram48_run0_eq

private def box17503_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram48_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram48_left : Option (Grid 11) := box17503_2_gram48_leftRows.map Grid.ofRows
private theorem box17503_2_gram48_left_eq : splitChild? row17503Orientation.signs box17503_2_gram48_run0 0 0 1 8 (170531361739392) false = box17503_2_gram48_left := by decide +kernel

private def box17503_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram48_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram48_right : Option (Grid 11) := box17503_2_gram48_rightRows.map Grid.ofRows
private theorem box17503_2_gram48_right_eq : splitChild? row17503Orientation.signs box17503_2_gram48_run0 0 0 1 8 (170531361739392) true = box17503_2_gram48_right := by decide +kernel

private def box17503_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram48_left.bind (run row17503Orientation.signs 6 0x518353a887a3a381a3414381))).map Grid.toRows)
private def box17503_2_gram49_run0 : Option (Grid 11) := box17503_2_gram49_run0Rows.map Grid.ofRows
private theorem box17503_2_gram49_run0_eq : (box17503_2_gram48_left.bind (run row17503Orientation.signs 6 0x518353a887a3a381a3414381)) = box17503_2_gram49_run0 := by decide +kernel

private theorem box17503_2_gram49_run : box17503_2_gram48_left.bind (run row17503Orientation.signs 6 0x518353a887a3a381a3414381) = box17503_2_gram49_run0 :=
  box17503_2_gram49_run0_eq

private def box17503_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram49_run0 0 0 1 10 (27658051774158) false).map Grid.toRows)
private def box17503_2_gram49_left : Option (Grid 11) := box17503_2_gram49_leftRows.map Grid.ofRows
private theorem box17503_2_gram49_left_eq : splitChild? row17503Orientation.signs box17503_2_gram49_run0 0 0 1 10 (27658051774158) false = box17503_2_gram49_left := by decide +kernel

private def box17503_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram49_run0 0 0 1 10 (27658051774158) true).map Grid.toRows)
private def box17503_2_gram49_right : Option (Grid 11) := box17503_2_gram49_rightRows.map Grid.ofRows
private theorem box17503_2_gram49_right_eq : splitChild? row17503Orientation.signs box17503_2_gram49_run0 0 0 1 10 (27658051774158) true = box17503_2_gram49_right := by decide +kernel

private def box17503_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram49_left.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a172a19781a25151879184708387a175a184a1a981a381))).map Grid.toRows)
private def box17503_2_gram50_run0 : Option (Grid 11) := box17503_2_gram50_run0Rows.map Grid.ofRows
private theorem box17503_2_gram50_run0_eq : (box17503_2_gram49_left.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a172a19781a25151879184708387a175a184a1a981a381)) = box17503_2_gram50_run0 := by decide +kernel

private def box17503_2_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram50_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a172a19781a251))).map Grid.toRows)
private def box17503_2_gram50_run8 : Option (Grid 11) := box17503_2_gram50_run8Rows.map Grid.ofRows
private theorem box17503_2_gram50_run8_eq : (box17503_2_gram50_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a07397a172a19781a251)) = box17503_2_gram50_run8 := by decide +kernel

private theorem box17503_2_gram50_run : box17503_2_gram49_left.bind (run row17503Orientation.signs 16 0xa21021a99276a07397a172a19781a25151879184708387a175a184a1a981a381) = box17503_2_gram50_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a07397a172a19781a25151879184708387a175a184a1a981a381 box17503_2_gram50_run0_eq (box17503_2_gram50_run8_eq)

def box17503_2_gram50 : Tree 11 := .close 16 0xa21021a99276a07397a172a19781a25151879184708387a175a184a1a981a381
private theorem box17503_2_gram50_checked : box17503_2_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram49_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram50_run (by decide +kernel)

private def box17503_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram49_right.bind (run row17503Orientation.signs 8 0x312021a99276a97497a174a172a197817481a251518787a587a175a151a8918487a384a1a981a381))).map Grid.toRows)
private def box17503_2_gram51_run0 : Option (Grid 11) := box17503_2_gram51_run0Rows.map Grid.ofRows
private theorem box17503_2_gram51_run0_eq : (box17503_2_gram49_right.bind (run row17503Orientation.signs 8 0x312021a99276a97497a174a172a197817481a251518787a587a175a151a8918487a384a1a981a381)) = box17503_2_gram51_run0 := by decide +kernel

private def box17503_2_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram51_run0.bind (run row17503Orientation.signs 8 0x312021a99276a97497a174a172a197817481a251518787a5))).map Grid.toRows)
private def box17503_2_gram51_run8 : Option (Grid 11) := box17503_2_gram51_run8Rows.map Grid.ofRows
private theorem box17503_2_gram51_run8_eq : (box17503_2_gram51_run0.bind (run row17503Orientation.signs 8 0x312021a99276a97497a174a172a197817481a251518787a5)) = box17503_2_gram51_run8 := by decide +kernel

private def box17503_2_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram51_run8.bind (run row17503Orientation.signs 4 0x312021a99276a974))).map Grid.toRows)
private def box17503_2_gram51_run16 : Option (Grid 11) := box17503_2_gram51_run16Rows.map Grid.ofRows
private theorem box17503_2_gram51_run16_eq : (box17503_2_gram51_run8.bind (run row17503Orientation.signs 4 0x312021a99276a974)) = box17503_2_gram51_run16 := by decide +kernel

private theorem box17503_2_gram51_run : box17503_2_gram49_right.bind (run row17503Orientation.signs 20 0x312021a99276a97497a174a172a197817481a251518787a587a175a151a8918487a384a1a981a381) = box17503_2_gram51_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312021a99276a97497a174a172a197817481a251518787a587a175a151a8918487a384a1a981a381 box17503_2_gram51_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a99276a97497a174a172a197817481a251518787a5 box17503_2_gram51_run8_eq (box17503_2_gram51_run16_eq))

def box17503_2_gram51 : Tree 11 := .close 20 0x312021a99276a97497a174a172a197817481a251518787a587a175a151a8918487a384a1a981a381
private theorem box17503_2_gram51_checked : box17503_2_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram51_run (by decide +kernel)

def box17503_2_gram49 : Tree 11 := .split 6 0x518353a887a3a381a3414381 1 10 (27658051774158) box17503_2_gram50 box17503_2_gram51
private theorem box17503_2_gram49_checked : box17503_2_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram48_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram49_run box17503_2_gram49_left_eq box17503_2_gram49_right_eq box17503_2_gram50_checked box17503_2_gram51_checked

private def box17503_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram48_right.bind (run row17503Orientation.signs 8 0xa04140314381a984918484a1a08184318031))).map Grid.toRows)
private def box17503_2_gram52_run0 : Option (Grid 11) := box17503_2_gram52_run0Rows.map Grid.ofRows
private theorem box17503_2_gram52_run0_eq : (box17503_2_gram48_right.bind (run row17503Orientation.signs 8 0xa04140314381a984918484a1a08184318031)) = box17503_2_gram52_run0 := by decide +kernel

private def box17503_2_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram52_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_2_gram52_run8 : Option (Grid 11) := box17503_2_gram52_run8Rows.map Grid.ofRows
private theorem box17503_2_gram52_run8_eq : (box17503_2_gram52_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram52_run8 := by decide +kernel

private theorem box17503_2_gram52_run : box17503_2_gram48_right.bind (run row17503Orientation.signs 9 0xa04140314381a984918484a1a08184318031) = box17503_2_gram52_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa04140314381a984918484a1a08184318031 box17503_2_gram52_run0_eq (box17503_2_gram52_run8_eq)

private def box17503_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram52_run8 0 0 1 10 (27658051774158) false).map Grid.toRows)
private def box17503_2_gram52_left : Option (Grid 11) := box17503_2_gram52_leftRows.map Grid.ofRows
private theorem box17503_2_gram52_left_eq : splitChild? row17503Orientation.signs box17503_2_gram52_run8 0 0 1 10 (27658051774158) false = box17503_2_gram52_left := by decide +kernel

private def box17503_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram52_run8 0 0 1 10 (27658051774158) true).map Grid.toRows)
private def box17503_2_gram52_right : Option (Grid 11) := box17503_2_gram52_rightRows.map Grid.ofRows
private theorem box17503_2_gram52_right_eq : splitChild? row17503Orientation.signs box17503_2_gram52_run8 0 0 1 10 (27658051774158) true = box17503_2_gram52_right := by decide +kernel

private def box17503_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram52_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572a1a251823121305120321021a951a850a89276a98497a184a172a1a041))).map Grid.toRows)
private def box17503_2_gram53_run0 : Option (Grid 11) := box17503_2_gram53_run0Rows.map Grid.ofRows
private theorem box17503_2_gram53_run0_eq : (box17503_2_gram52_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572a1a251823121305120321021a951a850a89276a98497a184a172a1a041)) = box17503_2_gram53_run0 := by decide +kernel

private def box17503_2_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram53_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572a1a251823121305120321021a9))).map Grid.toRows)
private def box17503_2_gram53_run8 : Option (Grid 11) := box17503_2_gram53_run8Rows.map Grid.ofRows
private theorem box17503_2_gram53_run8_eq : (box17503_2_gram53_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572a1a251823121305120321021a9)) = box17503_2_gram53_run8 := by decide +kernel

private def box17503_2_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram53_run8.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_2_gram53_run16 : Option (Grid 11) := box17503_2_gram53_run16Rows.map Grid.ofRows
private theorem box17503_2_gram53_run16_eq : (box17503_2_gram53_run8.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_2_gram53_run16 := by decide +kernel

private theorem box17503_2_gram53_run : box17503_2_gram52_left.bind (run row17503Orientation.signs 19 0xa21021a99276a28572a1a251823121305120321021a951a850a89276a98497a184a172a1a041) = box17503_2_gram53_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a28572a1a251823121305120321021a951a850a89276a98497a184a172a1a041 box17503_2_gram53_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a28572a1a251823121305120321021a9 box17503_2_gram53_run8_eq (box17503_2_gram53_run16_eq))

def box17503_2_gram53 : Tree 11 := .close 19 0xa21021a99276a28572a1a251823121305120321021a951a850a89276a98497a184a172a1a041
private theorem box17503_2_gram53_checked : box17503_2_gram53.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram52_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram53_run (by decide +kernel)

private def box17503_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram52_right.bind (run row17503Orientation.signs 8 0xa0929082905292a1a2518231a98021305120321021a99276908497a172a1a941904121a051a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_2_gram54_run0 : Option (Grid 11) := box17503_2_gram54_run0Rows.map Grid.ofRows
private theorem box17503_2_gram54_run0_eq : (box17503_2_gram52_right.bind (run row17503Orientation.signs 8 0xa0929082905292a1a2518231a98021305120321021a99276908497a172a1a941904121a051a850a8918484a140a1a081)) = box17503_2_gram54_run0 := by decide +kernel

private def box17503_2_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram54_run0.bind (run row17503Orientation.signs 8 0xa0929082905292a1a2518231a98021305120321021a99276908497a172a1a941))).map Grid.toRows)
private def box17503_2_gram54_run8 : Option (Grid 11) := box17503_2_gram54_run8Rows.map Grid.ofRows
private theorem box17503_2_gram54_run8_eq : (box17503_2_gram54_run0.bind (run row17503Orientation.signs 8 0xa0929082905292a1a2518231a98021305120321021a99276908497a172a1a941)) = box17503_2_gram54_run8 := by decide +kernel

private def box17503_2_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram54_run8.bind (run row17503Orientation.signs 8 0xa0929082905292a1a2518231a9802130))).map Grid.toRows)
private def box17503_2_gram54_run16 : Option (Grid 11) := box17503_2_gram54_run16Rows.map Grid.ofRows
private theorem box17503_2_gram54_run16_eq : (box17503_2_gram54_run8.bind (run row17503Orientation.signs 8 0xa0929082905292a1a2518231a9802130)) = box17503_2_gram54_run16 := by decide +kernel

private theorem box17503_2_gram54_run : box17503_2_gram52_right.bind (run row17503Orientation.signs 24 0xa0929082905292a1a2518231a98021305120321021a99276908497a172a1a941904121a051a850a8918484a140a1a081) = box17503_2_gram54_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa0929082905292a1a2518231a98021305120321021a99276908497a172a1a941904121a051a850a8918484a140a1a081 box17503_2_gram54_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa0929082905292a1a2518231a98021305120321021a99276908497a172a1a941 box17503_2_gram54_run8_eq (box17503_2_gram54_run16_eq))

def box17503_2_gram54 : Tree 11 := .close 24 0xa0929082905292a1a2518231a98021305120321021a99276908497a172a1a941904121a051a850a8918484a140a1a081
private theorem box17503_2_gram54_checked : box17503_2_gram54.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram52_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram54_run (by decide +kernel)

def box17503_2_gram52 : Tree 11 := .split 9 0xa04140314381a984918484a1a08184318031 1 10 (27658051774158) box17503_2_gram53 box17503_2_gram54
private theorem box17503_2_gram52_checked : box17503_2_gram52.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram48_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram52_run box17503_2_gram52_left_eq box17503_2_gram52_right_eq box17503_2_gram53_checked box17503_2_gram54_checked

def box17503_2_gram48 : Tree 11 := .split 1 0xa285 1 8 (170531361739392) box17503_2_gram49 box17503_2_gram52
private theorem box17503_2_gram48_checked : box17503_2_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram44_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram48_run box17503_2_gram48_left_eq box17503_2_gram48_right_eq box17503_2_gram49_checked box17503_2_gram52_checked

def box17503_2_gram44 : Tree 11 := .split 1 0x72a1 8 10 (-169684363381541) box17503_2_gram45 box17503_2_gram48
private theorem box17503_2_gram44_checked : box17503_2_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram44_run box17503_2_gram44_left_eq box17503_2_gram44_right_eq box17503_2_gram45_checked box17503_2_gram48_checked

def box17503_2_gram38 : Tree 11 := .split 1 0x8431 1 10 (14746568900760) box17503_2_gram39 box17503_2_gram44
private theorem box17503_2_gram38_checked : box17503_2_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram38_run box17503_2_gram38_left_eq box17503_2_gram38_right_eq box17503_2_gram39_checked box17503_2_gram44_checked

def box17503_2_gram26 : Tree 11 := .split 12 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28584a1 1 8 (145555394350447) box17503_2_gram27 box17503_2_gram38
private theorem box17503_2_gram26_checked : box17503_2_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram26_run box17503_2_gram26_left_eq box17503_2_gram26_right_eq box17503_2_gram27_checked box17503_2_gram38_checked

private theorem box17503_2_gram55_run : box17503_2_gram25_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram25_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram25_right

private def box17503_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram25_right 0 0 1 8 (145555394350447) false).map Grid.toRows)
private def box17503_2_gram55_left : Option (Grid 11) := box17503_2_gram55_leftRows.map Grid.ofRows
private theorem box17503_2_gram55_left_eq : splitChild? row17503Orientation.signs box17503_2_gram25_right 0 0 1 8 (145555394350447) false = box17503_2_gram55_left := by decide +kernel

private def box17503_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram25_right 0 0 1 8 (145555394350447) true).map Grid.toRows)
private def box17503_2_gram55_right : Option (Grid 11) := box17503_2_gram55_rightRows.map Grid.ofRows
private theorem box17503_2_gram55_right_eq : splitChild? row17503Orientation.signs box17503_2_gram25_right 0 0 1 8 (145555394350447) true = box17503_2_gram55_right := by decide +kernel

private theorem box17503_2_gram56_run : box17503_2_gram55_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram55_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram55_left

private def box17503_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram55_left 0 0 1 10 (14746568900760) false).map Grid.toRows)
private def box17503_2_gram56_left : Option (Grid 11) := box17503_2_gram56_leftRows.map Grid.ofRows
private theorem box17503_2_gram56_left_eq : splitChild? row17503Orientation.signs box17503_2_gram55_left 0 0 1 10 (14746568900760) false = box17503_2_gram56_left := by decide +kernel

private def box17503_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram55_left 0 0 1 10 (14746568900760) true).map Grid.toRows)
private def box17503_2_gram56_right : Option (Grid 11) := box17503_2_gram56_rightRows.map Grid.ofRows
private theorem box17503_2_gram56_right_eq : splitChild? row17503Orientation.signs box17503_2_gram55_left 0 0 1 10 (14746568900760) true = box17503_2_gram56_right := by decide +kernel

private def box17503_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram56_left.bind (run row17503Orientation.signs 6 0xa871873171a887a3a381a371))).map Grid.toRows)
private def box17503_2_gram57_run0 : Option (Grid 11) := box17503_2_gram57_run0Rows.map Grid.ofRows
private theorem box17503_2_gram57_run0_eq : (box17503_2_gram56_left.bind (run row17503Orientation.signs 6 0xa871873171a887a3a381a371)) = box17503_2_gram57_run0 := by decide +kernel

private theorem box17503_2_gram57_run : box17503_2_gram56_left.bind (run row17503Orientation.signs 6 0xa871873171a887a3a381a371) = box17503_2_gram57_run0 :=
  box17503_2_gram57_run0_eq

def box17503_2_gram57 : Tree 11 := .close 6 0xa871873171a887a3a381a371
private theorem box17503_2_gram57_checked : box17503_2_gram57.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram56_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram57_run (by decide +kernel)

private def box17503_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram56_right.bind (run row17503Orientation.signs 8 0xa08550a2a081a871a071873180317031718370838173a07387a1708187a3a381a371))).map Grid.toRows)
private def box17503_2_gram58_run0 : Option (Grid 11) := box17503_2_gram58_run0Rows.map Grid.ofRows
private theorem box17503_2_gram58_run0_eq : (box17503_2_gram56_right.bind (run row17503Orientation.signs 8 0xa08550a2a081a871a071873180317031718370838173a07387a1708187a3a381a371)) = box17503_2_gram58_run0 := by decide +kernel

private def box17503_2_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram58_run0.bind (run row17503Orientation.signs 8 0xa08550a2a081a871a0718731803170317183))).map Grid.toRows)
private def box17503_2_gram58_run8 : Option (Grid 11) := box17503_2_gram58_run8Rows.map Grid.ofRows
private theorem box17503_2_gram58_run8_eq : (box17503_2_gram58_run0.bind (run row17503Orientation.signs 8 0xa08550a2a081a871a0718731803170317183)) = box17503_2_gram58_run8 := by decide +kernel

private def box17503_2_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram58_run8.bind (run row17503Orientation.signs 1 0xa085))).map Grid.toRows)
private def box17503_2_gram58_run16 : Option (Grid 11) := box17503_2_gram58_run16Rows.map Grid.ofRows
private theorem box17503_2_gram58_run16_eq : (box17503_2_gram58_run8.bind (run row17503Orientation.signs 1 0xa085)) = box17503_2_gram58_run16 := by decide +kernel

private theorem box17503_2_gram58_run : box17503_2_gram56_right.bind (run row17503Orientation.signs 17 0xa08550a2a081a871a071873180317031718370838173a07387a1708187a3a381a371) = box17503_2_gram58_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa08550a2a081a871a071873180317031718370838173a07387a1708187a3a381a371 box17503_2_gram58_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa08550a2a081a871a0718731803170317183 box17503_2_gram58_run8_eq (box17503_2_gram58_run16_eq))

def box17503_2_gram58 : Tree 11 := .close 17 0xa08550a2a081a871a071873180317031718370838173a07387a1708187a3a381a371
private theorem box17503_2_gram58_checked : box17503_2_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram56_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram58_run (by decide +kernel)

def box17503_2_gram56 : Tree 11 := .split 0 0x0 1 10 (14746568900760) box17503_2_gram57 box17503_2_gram58
private theorem box17503_2_gram56_checked : box17503_2_gram56.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram55_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram56_run box17503_2_gram56_left_eq box17503_2_gram56_right_eq box17503_2_gram57_checked box17503_2_gram58_checked

private def box17503_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram55_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_2_gram59_run0 : Option (Grid 11) := box17503_2_gram59_run0Rows.map Grid.ofRows
private theorem box17503_2_gram59_run0_eq : (box17503_2_gram55_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_2_gram59_run0 := by decide +kernel

private theorem box17503_2_gram59_run : box17503_2_gram55_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_2_gram59_run0 :=
  box17503_2_gram59_run0_eq

private def box17503_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram59_run0 0 0 1 10 (14746568900760) false).map Grid.toRows)
private def box17503_2_gram59_left : Option (Grid 11) := box17503_2_gram59_leftRows.map Grid.ofRows
private theorem box17503_2_gram59_left_eq : splitChild? row17503Orientation.signs box17503_2_gram59_run0 0 0 1 10 (14746568900760) false = box17503_2_gram59_left := by decide +kernel

private def box17503_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram59_run0 0 0 1 10 (14746568900760) true).map Grid.toRows)
private def box17503_2_gram59_right : Option (Grid 11) := box17503_2_gram59_rightRows.map Grid.ofRows
private theorem box17503_2_gram59_right_eq : splitChild? row17503Orientation.signs box17503_2_gram59_run0 0 0 1 10 (14746568900760) true = box17503_2_gram59_right := by decide +kernel

private def box17503_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram59_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_2_gram60_run0 : Option (Grid 11) := box17503_2_gram60_run0Rows.map Grid.ofRows
private theorem box17503_2_gram60_run0_eq : (box17503_2_gram59_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_2_gram60_run0 := by decide +kernel

private theorem box17503_2_gram60_run : box17503_2_gram59_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_2_gram60_run0 :=
  box17503_2_gram60_run0_eq

private def box17503_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram60_run0 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram60_left : Option (Grid 11) := box17503_2_gram60_leftRows.map Grid.ofRows
private theorem box17503_2_gram60_left_eq : splitChild? row17503Orientation.signs box17503_2_gram60_run0 0 0 8 10 (-118038431887948) false = box17503_2_gram60_left := by decide +kernel

private def box17503_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram60_run0 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram60_right : Option (Grid 11) := box17503_2_gram60_rightRows.map Grid.ofRows
private theorem box17503_2_gram60_right_eq : splitChild? row17503Orientation.signs box17503_2_gram60_run0 0 0 8 10 (-118038431887948) true = box17503_2_gram60_right := by decide +kernel

private def box17503_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram60_left.bind (run row17503Orientation.signs 8 0x51979587976292a172a1a25121a0a9805187a0879276a2857285a07375a19781a041904140318270518775835183708387a172a1438153a8a285918487a384a1a381))).map Grid.toRows)
private def box17503_2_gram61_run0 : Option (Grid 11) := box17503_2_gram61_run0Rows.map Grid.ofRows
private theorem box17503_2_gram61_run0_eq : (box17503_2_gram60_left.bind (run row17503Orientation.signs 8 0x51979587976292a172a1a25121a0a9805187a0879276a2857285a07375a19781a041904140318270518775835183708387a172a1438153a8a285918487a384a1a381)) = box17503_2_gram61_run0 := by decide +kernel

private def box17503_2_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram61_run0.bind (run row17503Orientation.signs 8 0x51979587976292a172a1a25121a0a9805187a0879276a2857285a07375a19781a041904140318270518775835183708387a1))).map Grid.toRows)
private def box17503_2_gram61_run8 : Option (Grid 11) := box17503_2_gram61_run8Rows.map Grid.ofRows
private theorem box17503_2_gram61_run8_eq : (box17503_2_gram61_run0.bind (run row17503Orientation.signs 8 0x51979587976292a172a1a25121a0a9805187a0879276a2857285a07375a19781a041904140318270518775835183708387a1)) = box17503_2_gram61_run8 := by decide +kernel

private def box17503_2_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram61_run8.bind (run row17503Orientation.signs 8 0x51979587976292a172a1a25121a0a9805187a0879276a2857285a07375a19781a041))).map Grid.toRows)
private def box17503_2_gram61_run16 : Option (Grid 11) := box17503_2_gram61_run16Rows.map Grid.ofRows
private theorem box17503_2_gram61_run16_eq : (box17503_2_gram61_run8.bind (run row17503Orientation.signs 8 0x51979587976292a172a1a25121a0a9805187a0879276a2857285a07375a19781a041)) = box17503_2_gram61_run16 := by decide +kernel

private def box17503_2_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram61_run16.bind (run row17503Orientation.signs 8 0x51979587976292a172a1a25121a0a9805187))).map Grid.toRows)
private def box17503_2_gram61_run24 : Option (Grid 11) := box17503_2_gram61_run24Rows.map Grid.ofRows
private theorem box17503_2_gram61_run24_eq : (box17503_2_gram61_run16.bind (run row17503Orientation.signs 8 0x51979587976292a172a1a25121a0a9805187)) = box17503_2_gram61_run24 := by decide +kernel

private def box17503_2_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram61_run24.bind (run row17503Orientation.signs 1 0x5197))).map Grid.toRows)
private def box17503_2_gram61_run32 : Option (Grid 11) := box17503_2_gram61_run32Rows.map Grid.ofRows
private theorem box17503_2_gram61_run32_eq : (box17503_2_gram61_run24.bind (run row17503Orientation.signs 1 0x5197)) = box17503_2_gram61_run32 := by decide +kernel

private theorem box17503_2_gram61_run : box17503_2_gram60_left.bind (run row17503Orientation.signs 33 0x51979587976292a172a1a25121a0a9805187a0879276a2857285a07375a19781a041904140318270518775835183708387a172a1438153a8a285918487a384a1a381) = box17503_2_gram61_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x51979587976292a172a1a25121a0a9805187a0879276a2857285a07375a19781a041904140318270518775835183708387a172a1438153a8a285918487a384a1a381 box17503_2_gram61_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x51979587976292a172a1a25121a0a9805187a0879276a2857285a07375a19781a041904140318270518775835183708387a1 box17503_2_gram61_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x51979587976292a172a1a25121a0a9805187a0879276a2857285a07375a19781a041 box17503_2_gram61_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x51979587976292a172a1a25121a0a9805187 box17503_2_gram61_run24_eq (box17503_2_gram61_run32_eq))))

def box17503_2_gram61 : Tree 11 := .close 33 0x51979587976292a172a1a25121a0a9805187a0879276a2857285a07375a19781a041904140318270518775835183708387a172a1438153a8a285918487a384a1a381
private theorem box17503_2_gram61_checked : box17503_2_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram60_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram61_run (by decide +kernel)

private def box17503_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram60_right.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a98051a8a1875187a087a28591847583708387a184a1a8718271873171a881a787a3a381))).map Grid.toRows)
private def box17503_2_gram62_run0 : Option (Grid 11) := box17503_2_gram62_run0Rows.map Grid.ofRows
private theorem box17503_2_gram62_run0_eq : (box17503_2_gram60_right.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a98051a8a1875187a087a28591847583708387a184a1a8718271873171a881a787a3a381)) = box17503_2_gram62_run0 := by decide +kernel

private def box17503_2_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram62_run0.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a98051a8a1875187a087a28591847583708387a1))).map Grid.toRows)
private def box17503_2_gram62_run8 : Option (Grid 11) := box17503_2_gram62_run8Rows.map Grid.ofRows
private theorem box17503_2_gram62_run8_eq : (box17503_2_gram62_run0.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a98051a8a1875187a087a28591847583708387a1)) = box17503_2_gram62_run8 := by decide +kernel

private def box17503_2_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram62_run8.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a98051a8))).map Grid.toRows)
private def box17503_2_gram62_run16 : Option (Grid 11) := box17503_2_gram62_run16Rows.map Grid.ofRows
private theorem box17503_2_gram62_run16_eq : (box17503_2_gram62_run8.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a98051a8)) = box17503_2_gram62_run16 := by decide +kernel

private theorem box17503_2_gram62_run : box17503_2_gram60_right.bind (run row17503Orientation.signs 24 0x976292a172a19781a25121a0a98051a8a1875187a087a28591847583708387a184a1a8718271873171a881a787a3a381) = box17503_2_gram62_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x976292a172a19781a25121a0a98051a8a1875187a087a28591847583708387a184a1a8718271873171a881a787a3a381 box17503_2_gram62_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x976292a172a19781a25121a0a98051a8a1875187a087a28591847583708387a1 box17503_2_gram62_run8_eq (box17503_2_gram62_run16_eq))

def box17503_2_gram62 : Tree 11 := .close 24 0x976292a172a19781a25121a0a98051a8a1875187a087a28591847583708387a184a1a8718271873171a881a787a3a381
private theorem box17503_2_gram62_checked : box17503_2_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram60_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram62_run (by decide +kernel)

def box17503_2_gram60 : Tree 11 := .split 1 0xa371 8 10 (-118038431887948) box17503_2_gram61 box17503_2_gram62
private theorem box17503_2_gram60_checked : box17503_2_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram59_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram60_run box17503_2_gram60_left_eq box17503_2_gram60_right_eq box17503_2_gram61_checked box17503_2_gram62_checked

private theorem box17503_2_gram63_run : box17503_2_gram59_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram59_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram59_right

private def box17503_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram59_right 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram63_left : Option (Grid 11) := box17503_2_gram63_leftRows.map Grid.ofRows
private theorem box17503_2_gram63_left_eq : splitChild? row17503Orientation.signs box17503_2_gram59_right 0 0 8 10 (-118038431887948) false = box17503_2_gram63_left := by decide +kernel

private def box17503_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram59_right 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram63_right : Option (Grid 11) := box17503_2_gram63_rightRows.map Grid.ofRows
private theorem box17503_2_gram63_right_eq : splitChild? row17503Orientation.signs box17503_2_gram59_right 0 0 8 10 (-118038431887948) true = box17503_2_gram63_right := by decide +kernel

private theorem box17503_2_gram64_run : box17503_2_gram63_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram63_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram63_left

private def box17503_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram63_left 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram64_left : Option (Grid 11) := box17503_2_gram64_leftRows.map Grid.ofRows
private theorem box17503_2_gram64_left_eq : splitChild? row17503Orientation.signs box17503_2_gram63_left 0 0 1 8 (170531361739392) false = box17503_2_gram64_left := by decide +kernel

private def box17503_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram63_left 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram64_right : Option (Grid 11) := box17503_2_gram64_rightRows.map Grid.ofRows
private theorem box17503_2_gram64_right_eq : splitChild? row17503Orientation.signs box17503_2_gram63_left 0 0 1 8 (170531361739392) true = box17503_2_gram64_right := by decide +kernel

private def box17503_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram64_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a97474a182a172a197817481a2515187a0877083a07387a175a8918487a384a1a3818031))).map Grid.toRows)
private def box17503_2_gram65_run0 : Option (Grid 11) := box17503_2_gram65_run0Rows.map Grid.ofRows
private theorem box17503_2_gram65_run0_eq : (box17503_2_gram64_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a97474a182a172a197817481a2515187a0877083a07387a175a8918487a384a1a3818031)) = box17503_2_gram65_run0 := by decide +kernel

private def box17503_2_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram65_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a97474a182a172a197817481a2515187a0877083))).map Grid.toRows)
private def box17503_2_gram65_run8 : Option (Grid 11) := box17503_2_gram65_run8Rows.map Grid.ofRows
private theorem box17503_2_gram65_run8_eq : (box17503_2_gram65_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a97474a182a172a197817481a2515187a0877083)) = box17503_2_gram65_run8 := by decide +kernel

private def box17503_2_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram65_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a285a97474a1))).map Grid.toRows)
private def box17503_2_gram65_run16 : Option (Grid 11) := box17503_2_gram65_run16Rows.map Grid.ofRows
private theorem box17503_2_gram65_run16_eq : (box17503_2_gram65_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a285a97474a1)) = box17503_2_gram65_run16 := by decide +kernel

private theorem box17503_2_gram65_run : box17503_2_gram64_left.bind (run row17503Orientation.signs 22 0xa21021a99276a285a97474a182a172a197817481a2515187a0877083a07387a175a8918487a384a1a3818031) = box17503_2_gram65_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a99276a285a97474a182a172a197817481a2515187a0877083a07387a175a8918487a384a1a3818031 box17503_2_gram65_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a285a97474a182a172a197817481a2515187a0877083 box17503_2_gram65_run8_eq (box17503_2_gram65_run16_eq))

def box17503_2_gram65 : Tree 11 := .close 22 0xa21021a99276a285a97474a182a172a197817481a2515187a0877083a07387a175a8918487a384a1a3818031
private theorem box17503_2_gram65_checked : box17503_2_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram64_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram65_run (by decide +kernel)

private def box17503_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram64_right.bind (run row17503Orientation.signs 8 0x512050a8a0414031438151a884a1a08184318031))).map Grid.toRows)
private def box17503_2_gram66_run0 : Option (Grid 11) := box17503_2_gram66_run0Rows.map Grid.ofRows
private theorem box17503_2_gram66_run0_eq : (box17503_2_gram64_right.bind (run row17503Orientation.signs 8 0x512050a8a0414031438151a884a1a08184318031)) = box17503_2_gram66_run0 := by decide +kernel

private def box17503_2_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram66_run0.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_2_gram66_run8 : Option (Grid 11) := box17503_2_gram66_run8Rows.map Grid.ofRows
private theorem box17503_2_gram66_run8_eq : (box17503_2_gram66_run0.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_2_gram66_run8 := by decide +kernel

private theorem box17503_2_gram66_run : box17503_2_gram64_right.bind (run row17503Orientation.signs 10 0x512050a8a0414031438151a884a1a08184318031) = box17503_2_gram66_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512050a8a0414031438151a884a1a08184318031 box17503_2_gram66_run0_eq (box17503_2_gram66_run8_eq)

private def box17503_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram66_run8 0 0 1 10 (27658051774158) false).map Grid.toRows)
private def box17503_2_gram66_left : Option (Grid 11) := box17503_2_gram66_leftRows.map Grid.ofRows
private theorem box17503_2_gram66_left_eq : splitChild? row17503Orientation.signs box17503_2_gram66_run8 0 0 1 10 (27658051774158) false = box17503_2_gram66_left := by decide +kernel

private def box17503_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram66_run8 0 0 1 10 (27658051774158) true).map Grid.toRows)
private def box17503_2_gram66_right : Option (Grid 11) := box17503_2_gram66_rightRows.map Grid.ofRows
private theorem box17503_2_gram66_right_eq : splitChild? row17503Orientation.signs box17503_2_gram66_run8 0 0 1 10 (27658051774158) true = box17503_2_gram66_right := by decide +kernel

private def box17503_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram66_left.bind (run row17503Orientation.signs 8 0x21a7729692a19781a25121a05187a087708387a175a1a25151a85187a984918487a375a184a1a381a041))).map Grid.toRows)
private def box17503_2_gram67_run0 : Option (Grid 11) := box17503_2_gram67_run0Rows.map Grid.ofRows
private theorem box17503_2_gram67_run0_eq : (box17503_2_gram66_left.bind (run row17503Orientation.signs 8 0x21a7729692a19781a25121a05187a087708387a175a1a25151a85187a984918487a375a184a1a381a041)) = box17503_2_gram67_run0 := by decide +kernel

private def box17503_2_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram67_run0.bind (run row17503Orientation.signs 8 0x21a7729692a19781a25121a05187a087708387a175a1a25151a8))).map Grid.toRows)
private def box17503_2_gram67_run8 : Option (Grid 11) := box17503_2_gram67_run8Rows.map Grid.ofRows
private theorem box17503_2_gram67_run8_eq : (box17503_2_gram67_run0.bind (run row17503Orientation.signs 8 0x21a7729692a19781a25121a05187a087708387a175a1a25151a8)) = box17503_2_gram67_run8 := by decide +kernel

private def box17503_2_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram67_run8.bind (run row17503Orientation.signs 5 0x21a7729692a19781a251))).map Grid.toRows)
private def box17503_2_gram67_run16 : Option (Grid 11) := box17503_2_gram67_run16Rows.map Grid.ofRows
private theorem box17503_2_gram67_run16_eq : (box17503_2_gram67_run8.bind (run row17503Orientation.signs 5 0x21a7729692a19781a251)) = box17503_2_gram67_run16 := by decide +kernel

private theorem box17503_2_gram67_run : box17503_2_gram66_left.bind (run row17503Orientation.signs 21 0x21a7729692a19781a25121a05187a087708387a175a1a25151a85187a984918487a375a184a1a381a041) = box17503_2_gram67_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7729692a19781a25121a05187a087708387a175a1a25151a85187a984918487a375a184a1a381a041 box17503_2_gram67_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7729692a19781a25121a05187a087708387a175a1a25151a8 box17503_2_gram67_run8_eq (box17503_2_gram67_run16_eq))

def box17503_2_gram67 : Tree 11 := .close 21 0x21a7729692a19781a25121a05187a087708387a175a1a25151a85187a984918487a375a184a1a381a041
private theorem box17503_2_gram67_checked : box17503_2_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram66_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram67_run (by decide +kernel)

private def box17503_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram66_right.bind (run row17503Orientation.signs 5 0x512050a887a3a381a081))).map Grid.toRows)
private def box17503_2_gram68_run0 : Option (Grid 11) := box17503_2_gram68_run0Rows.map Grid.ofRows
private theorem box17503_2_gram68_run0_eq : (box17503_2_gram66_right.bind (run row17503Orientation.signs 5 0x512050a887a3a381a081)) = box17503_2_gram68_run0 := by decide +kernel

private theorem box17503_2_gram68_run : box17503_2_gram66_right.bind (run row17503Orientation.signs 5 0x512050a887a3a381a081) = box17503_2_gram68_run0 :=
  box17503_2_gram68_run0_eq

private def box17503_2_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram68_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram68_left : Option (Grid 11) := box17503_2_gram68_leftRows.map Grid.ofRows
private theorem box17503_2_gram68_left_eq : splitChild? row17503Orientation.signs box17503_2_gram68_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram68_left := by decide +kernel

private def box17503_2_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram68_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram68_right : Option (Grid 11) := box17503_2_gram68_rightRows.map Grid.ofRows
private theorem box17503_2_gram68_right_eq : splitChild? row17503Orientation.signs box17503_2_gram68_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram68_right := by decide +kernel

private def box17503_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram68_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a197817451a25151a8518787a175a154a1a941512051a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_2_gram69_run0 : Option (Grid 11) := box17503_2_gram69_run0Rows.map Grid.ofRows
private theorem box17503_2_gram69_run0_eq : (box17503_2_gram68_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a197817451a25151a8518787a175a154a1a941512051a850a8918487a384a1a381a081)) = box17503_2_gram69_run0 := by decide +kernel

private def box17503_2_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram69_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a197817451a25151a8518787a175a154a1a941))).map Grid.toRows)
private def box17503_2_gram69_run8 : Option (Grid 11) := box17503_2_gram69_run8Rows.map Grid.ofRows
private theorem box17503_2_gram69_run8_eq : (box17503_2_gram69_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a197817451a25151a8518787a175a154a1a941)) = box17503_2_gram69_run8 := by decide +kernel

private def box17503_2_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram69_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a19781))).map Grid.toRows)
private def box17503_2_gram69_run16 : Option (Grid 11) := box17503_2_gram69_run16Rows.map Grid.ofRows
private theorem box17503_2_gram69_run16_eq : (box17503_2_gram69_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a19781)) = box17503_2_gram69_run16 := by decide +kernel

private theorem box17503_2_gram69_run : box17503_2_gram68_left.bind (run row17503Orientation.signs 24 0xa21021a99276a97497a174a172a197817451a25151a8518787a175a154a1a941512051a850a8918487a384a1a381a081) = box17503_2_gram69_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a97497a174a172a197817451a25151a8518787a175a154a1a941512051a850a8918487a384a1a381a081 box17503_2_gram69_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a97497a174a172a197817451a25151a8518787a175a154a1a941 box17503_2_gram69_run8_eq (box17503_2_gram69_run16_eq))

def box17503_2_gram69 : Tree 11 := .close 24 0xa21021a99276a97497a174a172a197817451a25151a8518787a175a154a1a941512051a850a8918487a384a1a381a081
private theorem box17503_2_gram69_checked : box17503_2_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram68_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram69_run (by decide +kernel)

private def box17503_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram68_right.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a197817481a25151a8a087a984918487a184a1))).map Grid.toRows)
private def box17503_2_gram70_run0 : Option (Grid 11) := box17503_2_gram70_run0Rows.map Grid.ofRows
private theorem box17503_2_gram70_run0_eq : (box17503_2_gram68_right.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a197817481a25151a8a087a984918487a184a1)) = box17503_2_gram70_run0 := by decide +kernel

private def box17503_2_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram70_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a19781))).map Grid.toRows)
private def box17503_2_gram70_run8 : Option (Grid 11) := box17503_2_gram70_run8Rows.map Grid.ofRows
private theorem box17503_2_gram70_run8_eq : (box17503_2_gram70_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97497a174a172a19781)) = box17503_2_gram70_run8 := by decide +kernel

private theorem box17503_2_gram70_run : box17503_2_gram68_right.bind (run row17503Orientation.signs 16 0xa21021a99276a97497a174a172a197817481a25151a8a087a984918487a184a1) = box17503_2_gram70_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a97497a174a172a197817481a25151a8a087a984918487a184a1 box17503_2_gram70_run0_eq (box17503_2_gram70_run8_eq)

def box17503_2_gram70 : Tree 11 := .close 16 0xa21021a99276a97497a174a172a197817481a25151a8a087a984918487a184a1
private theorem box17503_2_gram70_checked : box17503_2_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram68_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram70_run (by decide +kernel)

def box17503_2_gram68 : Tree 11 := .split 5 0x512050a887a3a381a081 8 10 (-130949914761346) box17503_2_gram69 box17503_2_gram70
private theorem box17503_2_gram68_checked : box17503_2_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram66_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram68_run box17503_2_gram68_left_eq box17503_2_gram68_right_eq box17503_2_gram69_checked box17503_2_gram70_checked

def box17503_2_gram66 : Tree 11 := .split 10 0x512050a8a0414031438151a884a1a08184318031 1 10 (27658051774158) box17503_2_gram67 box17503_2_gram68
private theorem box17503_2_gram66_checked : box17503_2_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram64_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram66_run box17503_2_gram66_left_eq box17503_2_gram66_right_eq box17503_2_gram67_checked box17503_2_gram68_checked

def box17503_2_gram64 : Tree 11 := .split 0 0x0 1 8 (170531361739392) box17503_2_gram65 box17503_2_gram66
private theorem box17503_2_gram64_checked : box17503_2_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram63_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram64_run box17503_2_gram64_left_eq box17503_2_gram64_right_eq box17503_2_gram65_checked box17503_2_gram66_checked

private def box17503_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram63_right.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_2_gram71_run0 : Option (Grid 11) := box17503_2_gram71_run0Rows.map Grid.ofRows
private theorem box17503_2_gram71_run0_eq : (box17503_2_gram63_right.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_2_gram71_run0 := by decide +kernel

private theorem box17503_2_gram71_run : box17503_2_gram63_right.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_2_gram71_run0 :=
  box17503_2_gram71_run0_eq

private def box17503_2_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram71_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram71_left : Option (Grid 11) := box17503_2_gram71_leftRows.map Grid.ofRows
private theorem box17503_2_gram71_left_eq : splitChild? row17503Orientation.signs box17503_2_gram71_run0 0 0 1 8 (170531361739392) false = box17503_2_gram71_left := by decide +kernel

private def box17503_2_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram71_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram71_right : Option (Grid 11) := box17503_2_gram71_rightRows.map Grid.ofRows
private theorem box17503_2_gram71_right_eq : splitChild? row17503Orientation.signs box17503_2_gram71_run0 0 0 1 8 (170531361739392) true = box17503_2_gram71_right := by decide +kernel

private def box17503_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram71_left.bind (run row17503Orientation.signs 8 0x521021a9a187518750879276a2857285a974708387a175a174a182a197817481a2518731803171a851a881a787a39183a3819381))).map Grid.toRows)
private def box17503_2_gram72_run0 : Option (Grid 11) := box17503_2_gram72_run0Rows.map Grid.ofRows
private theorem box17503_2_gram72_run0_eq : (box17503_2_gram71_left.bind (run row17503Orientation.signs 8 0x521021a9a187518750879276a2857285a974708387a175a174a182a197817481a2518731803171a851a881a787a39183a3819381)) = box17503_2_gram72_run0 := by decide +kernel

private def box17503_2_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram72_run0.bind (run row17503Orientation.signs 8 0x521021a9a187518750879276a2857285a974708387a175a174a182a197817481a2518731))).map Grid.toRows)
private def box17503_2_gram72_run8 : Option (Grid 11) := box17503_2_gram72_run8Rows.map Grid.ofRows
private theorem box17503_2_gram72_run8_eq : (box17503_2_gram72_run0.bind (run row17503Orientation.signs 8 0x521021a9a187518750879276a2857285a974708387a175a174a182a197817481a2518731)) = box17503_2_gram72_run8 := by decide +kernel

private def box17503_2_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram72_run8.bind (run row17503Orientation.signs 8 0x521021a9a187518750879276a2857285a9747083))).map Grid.toRows)
private def box17503_2_gram72_run16 : Option (Grid 11) := box17503_2_gram72_run16Rows.map Grid.ofRows
private theorem box17503_2_gram72_run16_eq : (box17503_2_gram72_run8.bind (run row17503Orientation.signs 8 0x521021a9a187518750879276a2857285a9747083)) = box17503_2_gram72_run16 := by decide +kernel

private def box17503_2_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram72_run16.bind (run row17503Orientation.signs 2 0x521021a9))).map Grid.toRows)
private def box17503_2_gram72_run24 : Option (Grid 11) := box17503_2_gram72_run24Rows.map Grid.ofRows
private theorem box17503_2_gram72_run24_eq : (box17503_2_gram72_run16.bind (run row17503Orientation.signs 2 0x521021a9)) = box17503_2_gram72_run24 := by decide +kernel

private theorem box17503_2_gram72_run : box17503_2_gram71_left.bind (run row17503Orientation.signs 26 0x521021a9a187518750879276a2857285a974708387a175a174a182a197817481a2518731803171a851a881a787a39183a3819381) = box17503_2_gram72_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x521021a9a187518750879276a2857285a974708387a175a174a182a197817481a2518731803171a851a881a787a39183a3819381 box17503_2_gram72_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x521021a9a187518750879276a2857285a974708387a175a174a182a197817481a2518731 box17503_2_gram72_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x521021a9a187518750879276a2857285a9747083 box17503_2_gram72_run16_eq (box17503_2_gram72_run24_eq)))

def box17503_2_gram72 : Tree 11 := .close 26 0x521021a9a187518750879276a2857285a974708387a175a174a182a197817481a2518731803171a851a881a787a39183a3819381
private theorem box17503_2_gram72_checked : box17503_2_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram71_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram72_run (by decide +kernel)

private def box17503_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram71_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276a97475a174a172a197817451a25121505187a087508791837083a07387a175a154a151a8938487a384a1a381438184318031))).map Grid.toRows)
private def box17503_2_gram73_run0 : Option (Grid 11) := box17503_2_gram73_run0Rows.map Grid.ofRows
private theorem box17503_2_gram73_run0_eq : (box17503_2_gram71_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276a97475a174a172a197817451a25121505187a087508791837083a07387a175a154a151a8938487a384a1a381438184318031)) = box17503_2_gram73_run0 := by decide +kernel

private def box17503_2_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram73_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276a97475a174a172a197817451a25121505187a087508791837083a07387a175a154a1))).map Grid.toRows)
private def box17503_2_gram73_run8 : Option (Grid 11) := box17503_2_gram73_run8Rows.map Grid.ofRows
private theorem box17503_2_gram73_run8_eq : (box17503_2_gram73_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276a97475a174a172a197817451a25121505187a087508791837083a07387a175a154a1)) = box17503_2_gram73_run8 := by decide +kernel

private def box17503_2_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram73_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276a97475a174a172a197817451a25121505187))).map Grid.toRows)
private def box17503_2_gram73_run16 : Option (Grid 11) := box17503_2_gram73_run16Rows.map Grid.ofRows
private theorem box17503_2_gram73_run16_eq : (box17503_2_gram73_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276a97475a174a172a197817451a25121505187)) = box17503_2_gram73_run16 := by decide +kernel

private def box17503_2_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram73_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276a974))).map Grid.toRows)
private def box17503_2_gram73_run24 : Option (Grid 11) := box17503_2_gram73_run24Rows.map Grid.ofRows
private theorem box17503_2_gram73_run24_eq : (box17503_2_gram73_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0518742969276a974)) = box17503_2_gram73_run24 := by decide +kernel

private def box17503_2_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram73_run24.bind (run row17503Orientation.signs 3 0xa94292a142a1))).map Grid.toRows)
private def box17503_2_gram73_run32 : Option (Grid 11) := box17503_2_gram73_run32Rows.map Grid.ofRows
private theorem box17503_2_gram73_run32_eq : (box17503_2_gram73_run24.bind (run row17503Orientation.signs 3 0xa94292a142a1)) = box17503_2_gram73_run32 := by decide +kernel

private theorem box17503_2_gram73_run : box17503_2_gram71_right.bind (run row17503Orientation.signs 35 0xa94292a142a1a2514251a92121a0518742969276a97475a174a172a197817451a25121505187a087508791837083a07387a175a154a151a8938487a384a1a381438184318031) = box17503_2_gram73_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa94292a142a1a2514251a92121a0518742969276a97475a174a172a197817451a25121505187a087508791837083a07387a175a154a151a8938487a384a1a381438184318031 box17503_2_gram73_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa94292a142a1a2514251a92121a0518742969276a97475a174a172a197817451a25121505187a087508791837083a07387a175a154a1 box17503_2_gram73_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa94292a142a1a2514251a92121a0518742969276a97475a174a172a197817451a25121505187 box17503_2_gram73_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa94292a142a1a2514251a92121a0518742969276a974 box17503_2_gram73_run24_eq (box17503_2_gram73_run32_eq))))

def box17503_2_gram73 : Tree 11 := .close 35 0xa94292a142a1a2514251a92121a0518742969276a97475a174a172a197817451a25121505187a087508791837083a07387a175a154a151a8938487a384a1a381438184318031
private theorem box17503_2_gram73_checked : box17503_2_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram71_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram73_run (by decide +kernel)

def box17503_2_gram71 : Tree 11 := .split 3 0x518353a8a381 1 8 (170531361739392) box17503_2_gram72 box17503_2_gram73
private theorem box17503_2_gram71_checked : box17503_2_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram63_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram71_run box17503_2_gram71_left_eq box17503_2_gram71_right_eq box17503_2_gram72_checked box17503_2_gram73_checked

def box17503_2_gram63 : Tree 11 := .split 0 0x0 8 10 (-118038431887948) box17503_2_gram64 box17503_2_gram71
private theorem box17503_2_gram63_checked : box17503_2_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram59_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram63_run box17503_2_gram63_left_eq box17503_2_gram63_right_eq box17503_2_gram64_checked box17503_2_gram71_checked

def box17503_2_gram59 : Tree 11 := .split 1 0x8431 1 10 (14746568900760) box17503_2_gram60 box17503_2_gram63
private theorem box17503_2_gram59_checked : box17503_2_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram55_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram59_run box17503_2_gram59_left_eq box17503_2_gram59_right_eq box17503_2_gram60_checked box17503_2_gram63_checked

def box17503_2_gram55 : Tree 11 := .split 0 0x0 1 8 (145555394350447) box17503_2_gram56 box17503_2_gram59
private theorem box17503_2_gram55_checked : box17503_2_gram55.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram25_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram55_run box17503_2_gram55_left_eq box17503_2_gram55_right_eq box17503_2_gram56_checked box17503_2_gram59_checked

def box17503_2_gram25 : Tree 11 := .split 0 0x0 8 10 (-143861397634744) box17503_2_gram26 box17503_2_gram55
theorem box17503_2_gram25_checked : box17503_2_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram25_run box17503_2_gram25_left_eq box17503_2_gram25_right_eq box17503_2_gram26_checked box17503_2_gram55_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

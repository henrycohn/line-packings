module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram1367_run : box17503_13_gram1366_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1366_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1366_left

private def box17503_13_gram1367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1366_left 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1367_left : Option (Grid 11) := box17503_13_gram1367_leftRows.map Grid.ofRows
private theorem box17503_13_gram1367_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1366_left 0 0 1 10 (113591201807175) false = box17503_13_gram1367_left := by decide +kernel

private def box17503_13_gram1367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1366_left 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1367_right : Option (Grid 11) := box17503_13_gram1367_rightRows.map Grid.ofRows
private theorem box17503_13_gram1367_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1366_left 0 0 1 10 (113591201807175) true = box17503_13_gram1367_right := by decide +kernel

private theorem box17503_13_gram1368_run : box17503_13_gram1367_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1367_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1367_left

private def box17503_13_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1367_left 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1368_left : Option (Grid 11) := box17503_13_gram1368_leftRows.map Grid.ofRows
private theorem box17503_13_gram1368_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1367_left 0 0 8 10 (-88835589508002) false = box17503_13_gram1368_left := by decide +kernel

private def box17503_13_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1367_left 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1368_right : Option (Grid 11) := box17503_13_gram1368_rightRows.map Grid.ofRows
private theorem box17503_13_gram1368_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1367_left 0 0 8 10 (-88835589508002) true = box17503_13_gram1368_right := by decide +kernel

private def box17503_13_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1368_left.bind (run row17503Orientation.signs 4 0xa251a03151a8a381))).map Grid.toRows)
private def box17503_13_gram1369_run0 : Option (Grid 11) := box17503_13_gram1369_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1369_run0_eq : (box17503_13_gram1368_left.bind (run row17503Orientation.signs 4 0xa251a03151a8a381)) = box17503_13_gram1369_run0 := by decide +kernel

private theorem box17503_13_gram1369_run : box17503_13_gram1368_left.bind (run row17503Orientation.signs 4 0xa251a03151a8a381) = box17503_13_gram1369_run0 :=
  box17503_13_gram1369_run0_eq

private def box17503_13_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1369_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1369_left : Option (Grid 11) := box17503_13_gram1369_leftRows.map Grid.ofRows
private theorem box17503_13_gram1369_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1369_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1369_left := by decide +kernel

private def box17503_13_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1369_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1369_right : Option (Grid 11) := box17503_13_gram1369_rightRows.map Grid.ofRows
private theorem box17503_13_gram1369_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1369_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1369_right := by decide +kernel

private def box17503_13_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1369_left.bind (run row17503Orientation.signs 8 0xa09292a190a1a041a980a940409890a2905292a121a0a980a28582a0a2859084954354a143814081903182a053a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_13_gram1370_run0 : Option (Grid 11) := box17503_13_gram1370_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1370_run0_eq : (box17503_13_gram1369_left.bind (run row17503Orientation.signs 8 0xa09292a190a1a041a980a940409890a2905292a121a0a980a28582a0a2859084954354a143814081903182a053a850a89384918484a14381a0818031)) = box17503_13_gram1370_run0 := by decide +kernel

private def box17503_13_gram1370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1370_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a041a980a940409890a2905292a121a0a980a28582a0a2859084954354a143814081903182a0))).map Grid.toRows)
private def box17503_13_gram1370_run8 : Option (Grid 11) := box17503_13_gram1370_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1370_run8_eq : (box17503_13_gram1370_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a041a980a940409890a2905292a121a0a980a28582a0a2859084954354a143814081903182a0)) = box17503_13_gram1370_run8 := by decide +kernel

private def box17503_13_gram1370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1370_run8.bind (run row17503Orientation.signs 8 0xa09292a190a1a041a980a940409890a2905292a121a0a980a28582a0))).map Grid.toRows)
private def box17503_13_gram1370_run16 : Option (Grid 11) := box17503_13_gram1370_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1370_run16_eq : (box17503_13_gram1370_run8.bind (run row17503Orientation.signs 8 0xa09292a190a1a041a980a940409890a2905292a121a0a980a28582a0)) = box17503_13_gram1370_run16 := by decide +kernel

private def box17503_13_gram1370_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1370_run16.bind (run row17503Orientation.signs 6 0xa09292a190a1a041a980a940))).map Grid.toRows)
private def box17503_13_gram1370_run24 : Option (Grid 11) := box17503_13_gram1370_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1370_run24_eq : (box17503_13_gram1370_run16.bind (run row17503Orientation.signs 6 0xa09292a190a1a041a980a940)) = box17503_13_gram1370_run24 := by decide +kernel

private theorem box17503_13_gram1370_run : box17503_13_gram1369_left.bind (run row17503Orientation.signs 30 0xa09292a190a1a041a980a940409890a2905292a121a0a980a28582a0a2859084954354a143814081903182a053a850a89384918484a14381a0818031) = box17503_13_gram1370_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa09292a190a1a041a980a940409890a2905292a121a0a980a28582a0a2859084954354a143814081903182a053a850a89384918484a14381a0818031 box17503_13_gram1370_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa09292a190a1a041a980a940409890a2905292a121a0a980a28582a0a2859084954354a143814081903182a0 box17503_13_gram1370_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa09292a190a1a041a980a940409890a2905292a121a0a980a28582a0 box17503_13_gram1370_run16_eq (box17503_13_gram1370_run24_eq)))

def box17503_13_gram1370 : Tree 11 := .close 30 0xa09292a190a1a041a980a940409890a2905292a121a0a980a28582a0a2859084954354a143814081903182a053a850a89384918484a14381a0818031
private theorem box17503_13_gram1370_checked : box17503_13_gram1370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1369_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1370_run (by decide +kernel)

private def box17503_13_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1369_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859381438182a091a851a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram1371_run0 : Option (Grid 11) := box17503_13_gram1371_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1371_run0_eq : (box17503_13_gram1369_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859381438182a091a851a8918484a1a0818031)) = box17503_13_gram1371_run0 := by decide +kernel

private def box17503_13_gram1371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1371_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859381))).map Grid.toRows)
private def box17503_13_gram1371_run8 : Option (Grid 11) := box17503_13_gram1371_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1371_run8_eq : (box17503_13_gram1371_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a2859381)) = box17503_13_gram1371_run8 := by decide +kernel

private theorem box17503_13_gram1371_run : box17503_13_gram1369_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a2859381438182a091a851a8918484a1a0818031) = box17503_13_gram1371_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a2859381438182a091a851a8918484a1a0818031 box17503_13_gram1371_run0_eq (box17503_13_gram1371_run8_eq)

private def box17503_13_gram1371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1371_run8 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1371_left : Option (Grid 11) := box17503_13_gram1371_leftRows.map Grid.ofRows
private theorem box17503_13_gram1371_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1371_run8 0 0 1 10 (107402298732381) false = box17503_13_gram1371_left := by decide +kernel

private def box17503_13_gram1371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1371_run8 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1371_right : Option (Grid 11) := box17503_13_gram1371_rightRows.map Grid.ofRows
private theorem box17503_13_gram1371_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1371_run8 0 0 1 10 (107402298732381) true = box17503_13_gram1371_right := by decide +kernel

private def box17503_13_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1371_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918475a184a1))).map Grid.toRows)
private def box17503_13_gram1372_run0 : Option (Grid 11) := box17503_13_gram1372_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1372_run0_eq : (box17503_13_gram1371_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918475a184a1)) = box17503_13_gram1372_run0 := by decide +kernel

private def box17503_13_gram1372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1372_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_13_gram1372_run8 : Option (Grid 11) := box17503_13_gram1372_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1372_run8_eq : (box17503_13_gram1372_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_13_gram1372_run8 := by decide +kernel

private theorem box17503_13_gram1372_run : box17503_13_gram1371_left.bind (run row17503Orientation.signs 9 0x927697a192a1a981725121a0918475a184a1) = box17503_13_gram1372_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a981725121a0918475a184a1 box17503_13_gram1372_run0_eq (box17503_13_gram1372_run8_eq)

def box17503_13_gram1372 : Tree 11 := .close 9 0x927697a192a1a981725121a0918475a184a1
private theorem box17503_13_gram1372_checked : box17503_13_gram1372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1371_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1372_run (by decide +kernel)

private def box17503_13_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1371_right.bind (run row17503Orientation.signs 8 0xa5215120a21021a921a772969276a285a94397a192a1938143817251502182a021a091a851a850a89184a94375a184a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1373_run0 : Option (Grid 11) := box17503_13_gram1373_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1373_run0_eq : (box17503_13_gram1371_right.bind (run row17503Orientation.signs 8 0xa5215120a21021a921a772969276a285a94397a192a1938143817251502182a021a091a851a850a89184a94375a184a1a381a081a941)) = box17503_13_gram1373_run0 := by decide +kernel

private def box17503_13_gram1373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1373_run0.bind (run row17503Orientation.signs 8 0xa5215120a21021a921a772969276a285a94397a192a1938143817251502182a021a091a851a8))).map Grid.toRows)
private def box17503_13_gram1373_run8 : Option (Grid 11) := box17503_13_gram1373_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1373_run8_eq : (box17503_13_gram1373_run0.bind (run row17503Orientation.signs 8 0xa5215120a21021a921a772969276a285a94397a192a1938143817251502182a021a091a851a8)) = box17503_13_gram1373_run8 := by decide +kernel

private def box17503_13_gram1373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1373_run8.bind (run row17503Orientation.signs 8 0xa5215120a21021a921a772969276a285a94397a192a1))).map Grid.toRows)
private def box17503_13_gram1373_run16 : Option (Grid 11) := box17503_13_gram1373_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1373_run16_eq : (box17503_13_gram1373_run8.bind (run row17503Orientation.signs 8 0xa5215120a21021a921a772969276a285a94397a192a1)) = box17503_13_gram1373_run16 := by decide +kernel

private def box17503_13_gram1373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1373_run16.bind (run row17503Orientation.signs 3 0xa5215120a210))).map Grid.toRows)
private def box17503_13_gram1373_run24 : Option (Grid 11) := box17503_13_gram1373_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1373_run24_eq : (box17503_13_gram1373_run16.bind (run row17503Orientation.signs 3 0xa5215120a210)) = box17503_13_gram1373_run24 := by decide +kernel

private theorem box17503_13_gram1373_run : box17503_13_gram1371_right.bind (run row17503Orientation.signs 27 0xa5215120a21021a921a772969276a285a94397a192a1938143817251502182a021a091a851a850a89184a94375a184a1a381a081a941) = box17503_13_gram1373_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa5215120a21021a921a772969276a285a94397a192a1938143817251502182a021a091a851a850a89184a94375a184a1a381a081a941 box17503_13_gram1373_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa5215120a21021a921a772969276a285a94397a192a1938143817251502182a021a091a851a8 box17503_13_gram1373_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa5215120a21021a921a772969276a285a94397a192a1 box17503_13_gram1373_run16_eq (box17503_13_gram1373_run24_eq)))

def box17503_13_gram1373 : Tree 11 := .close 27 0xa5215120a21021a921a772969276a285a94397a192a1938143817251502182a021a091a851a850a89184a94375a184a1a381a081a941
private theorem box17503_13_gram1373_checked : box17503_13_gram1373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1371_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1373_run (by decide +kernel)

def box17503_13_gram1371 : Tree 11 := .split 14 0xa28582a0a28582a0a2859381438182a091a851a8918484a1a0818031 1 10 (107402298732381) box17503_13_gram1372 box17503_13_gram1373
private theorem box17503_13_gram1371_checked : box17503_13_gram1371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1369_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1371_run box17503_13_gram1371_left_eq box17503_13_gram1371_right_eq box17503_13_gram1372_checked box17503_13_gram1373_checked

def box17503_13_gram1369 : Tree 11 := .split 4 0xa251a03151a8a381 1 8 (164169362333132) box17503_13_gram1370 box17503_13_gram1371
private theorem box17503_13_gram1369_checked : box17503_13_gram1369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1368_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1369_run box17503_13_gram1369_left_eq box17503_13_gram1369_right_eq box17503_13_gram1370_checked box17503_13_gram1371_checked

private def box17503_13_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1368_right.bind (run row17503Orientation.signs 7 0x74a1745175a154a1a25191a851a8))).map Grid.toRows)
private def box17503_13_gram1374_run0 : Option (Grid 11) := box17503_13_gram1374_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1374_run0_eq : (box17503_13_gram1368_right.bind (run row17503Orientation.signs 7 0x74a1745175a154a1a25191a851a8)) = box17503_13_gram1374_run0 := by decide +kernel

private theorem box17503_13_gram1374_run : box17503_13_gram1368_right.bind (run row17503Orientation.signs 7 0x74a1745175a154a1a25191a851a8) = box17503_13_gram1374_run0 :=
  box17503_13_gram1374_run0_eq

private def box17503_13_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1374_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1374_left : Option (Grid 11) := box17503_13_gram1374_leftRows.map Grid.ofRows
private theorem box17503_13_gram1374_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1374_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1374_left := by decide +kernel

private def box17503_13_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1374_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1374_right : Option (Grid 11) := box17503_13_gram1374_rightRows.map Grid.ofRows
private theorem box17503_13_gram1374_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1374_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1374_right := by decide +kernel

private def box17503_13_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1374_left.bind (run row17503Orientation.signs 8 0x21977296927697a4976292a172a121a0a9207296a2859285905292a182a021a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1375_run0 : Option (Grid 11) := box17503_13_gram1375_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1375_run0_eq : (box17503_13_gram1374_left.bind (run row17503Orientation.signs 8 0x21977296927697a4976292a172a121a0a9207296a2859285905292a182a021a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031)) = box17503_13_gram1375_run0 := by decide +kernel

private def box17503_13_gram1375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1375_run0.bind (run row17503Orientation.signs 8 0x21977296927697a4976292a172a121a0a9207296a2859285905292a182a021a0a2859084954354a1a981938143814081903182a053a8))).map Grid.toRows)
private def box17503_13_gram1375_run8 : Option (Grid 11) := box17503_13_gram1375_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1375_run8_eq : (box17503_13_gram1375_run0.bind (run row17503Orientation.signs 8 0x21977296927697a4976292a172a121a0a9207296a2859285905292a182a021a0a2859084954354a1a981938143814081903182a053a8)) = box17503_13_gram1375_run8 := by decide +kernel

private def box17503_13_gram1375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1375_run8.bind (run row17503Orientation.signs 8 0x21977296927697a4976292a172a121a0a9207296a2859285905292a182a021a0a28590849543))).map Grid.toRows)
private def box17503_13_gram1375_run16 : Option (Grid 11) := box17503_13_gram1375_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1375_run16_eq : (box17503_13_gram1375_run8.bind (run row17503Orientation.signs 8 0x21977296927697a4976292a172a121a0a9207296a2859285905292a182a021a0a28590849543)) = box17503_13_gram1375_run16 := by decide +kernel

private def box17503_13_gram1375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1375_run16.bind (run row17503Orientation.signs 8 0x21977296927697a4976292a172a121a0a9207296a285))).map Grid.toRows)
private def box17503_13_gram1375_run24 : Option (Grid 11) := box17503_13_gram1375_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1375_run24_eq : (box17503_13_gram1375_run16.bind (run row17503Orientation.signs 8 0x21977296927697a4976292a172a121a0a9207296a285)) = box17503_13_gram1375_run24 := by decide +kernel

private def box17503_13_gram1375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1375_run24.bind (run row17503Orientation.signs 3 0x219772969276))).map Grid.toRows)
private def box17503_13_gram1375_run32 : Option (Grid 11) := box17503_13_gram1375_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1375_run32_eq : (box17503_13_gram1375_run24.bind (run row17503Orientation.signs 3 0x219772969276)) = box17503_13_gram1375_run32 := by decide +kernel

private theorem box17503_13_gram1375_run : box17503_13_gram1374_left.bind (run row17503Orientation.signs 35 0x21977296927697a4976292a172a121a0a9207296a2859285905292a182a021a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031) = box17503_13_gram1375_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21977296927697a4976292a172a121a0a9207296a2859285905292a182a021a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031 box17503_13_gram1375_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21977296927697a4976292a172a121a0a9207296a2859285905292a182a021a0a2859084954354a1a981938143814081903182a053a8 box17503_13_gram1375_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21977296927697a4976292a172a121a0a9207296a2859285905292a182a021a0a28590849543 box17503_13_gram1375_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21977296927697a4976292a172a121a0a9207296a285 box17503_13_gram1375_run24_eq (box17503_13_gram1375_run32_eq))))

def box17503_13_gram1375 : Tree 11 := .close 35 0x21977296927697a4976292a172a121a0a9207296a2859285905292a182a021a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_13_gram1375_checked : box17503_13_gram1375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1374_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1375_run (by decide +kernel)

private def box17503_13_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1374_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0954393814381a251903121a053a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1376_run0 : Option (Grid 11) := box17503_13_gram1376_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1376_run0_eq : (box17503_13_gram1374_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0954393814381a251903121a053a891a851a850a8918484a1a3819381a0818031)) = box17503_13_gram1376_run0 := by decide +kernel

private def box17503_13_gram1376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1376_run0.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0954393814381a251903121a053a891a8))).map Grid.toRows)
private def box17503_13_gram1376_run8 : Option (Grid 11) := box17503_13_gram1376_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1376_run8_eq : (box17503_13_gram1376_run0.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a0954393814381a251903121a053a891a8)) = box17503_13_gram1376_run8 := by decide +kernel

private def box17503_13_gram1376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1376_run8.bind (run row17503Orientation.signs 5 0x21a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1376_run16 : Option (Grid 11) := box17503_13_gram1376_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1376_run16_eq : (box17503_13_gram1376_run8.bind (run row17503Orientation.signs 5 0x21a0a28582a0a28582a0)) = box17503_13_gram1376_run16 := by decide +kernel

private theorem box17503_13_gram1376_run : box17503_13_gram1374_right.bind (run row17503Orientation.signs 21 0x21a0a28582a0a28582a0954393814381a251903121a053a891a851a850a8918484a1a3819381a0818031) = box17503_13_gram1376_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a0a28582a0a28582a0954393814381a251903121a053a891a851a850a8918484a1a3819381a0818031 box17503_13_gram1376_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a0a28582a0a28582a0954393814381a251903121a053a891a8 box17503_13_gram1376_run8_eq (box17503_13_gram1376_run16_eq))

private def box17503_13_gram1376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1376_run16 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1376_left : Option (Grid 11) := box17503_13_gram1376_leftRows.map Grid.ofRows
private theorem box17503_13_gram1376_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1376_run16 0 0 1 10 (107402298732381) false = box17503_13_gram1376_left := by decide +kernel

private def box17503_13_gram1376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1376_run16 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1376_right : Option (Grid 11) := box17503_13_gram1376_rightRows.map Grid.ofRows
private theorem box17503_13_gram1376_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1376_run16 0 0 1 10 (107402298732381) true = box17503_13_gram1376_right := by decide +kernel

private def box17503_13_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1376_left.bind (run row17503Orientation.signs 8 0x8094905292a121a0a94050a8918490849543905284a154a192a140a1a981a08121a0))).map Grid.toRows)
private def box17503_13_gram1377_run0 : Option (Grid 11) := box17503_13_gram1377_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1377_run0_eq : (box17503_13_gram1376_left.bind (run row17503Orientation.signs 8 0x8094905292a121a0a94050a8918490849543905284a154a192a140a1a981a08121a0)) = box17503_13_gram1377_run0 := by decide +kernel

private def box17503_13_gram1377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1377_run0.bind (run row17503Orientation.signs 8 0x8094905292a121a0a94050a8918490849543))).map Grid.toRows)
private def box17503_13_gram1377_run8 : Option (Grid 11) := box17503_13_gram1377_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1377_run8_eq : (box17503_13_gram1377_run0.bind (run row17503Orientation.signs 8 0x8094905292a121a0a94050a8918490849543)) = box17503_13_gram1377_run8 := by decide +kernel

private def box17503_13_gram1377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1377_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_13_gram1377_run16 : Option (Grid 11) := box17503_13_gram1377_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1377_run16_eq : (box17503_13_gram1377_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_13_gram1377_run16 := by decide +kernel

private theorem box17503_13_gram1377_run : box17503_13_gram1376_left.bind (run row17503Orientation.signs 17 0x8094905292a121a0a94050a8918490849543905284a154a192a140a1a981a08121a0) = box17503_13_gram1377_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a121a0a94050a8918490849543905284a154a192a140a1a981a08121a0 box17503_13_gram1377_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a121a0a94050a8918490849543 box17503_13_gram1377_run8_eq (box17503_13_gram1377_run16_eq))

def box17503_13_gram1377 : Tree 11 := .close 17 0x8094905292a121a0a94050a8918490849543905284a154a192a140a1a981a08121a0
private theorem box17503_13_gram1377_checked : box17503_13_gram1377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1376_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1377_run (by decide +kernel)

private def box17503_13_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1376_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94091849084905284a192a140a1a981))).map Grid.toRows)
private def box17503_13_gram1378_run0 : Option (Grid 11) := box17503_13_gram1378_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1378_run0_eq : (box17503_13_gram1376_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94091849084905284a192a140a1a981)) = box17503_13_gram1378_run0 := by decide +kernel

private def box17503_13_gram1378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1378_run0.bind (run row17503Orientation.signs 4 0x927697a192a17251))).map Grid.toRows)
private def box17503_13_gram1378_run8 : Option (Grid 11) := box17503_13_gram1378_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1378_run8_eq : (box17503_13_gram1378_run0.bind (run row17503Orientation.signs 4 0x927697a192a17251)) = box17503_13_gram1378_run8 := by decide +kernel

private theorem box17503_13_gram1378_run : box17503_13_gram1376_right.bind (run row17503Orientation.signs 12 0x927697a192a17251a94091849084905284a192a140a1a981) = box17503_13_gram1378_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a17251a94091849084905284a192a140a1a981 box17503_13_gram1378_run0_eq (box17503_13_gram1378_run8_eq)

def box17503_13_gram1378 : Tree 11 := .close 12 0x927697a192a17251a94091849084905284a192a140a1a981
private theorem box17503_13_gram1378_checked : box17503_13_gram1378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1376_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1378_run (by decide +kernel)

def box17503_13_gram1376 : Tree 11 := .split 21 0x21a0a28582a0a28582a0954393814381a251903121a053a891a851a850a8918484a1a3819381a0818031 1 10 (107402298732381) box17503_13_gram1377 box17503_13_gram1378
private theorem box17503_13_gram1376_checked : box17503_13_gram1376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1374_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1376_run box17503_13_gram1376_left_eq box17503_13_gram1376_right_eq box17503_13_gram1377_checked box17503_13_gram1378_checked

def box17503_13_gram1374 : Tree 11 := .split 7 0x74a1745175a154a1a25191a851a8 1 8 (164169362333132) box17503_13_gram1375 box17503_13_gram1376
private theorem box17503_13_gram1374_checked : box17503_13_gram1374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1368_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1374_run box17503_13_gram1374_left_eq box17503_13_gram1374_right_eq box17503_13_gram1375_checked box17503_13_gram1376_checked

def box17503_13_gram1368 : Tree 11 := .split 0 0x0 8 10 (-88835589508002) box17503_13_gram1369 box17503_13_gram1374
private theorem box17503_13_gram1368_checked : box17503_13_gram1368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1367_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1368_run box17503_13_gram1368_left_eq box17503_13_gram1368_right_eq box17503_13_gram1369_checked box17503_13_gram1374_checked

private def box17503_13_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1367_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_13_gram1379_run0 : Option (Grid 11) := box17503_13_gram1379_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1379_run0_eq : (box17503_13_gram1367_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_13_gram1379_run0 := by decide +kernel

private theorem box17503_13_gram1379_run : box17503_13_gram1367_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_13_gram1379_run0 :=
  box17503_13_gram1379_run0_eq

private def box17503_13_gram1379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1379_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1379_left : Option (Grid 11) := box17503_13_gram1379_leftRows.map Grid.ofRows
private theorem box17503_13_gram1379_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1379_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1379_left := by decide +kernel

private def box17503_13_gram1379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1379_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1379_right : Option (Grid 11) := box17503_13_gram1379_rightRows.map Grid.ofRows
private theorem box17503_13_gram1379_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1379_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1379_right := by decide +kernel

private def box17503_13_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1379_left.bind (run row17503Orientation.signs 6 0x90319381a941a03191a8a381))).map Grid.toRows)
private def box17503_13_gram1380_run0 : Option (Grid 11) := box17503_13_gram1380_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1380_run0_eq : (box17503_13_gram1379_left.bind (run row17503Orientation.signs 6 0x90319381a941a03191a8a381)) = box17503_13_gram1380_run0 := by decide +kernel

private theorem box17503_13_gram1380_run : box17503_13_gram1379_left.bind (run row17503Orientation.signs 6 0x90319381a941a03191a8a381) = box17503_13_gram1380_run0 :=
  box17503_13_gram1380_run0_eq

private def box17503_13_gram1380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1380_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1380_left : Option (Grid 11) := box17503_13_gram1380_leftRows.map Grid.ofRows
private theorem box17503_13_gram1380_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1380_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1380_left := by decide +kernel

private def box17503_13_gram1380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1380_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1380_right : Option (Grid 11) := box17503_13_gram1380_rightRows.map Grid.ofRows
private theorem box17503_13_gram1380_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1380_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1380_right := by decide +kernel

private def box17503_13_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1380_left.bind (run row17503Orientation.signs 8 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0a28582a0a28582a09084a943954354a1938143814081a251a98053a851a850a89184908484a190a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1381_run0 : Option (Grid 11) := box17503_13_gram1381_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1381_run0_eq : (box17503_13_gram1380_left.bind (run row17503Orientation.signs 8 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0a28582a0a28582a09084a943954354a1938143814081a251a98053a851a850a89184908484a190a140a1a381a0818031)) = box17503_13_gram1381_run0 := by decide +kernel

private def box17503_13_gram1381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1381_run0.bind (run row17503Orientation.signs 8 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0a28582a0a28582a09084a943954354a1938143814081a251a98053a851a850a8))).map Grid.toRows)
private def box17503_13_gram1381_run8 : Option (Grid 11) := box17503_13_gram1381_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1381_run8_eq : (box17503_13_gram1381_run0.bind (run row17503Orientation.signs 8 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0a28582a0a28582a09084a943954354a1938143814081a251a98053a851a850a8)) = box17503_13_gram1381_run8 := by decide +kernel

private def box17503_13_gram1381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1381_run8.bind (run row17503Orientation.signs 8 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0a28582a0a28582a09084a943954354a1))).map Grid.toRows)
private def box17503_13_gram1381_run16 : Option (Grid 11) := box17503_13_gram1381_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1381_run16_eq : (box17503_13_gram1381_run8.bind (run row17503Orientation.signs 8 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0a28582a0a28582a09084a943954354a1)) = box17503_13_gram1381_run16 := by decide +kernel

private def box17503_13_gram1381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1381_run16.bind (run row17503Orientation.signs 8 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0))).map Grid.toRows)
private def box17503_13_gram1381_run24 : Option (Grid 11) := box17503_13_gram1381_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1381_run24_eq : (box17503_13_gram1381_run16.bind (run row17503Orientation.signs 8 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0)) = box17503_13_gram1381_run24 := by decide +kernel

private def box17503_13_gram1381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1381_run24.bind (run row17503Orientation.signs 6 0x908490a2a9418490918090a2))).map Grid.toRows)
private def box17503_13_gram1381_run32 : Option (Grid 11) := box17503_13_gram1381_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1381_run32_eq : (box17503_13_gram1381_run24.bind (run row17503Orientation.signs 6 0x908490a2a9418490918090a2)) = box17503_13_gram1381_run32 := by decide +kernel

private theorem box17503_13_gram1381_run : box17503_13_gram1380_left.bind (run row17503Orientation.signs 38 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0a28582a0a28582a09084a943954354a1938143814081a251a98053a851a850a89184908484a190a140a1a381a0818031) = box17503_13_gram1381_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0a28582a0a28582a09084a943954354a1938143814081a251a98053a851a850a89184908484a190a140a1a381a0818031 box17503_13_gram1381_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0a28582a0a28582a09084a943954354a1938143814081a251a98053a851a850a8 box17503_13_gram1381_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0a28582a0a28582a09084a943954354a1 box17503_13_gram1381_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0 box17503_13_gram1381_run24_eq (box17503_13_gram1381_run32_eq))))

def box17503_13_gram1381 : Tree 11 := .close 38 0x908490a2a9418490918090a2905292a1a941918091a2905292a121a0a28582a0a28582a09084a943954354a1938143814081a251a98053a851a850a89184908484a190a140a1a381a0818031
private theorem box17503_13_gram1381_checked : box17503_13_gram1381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1380_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1381_run (by decide +kernel)

private def box17503_13_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1380_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25191a851a8a0818031))).map Grid.toRows)
private def box17503_13_gram1382_run0 : Option (Grid 11) := box17503_13_gram1382_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1382_run0_eq : (box17503_13_gram1380_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25191a851a8a0818031)) = box17503_13_gram1382_run0 := by decide +kernel

private def box17503_13_gram1382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1382_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_13_gram1382_run8 : Option (Grid 11) := box17503_13_gram1382_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1382_run8_eq : (box17503_13_gram1382_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_13_gram1382_run8 := by decide +kernel

private theorem box17503_13_gram1382_run : box17503_13_gram1380_right.bind (run row17503Orientation.signs 9 0xa25121a0a25121a0a25191a851a8a0818031) = box17503_13_gram1382_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a25191a851a8a0818031 box17503_13_gram1382_run0_eq (box17503_13_gram1382_run8_eq)

private def box17503_13_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1382_run8 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1382_left : Option (Grid 11) := box17503_13_gram1382_leftRows.map Grid.ofRows
private theorem box17503_13_gram1382_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1382_run8 0 0 1 10 (119780104881968) false = box17503_13_gram1382_left := by decide +kernel

private def box17503_13_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1382_run8 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1382_right : Option (Grid 11) := box17503_13_gram1382_rightRows.map Grid.ofRows
private theorem box17503_13_gram1382_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1382_run8 0 0 1 10 (119780104881968) true = box17503_13_gram1382_right := by decide +kernel

private def box17503_13_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1382_left.bind (run row17503Orientation.signs 8 0x954375a154a19381438182a051a8918487a384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1383_run0 : Option (Grid 11) := box17503_13_gram1383_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1383_run0_eq : (box17503_13_gram1382_left.bind (run row17503Orientation.signs 8 0x954375a154a19381438182a051a8918487a384a1a381a081a25121a0)) = box17503_13_gram1383_run0 := by decide +kernel

private def box17503_13_gram1383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1383_run0.bind (run row17503Orientation.signs 6 0x954375a154a19381438182a0))).map Grid.toRows)
private def box17503_13_gram1383_run8 : Option (Grid 11) := box17503_13_gram1383_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1383_run8_eq : (box17503_13_gram1383_run0.bind (run row17503Orientation.signs 6 0x954375a154a19381438182a0)) = box17503_13_gram1383_run8 := by decide +kernel

private theorem box17503_13_gram1383_run : box17503_13_gram1382_left.bind (run row17503Orientation.signs 14 0x954375a154a19381438182a051a8918487a384a1a381a081a25121a0) = box17503_13_gram1383_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x954375a154a19381438182a051a8918487a384a1a381a081a25121a0 box17503_13_gram1383_run0_eq (box17503_13_gram1383_run8_eq)

private def box17503_13_gram1383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1383_run8 0 0 8 10 (-95024492582796) false).map Grid.toRows)
private def box17503_13_gram1383_left : Option (Grid 11) := box17503_13_gram1383_leftRows.map Grid.ofRows
private theorem box17503_13_gram1383_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1383_run8 0 0 8 10 (-95024492582796) false = box17503_13_gram1383_left := by decide +kernel

private def box17503_13_gram1383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1383_run8 0 0 8 10 (-95024492582796) true).map Grid.toRows)
private def box17503_13_gram1383_right : Option (Grid 11) := box17503_13_gram1383_rightRows.map Grid.ofRows
private theorem box17503_13_gram1383_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1383_run8 0 0 8 10 (-95024492582796) true = box17503_13_gram1383_right := by decide +kernel

private def box17503_13_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1383_left.bind (run row17503Orientation.signs 8 0xa9219180a9402130321032a921a993a840989276a94390a2905297a192a193814381a2517251a94121a091a851a850a8a28591849084718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1384_run0 : Option (Grid 11) := box17503_13_gram1384_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1384_run0_eq : (box17503_13_gram1383_left.bind (run row17503Orientation.signs 8 0xa9219180a9402130321032a921a993a840989276a94390a2905297a192a193814381a2517251a94121a091a851a850a8a28591849084718387a184a140a1a381a081)) = box17503_13_gram1384_run0 := by decide +kernel

private def box17503_13_gram1384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1384_run0.bind (run row17503Orientation.signs 8 0xa9219180a9402130321032a921a993a840989276a94390a2905297a192a193814381a2517251a94121a091a851a850a8a285))).map Grid.toRows)
private def box17503_13_gram1384_run8 : Option (Grid 11) := box17503_13_gram1384_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1384_run8_eq : (box17503_13_gram1384_run0.bind (run row17503Orientation.signs 8 0xa9219180a9402130321032a921a993a840989276a94390a2905297a192a193814381a2517251a94121a091a851a850a8a285)) = box17503_13_gram1384_run8 := by decide +kernel

private def box17503_13_gram1384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1384_run8.bind (run row17503Orientation.signs 8 0xa9219180a9402130321032a921a993a840989276a94390a2905297a192a193814381))).map Grid.toRows)
private def box17503_13_gram1384_run16 : Option (Grid 11) := box17503_13_gram1384_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1384_run16_eq : (box17503_13_gram1384_run8.bind (run row17503Orientation.signs 8 0xa9219180a9402130321032a921a993a840989276a94390a2905297a192a193814381)) = box17503_13_gram1384_run16 := by decide +kernel

private def box17503_13_gram1384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1384_run16.bind (run row17503Orientation.signs 8 0xa9219180a9402130321032a921a993a84098))).map Grid.toRows)
private def box17503_13_gram1384_run24 : Option (Grid 11) := box17503_13_gram1384_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1384_run24_eq : (box17503_13_gram1384_run16.bind (run row17503Orientation.signs 8 0xa9219180a9402130321032a921a993a84098)) = box17503_13_gram1384_run24 := by decide +kernel

private def box17503_13_gram1384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1384_run24.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_13_gram1384_run32 : Option (Grid 11) := box17503_13_gram1384_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1384_run32_eq : (box17503_13_gram1384_run24.bind (run row17503Orientation.signs 1 0xa921)) = box17503_13_gram1384_run32 := by decide +kernel

private theorem box17503_13_gram1384_run : box17503_13_gram1383_left.bind (run row17503Orientation.signs 33 0xa9219180a9402130321032a921a993a840989276a94390a2905297a192a193814381a2517251a94121a091a851a850a8a28591849084718387a184a140a1a381a081) = box17503_13_gram1384_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa9219180a9402130321032a921a993a840989276a94390a2905297a192a193814381a2517251a94121a091a851a850a8a28591849084718387a184a140a1a381a081 box17503_13_gram1384_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa9219180a9402130321032a921a993a840989276a94390a2905297a192a193814381a2517251a94121a091a851a850a8a285 box17503_13_gram1384_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa9219180a9402130321032a921a993a840989276a94390a2905297a192a193814381 box17503_13_gram1384_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa9219180a9402130321032a921a993a84098 box17503_13_gram1384_run24_eq (box17503_13_gram1384_run32_eq))))

def box17503_13_gram1384 : Tree 11 := .close 33 0xa9219180a9402130321032a921a993a840989276a94390a2905297a192a193814381a2517251a94121a091a851a850a8a28591849084718387a184a140a1a381a081
private theorem box17503_13_gram1384_checked : box17503_13_gram1384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1383_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1384_run (by decide +kernel)

private def box17503_13_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1383_right.bind (run row17503Orientation.signs 8 0x429882a7729692768295a2859543976297a154a192a142a14381a2517251425182a021a093a853a851a8a285918487a3a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1385_run0 : Option (Grid 11) := box17503_13_gram1385_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1385_run0_eq : (box17503_13_gram1383_right.bind (run row17503Orientation.signs 8 0x429882a7729692768295a2859543976297a154a192a142a14381a2517251425182a021a093a853a851a8a285918487a3a94384a1a381a08182a0)) = box17503_13_gram1385_run0 := by decide +kernel

private def box17503_13_gram1385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1385_run0.bind (run row17503Orientation.signs 8 0x429882a7729692768295a2859543976297a154a192a142a14381a2517251425182a021a093a853a851a8))).map Grid.toRows)
private def box17503_13_gram1385_run8 : Option (Grid 11) := box17503_13_gram1385_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1385_run8_eq : (box17503_13_gram1385_run0.bind (run row17503Orientation.signs 8 0x429882a7729692768295a2859543976297a154a192a142a14381a2517251425182a021a093a853a851a8)) = box17503_13_gram1385_run8 := by decide +kernel

private def box17503_13_gram1385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1385_run8.bind (run row17503Orientation.signs 8 0x429882a7729692768295a2859543976297a154a192a142a14381))).map Grid.toRows)
private def box17503_13_gram1385_run16 : Option (Grid 11) := box17503_13_gram1385_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1385_run16_eq : (box17503_13_gram1385_run8.bind (run row17503Orientation.signs 8 0x429882a7729692768295a2859543976297a154a192a142a14381)) = box17503_13_gram1385_run16 := by decide +kernel

private def box17503_13_gram1385_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1385_run16.bind (run row17503Orientation.signs 5 0x429882a7729692768295))).map Grid.toRows)
private def box17503_13_gram1385_run24 : Option (Grid 11) := box17503_13_gram1385_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1385_run24_eq : (box17503_13_gram1385_run16.bind (run row17503Orientation.signs 5 0x429882a7729692768295)) = box17503_13_gram1385_run24 := by decide +kernel

private theorem box17503_13_gram1385_run : box17503_13_gram1383_right.bind (run row17503Orientation.signs 29 0x429882a7729692768295a2859543976297a154a192a142a14381a2517251425182a021a093a853a851a8a285918487a3a94384a1a381a08182a0) = box17503_13_gram1385_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x429882a7729692768295a2859543976297a154a192a142a14381a2517251425182a021a093a853a851a8a285918487a3a94384a1a381a08182a0 box17503_13_gram1385_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x429882a7729692768295a2859543976297a154a192a142a14381a2517251425182a021a093a853a851a8 box17503_13_gram1385_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x429882a7729692768295a2859543976297a154a192a142a14381 box17503_13_gram1385_run16_eq (box17503_13_gram1385_run24_eq)))

def box17503_13_gram1385 : Tree 11 := .close 29 0x429882a7729692768295a2859543976297a154a192a142a14381a2517251425182a021a093a853a851a8a285918487a3a94384a1a381a08182a0
private theorem box17503_13_gram1385_checked : box17503_13_gram1385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1383_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1385_run (by decide +kernel)

def box17503_13_gram1383 : Tree 11 := .split 14 0x954375a154a19381438182a051a8918487a384a1a381a081a25121a0 8 10 (-95024492582796) box17503_13_gram1384 box17503_13_gram1385
private theorem box17503_13_gram1383_checked : box17503_13_gram1383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1382_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1383_run box17503_13_gram1383_left_eq box17503_13_gram1383_right_eq box17503_13_gram1384_checked box17503_13_gram1385_checked

private def box17503_13_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1382_right.bind (run row17503Orientation.signs 5 0x9381438191a487a184a1))).map Grid.toRows)
private def box17503_13_gram1386_run0 : Option (Grid 11) := box17503_13_gram1386_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1386_run0_eq : (box17503_13_gram1382_right.bind (run row17503Orientation.signs 5 0x9381438191a487a184a1)) = box17503_13_gram1386_run0 := by decide +kernel

private theorem box17503_13_gram1386_run : box17503_13_gram1382_right.bind (run row17503Orientation.signs 5 0x9381438191a487a184a1) = box17503_13_gram1386_run0 :=
  box17503_13_gram1386_run0_eq

private def box17503_13_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1386_run0 0 0 8 10 (-95024492582796) false).map Grid.toRows)
private def box17503_13_gram1386_left : Option (Grid 11) := box17503_13_gram1386_leftRows.map Grid.ofRows
private theorem box17503_13_gram1386_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1386_run0 0 0 8 10 (-95024492582796) false = box17503_13_gram1386_left := by decide +kernel

private def box17503_13_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1386_run0 0 0 8 10 (-95024492582796) true).map Grid.toRows)
private def box17503_13_gram1386_right : Option (Grid 11) := box17503_13_gram1386_rightRows.map Grid.ofRows
private theorem box17503_13_gram1386_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1386_run0 0 0 8 10 (-95024492582796) true = box17503_13_gram1386_right := by decide +kernel

private def box17503_13_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1386_left.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a192a1a251725132512130321071839543504387a175a154a13251a94121a053a891a851a887a3718387a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1387_run0 : Option (Grid 11) := box17503_13_gram1387_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1387_run0_eq : (box17503_13_gram1386_left.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a192a1a251725132512130321071839543504387a175a154a13251a94121a053a891a851a887a3718387a140a1a381a081)) = box17503_13_gram1387_run0 := by decide +kernel

private def box17503_13_gram1387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1387_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a192a1a251725132512130321071839543504387a175a154a13251a94121a053a8))).map Grid.toRows)
private def box17503_13_gram1387_run8 : Option (Grid 11) := box17503_13_gram1387_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1387_run8_eq : (box17503_13_gram1387_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a192a1a251725132512130321071839543504387a175a154a13251a94121a053a8)) = box17503_13_gram1387_run8 := by decide +kernel

private def box17503_13_gram1387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1387_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a192a1a251725132512130321071839543))).map Grid.toRows)
private def box17503_13_gram1387_run16 : Option (Grid 11) := box17503_13_gram1387_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1387_run16_eq : (box17503_13_gram1387_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a192a1a251725132512130321071839543)) = box17503_13_gram1387_run16 := by decide +kernel

private def box17503_13_gram1387_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1387_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a1))).map Grid.toRows)
private def box17503_13_gram1387_run24 : Option (Grid 11) := box17503_13_gram1387_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1387_run24_eq : (box17503_13_gram1387_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a1)) = box17503_13_gram1387_run24 := by decide +kernel

private def box17503_13_gram1387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1387_run24.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a25172513251))).map Grid.toRows)
private def box17503_13_gram1387_run32 : Option (Grid 11) := box17503_13_gram1387_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1387_run32_eq : (box17503_13_gram1387_run24.bind (run row17503Orientation.signs 8 0x2176619464536592637292a1a25172513251)) = box17503_13_gram1387_run32 := by decide +kernel

private def box17503_13_gram1387_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1387_run32.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_13_gram1387_run40 : Option (Grid 11) := box17503_13_gram1387_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1387_run40_eq : (box17503_13_gram1387_run32.bind (run row17503Orientation.signs 1 0x2176)) = box17503_13_gram1387_run40 := by decide +kernel

private theorem box17503_13_gram1387_run : box17503_13_gram1386_left.bind (run row17503Orientation.signs 41 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a192a1a251725132512130321071839543504387a175a154a13251a94121a053a891a851a887a3718387a140a1a381a081) = box17503_13_gram1387_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a192a1a251725132512130321071839543504387a175a154a13251a94121a053a891a851a887a3718387a140a1a381a081 box17503_13_gram1387_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a192a1a251725132512130321071839543504387a175a154a13251a94121a053a8 box17503_13_gram1387_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a192a1a251725132512130321071839543 box17503_13_gram1387_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a1 box17503_13_gram1387_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x2176619464536592637292a1a25172513251 box17503_13_gram1387_run32_eq (box17503_13_gram1387_run40_eq)))))

def box17503_13_gram1387 : Tree 11 := .close 41 0x2176619464536592637292a1a2517251325121306120321072969762605297a175a192a1a251725132512130321071839543504387a175a154a13251a94121a053a891a851a887a3718387a140a1a381a081
private theorem box17503_13_gram1387_checked : box17503_13_gram1387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1386_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1387_run (by decide +kernel)

private def box17503_13_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1386_right.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a1a2517251502121a097a8a285a943954375a154a1438182a093a891a851a850a89184908487a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1388_run0 : Option (Grid 11) := box17503_13_gram1388_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1388_run0_eq : (box17503_13_gram1386_right.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a1a2517251502121a097a8a285a943954375a154a1438182a093a891a851a850a89184908487a3a94384a140a1a381a081a25121a0)) = box17503_13_gram1388_run0 := by decide +kernel

private def box17503_13_gram1388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1388_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a1a2517251502121a097a8a285a943954375a154a1438182a093a891a851a850a891849084))).map Grid.toRows)
private def box17503_13_gram1388_run8 : Option (Grid 11) := box17503_13_gram1388_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1388_run8_eq : (box17503_13_gram1388_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a1a2517251502121a097a8a285a943954375a154a1438182a093a891a851a850a891849084)) = box17503_13_gram1388_run8 := by decide +kernel

private def box17503_13_gram1388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1388_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a1a2517251502121a097a8a285a943954375a154a1))).map Grid.toRows)
private def box17503_13_gram1388_run16 : Option (Grid 11) := box17503_13_gram1388_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1388_run16_eq : (box17503_13_gram1388_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a1a2517251502121a097a8a285a943954375a154a1)) = box17503_13_gram1388_run16 := by decide +kernel

private def box17503_13_gram1388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1388_run16.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a1a2517251))).map Grid.toRows)
private def box17503_13_gram1388_run24 : Option (Grid 11) := box17503_13_gram1388_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1388_run24_eq : (box17503_13_gram1388_run16.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927690a2905292a1a2517251)) = box17503_13_gram1388_run24 := by decide +kernel

private def box17503_13_gram1388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1388_run24.bind (run row17503Orientation.signs 4 0x809490a2a941a041))).map Grid.toRows)
private def box17503_13_gram1388_run32 : Option (Grid 11) := box17503_13_gram1388_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1388_run32_eq : (box17503_13_gram1388_run24.bind (run row17503Orientation.signs 4 0x809490a2a941a041)) = box17503_13_gram1388_run32 := by decide +kernel

private theorem box17503_13_gram1388_run : box17503_13_gram1386_right.bind (run row17503Orientation.signs 36 0x809490a2a941a04191804098927690a2905292a1a2517251502121a097a8a285a943954375a154a1438182a093a891a851a850a89184908487a3a94384a140a1a381a081a25121a0) = box17503_13_gram1388_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x809490a2a941a04191804098927690a2905292a1a2517251502121a097a8a285a943954375a154a1438182a093a891a851a850a89184908487a3a94384a140a1a381a081a25121a0 box17503_13_gram1388_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x809490a2a941a04191804098927690a2905292a1a2517251502121a097a8a285a943954375a154a1438182a093a891a851a850a891849084 box17503_13_gram1388_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2a941a04191804098927690a2905292a1a2517251502121a097a8a285a943954375a154a1 box17503_13_gram1388_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2a941a04191804098927690a2905292a1a2517251 box17503_13_gram1388_run24_eq (box17503_13_gram1388_run32_eq))))

def box17503_13_gram1388 : Tree 11 := .close 36 0x809490a2a941a04191804098927690a2905292a1a2517251502121a097a8a285a943954375a154a1438182a093a891a851a850a89184908487a3a94384a140a1a381a081a25121a0
private theorem box17503_13_gram1388_checked : box17503_13_gram1388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1386_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1388_run (by decide +kernel)

def box17503_13_gram1386 : Tree 11 := .split 5 0x9381438191a487a184a1 8 10 (-95024492582796) box17503_13_gram1387 box17503_13_gram1388
private theorem box17503_13_gram1386_checked : box17503_13_gram1386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1382_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1386_run box17503_13_gram1386_left_eq box17503_13_gram1386_right_eq box17503_13_gram1387_checked box17503_13_gram1388_checked

def box17503_13_gram1382 : Tree 11 := .split 9 0xa25121a0a25121a0a25191a851a8a0818031 1 10 (119780104881968) box17503_13_gram1383 box17503_13_gram1386
private theorem box17503_13_gram1382_checked : box17503_13_gram1382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1380_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1382_run box17503_13_gram1382_left_eq box17503_13_gram1382_right_eq box17503_13_gram1383_checked box17503_13_gram1386_checked

def box17503_13_gram1380 : Tree 11 := .split 6 0x90319381a941a03191a8a381 1 8 (164169362333132) box17503_13_gram1381 box17503_13_gram1382
private theorem box17503_13_gram1380_checked : box17503_13_gram1380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1379_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1380_run box17503_13_gram1380_left_eq box17503_13_gram1380_right_eq box17503_13_gram1381_checked box17503_13_gram1382_checked

private def box17503_13_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1379_right.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_13_gram1389_run0 : Option (Grid 11) := box17503_13_gram1389_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1389_run0_eq : (box17503_13_gram1379_right.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_13_gram1389_run0 := by decide +kernel

private theorem box17503_13_gram1389_run : box17503_13_gram1379_right.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_13_gram1389_run0 :=
  box17503_13_gram1389_run0_eq

private def box17503_13_gram1389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1389_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1389_left : Option (Grid 11) := box17503_13_gram1389_leftRows.map Grid.ofRows
private theorem box17503_13_gram1389_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1389_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1389_left := by decide +kernel

private def box17503_13_gram1389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1389_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1389_right : Option (Grid 11) := box17503_13_gram1389_rightRows.map Grid.ofRows
private theorem box17503_13_gram1389_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1389_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1389_right := by decide +kernel

private def box17503_13_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1389_left.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a850a8918484a19381a0818031))).map Grid.toRows)
private def box17503_13_gram1390_run0 : Option (Grid 11) := box17503_13_gram1390_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1390_run0_eq : (box17503_13_gram1389_left.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a850a8918484a19381a0818031)) = box17503_13_gram1390_run0 := by decide +kernel

private def box17503_13_gram1390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1390_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a182a021a0a28582a0a2859084954354a1a9819381438140819031))).map Grid.toRows)
private def box17503_13_gram1390_run8 : Option (Grid 11) := box17503_13_gram1390_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1390_run8_eq : (box17503_13_gram1390_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a182a021a0a28582a0a2859084954354a1a9819381438140819031)) = box17503_13_gram1390_run8 := by decide +kernel

private def box17503_13_gram1390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1390_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a182a021a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1390_run16 : Option (Grid 11) := box17503_13_gram1390_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1390_run16_eq : (box17503_13_gram1390_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a940a285905292a182a021a0a28582a0a285)) = box17503_13_gram1390_run16 := by decide +kernel

private def box17503_13_gram1390_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1390_run16.bind (run row17503Orientation.signs 4 0x809490a292a1a940))).map Grid.toRows)
private def box17503_13_gram1390_run24 : Option (Grid 11) := box17503_13_gram1390_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1390_run24_eq : (box17503_13_gram1390_run16.bind (run row17503Orientation.signs 4 0x809490a292a1a940)) = box17503_13_gram1390_run24 := by decide +kernel

private theorem box17503_13_gram1390_run : box17503_13_gram1389_left.bind (run row17503Orientation.signs 28 0x809490a292a1a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a850a8918484a19381a0818031) = box17503_13_gram1390_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a292a1a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a850a8918484a19381a0818031 box17503_13_gram1390_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a292a1a940a285905292a182a021a0a28582a0a2859084954354a1a9819381438140819031 box17503_13_gram1390_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a292a1a940a285905292a182a021a0a28582a0a285 box17503_13_gram1390_run16_eq (box17503_13_gram1390_run24_eq)))

def box17503_13_gram1390 : Tree 11 := .close 28 0x809490a292a1a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a850a8918484a19381a0818031
private theorem box17503_13_gram1390_checked : box17503_13_gram1390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1389_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1390_run (by decide +kernel)

private def box17503_13_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1389_right.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94393814381a941903182a091a851a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1391_run0 : Option (Grid 11) := box17503_13_gram1391_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1391_run0_eq : (box17503_13_gram1389_right.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94393814381a941903182a091a851a884a1a3819381a0818031)) = box17503_13_gram1391_run0 := by decide +kernel

private def box17503_13_gram1391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1391_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94393814381a9419031))).map Grid.toRows)
private def box17503_13_gram1391_run8 : Option (Grid 11) := box17503_13_gram1391_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1391_run8_eq : (box17503_13_gram1391_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94393814381a9419031)) = box17503_13_gram1391_run8 := by decide +kernel

private def box17503_13_gram1391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1391_run8.bind (run row17503Orientation.signs 3 0x93a8a285a943))).map Grid.toRows)
private def box17503_13_gram1391_run16 : Option (Grid 11) := box17503_13_gram1391_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1391_run16_eq : (box17503_13_gram1391_run8.bind (run row17503Orientation.signs 3 0x93a8a285a943)) = box17503_13_gram1391_run16 := by decide +kernel

private theorem box17503_13_gram1391_run : box17503_13_gram1389_right.bind (run row17503Orientation.signs 19 0x93a8a285a94382a093a8a285a94393814381a941903182a091a851a884a1a3819381a0818031) = box17503_13_gram1391_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x93a8a285a94382a093a8a285a94393814381a941903182a091a851a884a1a3819381a0818031 box17503_13_gram1391_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x93a8a285a94382a093a8a285a94393814381a9419031 box17503_13_gram1391_run8_eq (box17503_13_gram1391_run16_eq))

private def box17503_13_gram1391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1391_run16 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1391_left : Option (Grid 11) := box17503_13_gram1391_leftRows.map Grid.ofRows
private theorem box17503_13_gram1391_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1391_run16 0 0 1 10 (119780104881968) false = box17503_13_gram1391_left := by decide +kernel

private def box17503_13_gram1391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1391_run16 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1391_right : Option (Grid 11) := box17503_13_gram1391_rightRows.map Grid.ofRows
private theorem box17503_13_gram1391_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1391_run16 0 0 1 10 (119780104881968) true = box17503_13_gram1391_right := by decide +kernel

private def box17503_13_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1391_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a921512021a921a772969276a2859285a943954397a154a193814381725182a021a053a851a850a89184a94375a184a1a381a081))).map Grid.toRows)
private def box17503_13_gram1392_run0 : Option (Grid 11) := box17503_13_gram1392_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1392_run0_eq : (box17503_13_gram1391_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a921512021a921a772969276a2859285a943954397a154a193814381725182a021a053a851a850a89184a94375a184a1a381a081)) = box17503_13_gram1392_run0 := by decide +kernel

private def box17503_13_gram1392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1392_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a921512021a921a772969276a2859285a943954397a154a193814381725182a021a053a8))).map Grid.toRows)
private def box17503_13_gram1392_run8 : Option (Grid 11) := box17503_13_gram1392_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1392_run8_eq : (box17503_13_gram1392_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a921512021a921a772969276a2859285a943954397a154a193814381725182a021a053a8)) = box17503_13_gram1392_run8 := by decide +kernel

private def box17503_13_gram1392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1392_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a921512021a921a772969276a2859285a9439543))).map Grid.toRows)
private def box17503_13_gram1392_run16 : Option (Grid 11) := box17503_13_gram1392_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1392_run16_eq : (box17503_13_gram1392_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a921512021a921a772969276a2859285a9439543)) = box17503_13_gram1392_run16 := by decide +kernel

private def box17503_13_gram1392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1392_run16.bind (run row17503Orientation.signs 5 0x92a1a291a251a9215120))).map Grid.toRows)
private def box17503_13_gram1392_run24 : Option (Grid 11) := box17503_13_gram1392_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1392_run24_eq : (box17503_13_gram1392_run16.bind (run row17503Orientation.signs 5 0x92a1a291a251a9215120)) = box17503_13_gram1392_run24 := by decide +kernel

private theorem box17503_13_gram1392_run : box17503_13_gram1391_left.bind (run row17503Orientation.signs 29 0x92a1a291a251a921512021a921a772969276a2859285a943954397a154a193814381725182a021a053a851a850a89184a94375a184a1a381a081) = box17503_13_gram1392_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x92a1a291a251a921512021a921a772969276a2859285a943954397a154a193814381725182a021a053a851a850a89184a94375a184a1a381a081 box17503_13_gram1392_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x92a1a291a251a921512021a921a772969276a2859285a943954397a154a193814381725182a021a053a8 box17503_13_gram1392_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x92a1a291a251a921512021a921a772969276a2859285a9439543 box17503_13_gram1392_run16_eq (box17503_13_gram1392_run24_eq)))

def box17503_13_gram1392 : Tree 11 := .close 29 0x92a1a291a251a921512021a921a772969276a2859285a943954397a154a193814381725182a021a053a851a850a89184a94375a184a1a381a081
private theorem box17503_13_gram1392_checked : box17503_13_gram1392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1391_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1392_run (by decide +kernel)

private def box17503_13_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1391_right.bind (run row17503Orientation.signs 8 0x4098809490a2a9419180409891849084905292a18490a943905292a121a093a8a285a943954354a1438182a091a851a850a89384918484a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1393_run0 : Option (Grid 11) := box17503_13_gram1393_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1393_run0_eq : (box17503_13_gram1391_right.bind (run row17503Orientation.signs 8 0x4098809490a2a9419180409891849084905292a18490a943905292a121a093a8a285a943954354a1438182a091a851a850a89384918484a140a1a381a081)) = box17503_13_gram1393_run0 := by decide +kernel

private def box17503_13_gram1393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1393_run0.bind (run row17503Orientation.signs 8 0x4098809490a2a9419180409891849084905292a18490a943905292a121a093a8a285a943954354a1438182a091a8))).map Grid.toRows)
private def box17503_13_gram1393_run8 : Option (Grid 11) := box17503_13_gram1393_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1393_run8_eq : (box17503_13_gram1393_run0.bind (run row17503Orientation.signs 8 0x4098809490a2a9419180409891849084905292a18490a943905292a121a093a8a285a943954354a1438182a091a8)) = box17503_13_gram1393_run8 := by decide +kernel

private def box17503_13_gram1393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1393_run8.bind (run row17503Orientation.signs 8 0x4098809490a2a9419180409891849084905292a18490a943905292a121a0))).map Grid.toRows)
private def box17503_13_gram1393_run16 : Option (Grid 11) := box17503_13_gram1393_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1393_run16_eq : (box17503_13_gram1393_run8.bind (run row17503Orientation.signs 8 0x4098809490a2a9419180409891849084905292a18490a943905292a121a0)) = box17503_13_gram1393_run16 := by decide +kernel

private def box17503_13_gram1393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1393_run16.bind (run row17503Orientation.signs 7 0x4098809490a2a941918040989184))).map Grid.toRows)
private def box17503_13_gram1393_run24 : Option (Grid 11) := box17503_13_gram1393_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1393_run24_eq : (box17503_13_gram1393_run16.bind (run row17503Orientation.signs 7 0x4098809490a2a941918040989184)) = box17503_13_gram1393_run24 := by decide +kernel

private theorem box17503_13_gram1393_run : box17503_13_gram1391_right.bind (run row17503Orientation.signs 31 0x4098809490a2a9419180409891849084905292a18490a943905292a121a093a8a285a943954354a1438182a091a851a850a89384918484a140a1a381a081) = box17503_13_gram1393_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x4098809490a2a9419180409891849084905292a18490a943905292a121a093a8a285a943954354a1438182a091a851a850a89384918484a140a1a381a081 box17503_13_gram1393_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x4098809490a2a9419180409891849084905292a18490a943905292a121a093a8a285a943954354a1438182a091a8 box17503_13_gram1393_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x4098809490a2a9419180409891849084905292a18490a943905292a121a0 box17503_13_gram1393_run16_eq (box17503_13_gram1393_run24_eq)))

def box17503_13_gram1393 : Tree 11 := .close 31 0x4098809490a2a9419180409891849084905292a18490a943905292a121a093a8a285a943954354a1438182a091a851a850a89384918484a140a1a381a081
private theorem box17503_13_gram1393_checked : box17503_13_gram1393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1391_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1393_run (by decide +kernel)

def box17503_13_gram1391 : Tree 11 := .split 19 0x93a8a285a94382a093a8a285a94393814381a941903182a091a851a884a1a3819381a0818031 1 10 (119780104881968) box17503_13_gram1392 box17503_13_gram1393
private theorem box17503_13_gram1391_checked : box17503_13_gram1391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1389_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1391_run box17503_13_gram1391_left_eq box17503_13_gram1391_right_eq box17503_13_gram1392_checked box17503_13_gram1393_checked

def box17503_13_gram1389 : Tree 11 := .split 3 0xa25191a851a8 1 8 (164169362333132) box17503_13_gram1390 box17503_13_gram1391
private theorem box17503_13_gram1389_checked : box17503_13_gram1389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1379_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1389_run box17503_13_gram1389_left_eq box17503_13_gram1389_right_eq box17503_13_gram1390_checked box17503_13_gram1391_checked

def box17503_13_gram1379 : Tree 11 := .split 2 0x91a451a4 8 10 (-88835589508002) box17503_13_gram1380 box17503_13_gram1389
private theorem box17503_13_gram1379_checked : box17503_13_gram1379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1367_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1379_run box17503_13_gram1379_left_eq box17503_13_gram1379_right_eq box17503_13_gram1380_checked box17503_13_gram1389_checked

def box17503_13_gram1367 : Tree 11 := .split 0 0x0 1 10 (113591201807175) box17503_13_gram1368 box17503_13_gram1379
theorem box17503_13_gram1367_checked : box17503_13_gram1367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1366_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1367_run box17503_13_gram1367_left_eq box17503_13_gram1367_right_eq box17503_13_gram1368_checked box17503_13_gram1379_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

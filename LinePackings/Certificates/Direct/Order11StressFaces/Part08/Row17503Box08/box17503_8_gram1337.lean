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
private theorem box17503_8_gram1337_run : box17503_8_gram1336_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1336_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1336_left

private def box17503_8_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1336_left 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram1337_left : Option (Grid 11) := box17503_8_gram1337_leftRows.map Grid.ofRows
private theorem box17503_8_gram1337_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1336_left 0 0 1 8 (124662301298082) false = box17503_8_gram1337_left := by decide +kernel

private def box17503_8_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1336_left 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram1337_right : Option (Grid 11) := box17503_8_gram1337_rightRows.map Grid.ofRows
private theorem box17503_8_gram1337_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1336_left 0 0 1 8 (124662301298082) true = box17503_8_gram1337_right := by decide +kernel

private def box17503_8_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1337_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram1338_run0 : Option (Grid 11) := box17503_8_gram1338_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1338_run0_eq : (box17503_8_gram1337_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram1338_run0 := by decide +kernel

private theorem box17503_8_gram1338_run : box17503_8_gram1337_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram1338_run0 :=
  box17503_8_gram1338_run0_eq

private def box17503_8_gram1338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1338_run0 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram1338_left : Option (Grid 11) := box17503_8_gram1338_leftRows.map Grid.ofRows
private theorem box17503_8_gram1338_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1338_run0 0 0 1 10 (185463671228634) false = box17503_8_gram1338_left := by decide +kernel

private def box17503_8_gram1338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1338_run0 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram1338_right : Option (Grid 11) := box17503_8_gram1338_rightRows.map Grid.ofRows
private theorem box17503_8_gram1338_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1338_run0 0 0 1 10 (185463671228634) true = box17503_8_gram1338_right := by decide +kernel

private def box17503_8_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1338_left.bind (run row17503Orientation.signs 4 0x91a451a4a981a081))).map Grid.toRows)
private def box17503_8_gram1339_run0 : Option (Grid 11) := box17503_8_gram1339_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1339_run0_eq : (box17503_8_gram1338_left.bind (run row17503Orientation.signs 4 0x91a451a4a981a081)) = box17503_8_gram1339_run0 := by decide +kernel

private theorem box17503_8_gram1339_run : box17503_8_gram1338_left.bind (run row17503Orientation.signs 4 0x91a451a4a981a081) = box17503_8_gram1339_run0 :=
  box17503_8_gram1339_run0_eq

private def box17503_8_gram1339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1339_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1339_left : Option (Grid 11) := box17503_8_gram1339_leftRows.map Grid.ofRows
private theorem box17503_8_gram1339_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1339_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram1339_left := by decide +kernel

private def box17503_8_gram1339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1339_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1339_right : Option (Grid 11) := box17503_8_gram1339_rightRows.map Grid.ofRows
private theorem box17503_8_gram1339_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1339_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram1339_right := by decide +kernel

private def box17503_8_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1339_left.bind (run row17503Orientation.signs 8 0x6052903153a891a850a891a484a1a981a3819381))).map Grid.toRows)
private def box17503_8_gram1340_run0 : Option (Grid 11) := box17503_8_gram1340_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1340_run0_eq : (box17503_8_gram1339_left.bind (run row17503Orientation.signs 8 0x6052903153a891a850a891a484a1a981a3819381)) = box17503_8_gram1340_run0 := by decide +kernel

private def box17503_8_gram1340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1340_run0.bind (run row17503Orientation.signs 2 0x60529031))).map Grid.toRows)
private def box17503_8_gram1340_run8 : Option (Grid 11) := box17503_8_gram1340_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1340_run8_eq : (box17503_8_gram1340_run0.bind (run row17503Orientation.signs 2 0x60529031)) = box17503_8_gram1340_run8 := by decide +kernel

private theorem box17503_8_gram1340_run : box17503_8_gram1339_left.bind (run row17503Orientation.signs 10 0x6052903153a891a850a891a484a1a981a3819381) = box17503_8_gram1340_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x6052903153a891a850a891a484a1a981a3819381 box17503_8_gram1340_run0_eq (box17503_8_gram1340_run8_eq)

private def box17503_8_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1340_run8 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram1340_left : Option (Grid 11) := box17503_8_gram1340_leftRows.map Grid.ofRows
private theorem box17503_8_gram1340_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1340_run8 0 0 1 8 (112424931593711) false = box17503_8_gram1340_left := by decide +kernel

private def box17503_8_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1340_run8 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram1340_right : Option (Grid 11) := box17503_8_gram1340_rightRows.map Grid.ofRows
private theorem box17503_8_gram1340_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1340_run8 0 0 1 8 (112424931593711) true = box17503_8_gram1340_right := by decide +kernel

private def box17503_8_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1340_left.bind (run row17503Orientation.signs 8 0x90a2905292a190812130a92032a9a285928591a4a94395439062605254a193814381908182a0a25051a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1341_run0 : Option (Grid 11) := box17503_8_gram1341_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1341_run0_eq : (box17503_8_gram1340_left.bind (run row17503Orientation.signs 8 0x90a2905292a190812130a92032a9a285928591a4a94395439062605254a193814381908182a0a25051a850a884a1a381a0818031)) = box17503_8_gram1341_run0 := by decide +kernel

private def box17503_8_gram1341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1341_run0.bind (run row17503Orientation.signs 8 0x90a2905292a190812130a92032a9a285928591a4a94395439062605254a1938143819081))).map Grid.toRows)
private def box17503_8_gram1341_run8 : Option (Grid 11) := box17503_8_gram1341_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1341_run8_eq : (box17503_8_gram1341_run0.bind (run row17503Orientation.signs 8 0x90a2905292a190812130a92032a9a285928591a4a94395439062605254a1938143819081)) = box17503_8_gram1341_run8 := by decide +kernel

private def box17503_8_gram1341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1341_run8.bind (run row17503Orientation.signs 8 0x90a2905292a190812130a92032a9a285928591a4))).map Grid.toRows)
private def box17503_8_gram1341_run16 : Option (Grid 11) := box17503_8_gram1341_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1341_run16_eq : (box17503_8_gram1341_run8.bind (run row17503Orientation.signs 8 0x90a2905292a190812130a92032a9a285928591a4)) = box17503_8_gram1341_run16 := by decide +kernel

private def box17503_8_gram1341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1341_run16.bind (run row17503Orientation.signs 2 0x90a29052))).map Grid.toRows)
private def box17503_8_gram1341_run24 : Option (Grid 11) := box17503_8_gram1341_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1341_run24_eq : (box17503_8_gram1341_run16.bind (run row17503Orientation.signs 2 0x90a29052)) = box17503_8_gram1341_run24 := by decide +kernel

private theorem box17503_8_gram1341_run : box17503_8_gram1340_left.bind (run row17503Orientation.signs 26 0x90a2905292a190812130a92032a9a285928591a4a94395439062605254a193814381908182a0a25051a850a884a1a381a0818031) = box17503_8_gram1341_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90a2905292a190812130a92032a9a285928591a4a94395439062605254a193814381908182a0a25051a850a884a1a381a0818031 box17503_8_gram1341_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90a2905292a190812130a92032a9a285928591a4a94395439062605254a1938143819081 box17503_8_gram1341_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2905292a190812130a92032a9a285928591a4 box17503_8_gram1341_run16_eq (box17503_8_gram1341_run24_eq)))

def box17503_8_gram1341 : Tree 11 := .close 26 0x90a2905292a190812130a92032a9a285928591a4a94395439062605254a193814381908182a0a25051a850a884a1a381a0818031
private theorem box17503_8_gram1341_checked : box17503_8_gram1341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1340_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1341_run (by decide +kernel)

private def box17503_8_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1340_right.bind (run row17503Orientation.signs 8 0x54204296928554a343814081425182a06480a25095a851a850a886a795a354a3a94387a184a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_8_gram1342_run0 : Option (Grid 11) := box17503_8_gram1342_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1342_run0_eq : (box17503_8_gram1340_right.bind (run row17503Orientation.signs 8 0x54204296928554a343814081425182a06480a25095a851a850a886a795a354a3a94387a184a1a38193814381a08140818031)) = box17503_8_gram1342_run0 := by decide +kernel

private def box17503_8_gram1342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1342_run0.bind (run row17503Orientation.signs 8 0x54204296928554a343814081425182a06480a25095a851a850a886a795a354a3a943))).map Grid.toRows)
private def box17503_8_gram1342_run8 : Option (Grid 11) := box17503_8_gram1342_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1342_run8_eq : (box17503_8_gram1342_run0.bind (run row17503Orientation.signs 8 0x54204296928554a343814081425182a06480a25095a851a850a886a795a354a3a943)) = box17503_8_gram1342_run8 := by decide +kernel

private def box17503_8_gram1342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1342_run8.bind (run row17503Orientation.signs 8 0x54204296928554a343814081425182a06480))).map Grid.toRows)
private def box17503_8_gram1342_run16 : Option (Grid 11) := box17503_8_gram1342_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1342_run16_eq : (box17503_8_gram1342_run8.bind (run row17503Orientation.signs 8 0x54204296928554a343814081425182a06480)) = box17503_8_gram1342_run16 := by decide +kernel

private def box17503_8_gram1342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1342_run16.bind (run row17503Orientation.signs 1 0x5420))).map Grid.toRows)
private def box17503_8_gram1342_run24 : Option (Grid 11) := box17503_8_gram1342_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1342_run24_eq : (box17503_8_gram1342_run16.bind (run row17503Orientation.signs 1 0x5420)) = box17503_8_gram1342_run24 := by decide +kernel

private theorem box17503_8_gram1342_run : box17503_8_gram1340_right.bind (run row17503Orientation.signs 25 0x54204296928554a343814081425182a06480a25095a851a850a886a795a354a3a94387a184a1a38193814381a08140818031) = box17503_8_gram1342_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x54204296928554a343814081425182a06480a25095a851a850a886a795a354a3a94387a184a1a38193814381a08140818031 box17503_8_gram1342_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x54204296928554a343814081425182a06480a25095a851a850a886a795a354a3a943 box17503_8_gram1342_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x54204296928554a343814081425182a06480 box17503_8_gram1342_run16_eq (box17503_8_gram1342_run24_eq)))

def box17503_8_gram1342 : Tree 11 := .close 25 0x54204296928554a343814081425182a06480a25095a851a850a886a795a354a3a94387a184a1a38193814381a08140818031
private theorem box17503_8_gram1342_checked : box17503_8_gram1342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1340_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1342_run (by decide +kernel)

def box17503_8_gram1340 : Tree 11 := .split 10 0x6052903153a891a850a891a484a1a981a3819381 1 8 (112424931593711) box17503_8_gram1341 box17503_8_gram1342
private theorem box17503_8_gram1340_checked : box17503_8_gram1340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1339_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1340_run box17503_8_gram1340_left_eq box17503_8_gram1340_right_eq box17503_8_gram1341_checked box17503_8_gram1342_checked

private def box17503_8_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1339_right.bind (run row17503Orientation.signs 8 0xa28582a0a285605282a0a25050a891a484a1a981a081))).map Grid.toRows)
private def box17503_8_gram1343_run0 : Option (Grid 11) := box17503_8_gram1343_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1343_run0_eq : (box17503_8_gram1339_right.bind (run row17503Orientation.signs 8 0xa28582a0a285605282a0a25050a891a484a1a981a081)) = box17503_8_gram1343_run0 := by decide +kernel

private def box17503_8_gram1343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1343_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_8_gram1343_run8 : Option (Grid 11) := box17503_8_gram1343_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1343_run8_eq : (box17503_8_gram1343_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_8_gram1343_run8 := by decide +kernel

private theorem box17503_8_gram1343_run : box17503_8_gram1339_right.bind (run row17503Orientation.signs 11 0xa28582a0a285605282a0a25050a891a484a1a981a081) = box17503_8_gram1343_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a285605282a0a25050a891a484a1a981a081 box17503_8_gram1343_run0_eq (box17503_8_gram1343_run8_eq)

private def box17503_8_gram1343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1343_run8 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram1343_left : Option (Grid 11) := box17503_8_gram1343_leftRows.map Grid.ofRows
private theorem box17503_8_gram1343_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1343_run8 0 0 1 8 (112424931593711) false = box17503_8_gram1343_left := by decide +kernel

private def box17503_8_gram1343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1343_run8 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram1343_right : Option (Grid 11) := box17503_8_gram1343_rightRows.map Grid.ofRows
private theorem box17503_8_gram1343_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1343_run8 0 0 1 8 (112424931593711) true = box17503_8_gram1343_right := by decide +kernel

private def box17503_8_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1343_left.bind (run row17503Orientation.signs 8 0x90529042504242a190812130321032a942982198a2859285a943954354a193814381408182a053a851a89184908384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1344_run0 : Option (Grid 11) := box17503_8_gram1344_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1344_run0_eq : (box17503_8_gram1343_left.bind (run row17503Orientation.signs 8 0x90529042504242a190812130321032a942982198a2859285a943954354a193814381408182a053a851a89184908384a1a3819381a0818031)) = box17503_8_gram1344_run0 := by decide +kernel

private def box17503_8_gram1344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1344_run0.bind (run row17503Orientation.signs 8 0x90529042504242a190812130321032a942982198a2859285a943954354a193814381408182a053a8))).map Grid.toRows)
private def box17503_8_gram1344_run8 : Option (Grid 11) := box17503_8_gram1344_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1344_run8_eq : (box17503_8_gram1344_run0.bind (run row17503Orientation.signs 8 0x90529042504242a190812130321032a942982198a2859285a943954354a193814381408182a053a8)) = box17503_8_gram1344_run8 := by decide +kernel

private def box17503_8_gram1344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1344_run8.bind (run row17503Orientation.signs 8 0x90529042504242a190812130321032a942982198a2859285))).map Grid.toRows)
private def box17503_8_gram1344_run16 : Option (Grid 11) := box17503_8_gram1344_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1344_run16_eq : (box17503_8_gram1344_run8.bind (run row17503Orientation.signs 8 0x90529042504242a190812130321032a942982198a2859285)) = box17503_8_gram1344_run16 := by decide +kernel

private def box17503_8_gram1344_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1344_run16.bind (run row17503Orientation.signs 4 0x90529042504242a1))).map Grid.toRows)
private def box17503_8_gram1344_run24 : Option (Grid 11) := box17503_8_gram1344_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1344_run24_eq : (box17503_8_gram1344_run16.bind (run row17503Orientation.signs 4 0x90529042504242a1)) = box17503_8_gram1344_run24 := by decide +kernel

private theorem box17503_8_gram1344_run : box17503_8_gram1343_left.bind (run row17503Orientation.signs 28 0x90529042504242a190812130321032a942982198a2859285a943954354a193814381408182a053a851a89184908384a1a3819381a0818031) = box17503_8_gram1344_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90529042504242a190812130321032a942982198a2859285a943954354a193814381408182a053a851a89184908384a1a3819381a0818031 box17503_8_gram1344_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90529042504242a190812130321032a942982198a2859285a943954354a193814381408182a053a8 box17503_8_gram1344_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90529042504242a190812130321032a942982198a2859285 box17503_8_gram1344_run16_eq (box17503_8_gram1344_run24_eq)))

def box17503_8_gram1344 : Tree 11 := .close 28 0x90529042504242a190812130321032a942982198a2859285a943954354a193814381408182a053a851a89184908384a1a3819381a0818031
private theorem box17503_8_gram1344_checked : box17503_8_gram1344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1343_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1344_run (by decide +kernel)

private def box17503_8_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1343_right.bind (run row17503Orientation.signs 8 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543906254a192a1938143819081408182a021a053a891a851a891a490849083a94384a1a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_8_gram1345_run0 : Option (Grid 11) := box17503_8_gram1345_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1345_run0_eq : (box17503_8_gram1343_right.bind (run row17503Orientation.signs 8 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543906254a192a1938143819081408182a021a053a891a851a891a490849083a94384a1a981a38193814381a08140818031)) = box17503_8_gram1345_run0 := by decide +kernel

private def box17503_8_gram1345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1345_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543906254a192a1938143819081408182a021a053a891a851a891a490849083a943))).map Grid.toRows)
private def box17503_8_gram1345_run8 : Option (Grid 11) := box17503_8_gram1345_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1345_run8_eq : (box17503_8_gram1345_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543906254a192a1938143819081408182a021a053a891a851a891a490849083a943)) = box17503_8_gram1345_run8 := by decide +kernel

private def box17503_8_gram1345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1345_run8.bind (run row17503Orientation.signs 8 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543906254a192a1938143819081408182a0))).map Grid.toRows)
private def box17503_8_gram1345_run16 : Option (Grid 11) := box17503_8_gram1345_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1345_run16_eq : (box17503_8_gram1345_run8.bind (run row17503Orientation.signs 8 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543906254a192a1938143819081408182a0)) = box17503_8_gram1345_run16 := by decide +kernel

private def box17503_8_gram1345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1345_run16.bind (run row17503Orientation.signs 8 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543))).map Grid.toRows)
private def box17503_8_gram1345_run24 : Option (Grid 11) := box17503_8_gram1345_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1345_run24_eq : (box17503_8_gram1345_run16.bind (run row17503Orientation.signs 8 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543)) = box17503_8_gram1345_run24 := by decide +kernel

private def box17503_8_gram1345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1345_run24.bind (run row17503Orientation.signs 8 0x806486926092905292a19081823191802130a920))).map Grid.toRows)
private def box17503_8_gram1345_run32 : Option (Grid 11) := box17503_8_gram1345_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1345_run32_eq : (box17503_8_gram1345_run24.bind (run row17503Orientation.signs 8 0x806486926092905292a19081823191802130a920)) = box17503_8_gram1345_run32 := by decide +kernel

private def box17503_8_gram1345_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1345_run32.bind (run row17503Orientation.signs 2 0x80648692))).map Grid.toRows)
private def box17503_8_gram1345_run40 : Option (Grid 11) := box17503_8_gram1345_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1345_run40_eq : (box17503_8_gram1345_run32.bind (run row17503Orientation.signs 2 0x80648692)) = box17503_8_gram1345_run40 := by decide +kernel

private theorem box17503_8_gram1345_run : box17503_8_gram1343_right.bind (run row17503Orientation.signs 42 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543906254a192a1938143819081408182a021a053a891a851a891a490849083a94384a1a981a38193814381a08140818031) = box17503_8_gram1345_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543906254a192a1938143819081408182a021a053a891a851a891a490849083a94384a1a981a38193814381a08140818031 box17503_8_gram1345_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543906254a192a1938143819081408182a021a053a891a851a891a490849083a943 box17503_8_gram1345_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543906254a192a1938143819081408182a0 box17503_8_gram1345_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543 box17503_8_gram1345_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x806486926092905292a19081823191802130a920 box17503_8_gram1345_run32_eq (box17503_8_gram1345_run40_eq)))))

def box17503_8_gram1345 : Tree 11 := .close 42 0x806486926092905292a19081823191802130a920321032a993a8a285928591a4a9439543906254a192a1938143819081408182a021a053a891a851a891a490849083a94384a1a981a38193814381a08140818031
private theorem box17503_8_gram1345_checked : box17503_8_gram1345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1343_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1345_run (by decide +kernel)

def box17503_8_gram1343 : Tree 11 := .split 11 0xa28582a0a285605282a0a25050a891a484a1a981a081 1 8 (112424931593711) box17503_8_gram1344 box17503_8_gram1345
private theorem box17503_8_gram1343_checked : box17503_8_gram1343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1339_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1343_run box17503_8_gram1343_left_eq box17503_8_gram1343_right_eq box17503_8_gram1344_checked box17503_8_gram1345_checked

def box17503_8_gram1339 : Tree 11 := .split 4 0x91a451a4a981a081 8 10 (-84480884863233) box17503_8_gram1340 box17503_8_gram1343
private theorem box17503_8_gram1339_checked : box17503_8_gram1339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1338_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1339_run box17503_8_gram1339_left_eq box17503_8_gram1339_right_eq box17503_8_gram1340_checked box17503_8_gram1343_checked

private def box17503_8_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1338_right.bind (run row17503Orientation.signs 8 0x9031938191a4a98191a891a450a487a140a1a381a041a031))).map Grid.toRows)
private def box17503_8_gram1346_run0 : Option (Grid 11) := box17503_8_gram1346_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1346_run0_eq : (box17503_8_gram1338_right.bind (run row17503Orientation.signs 8 0x9031938191a4a98191a891a450a487a140a1a381a041a031)) = box17503_8_gram1346_run0 := by decide +kernel

private def box17503_8_gram1346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1346_run0.bind (run row17503Orientation.signs 4 0x9031938191a4a981))).map Grid.toRows)
private def box17503_8_gram1346_run8 : Option (Grid 11) := box17503_8_gram1346_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1346_run8_eq : (box17503_8_gram1346_run0.bind (run row17503Orientation.signs 4 0x9031938191a4a981)) = box17503_8_gram1346_run8 := by decide +kernel

private theorem box17503_8_gram1346_run : box17503_8_gram1338_right.bind (run row17503Orientation.signs 12 0x9031938191a4a98191a891a450a487a140a1a381a041a031) = box17503_8_gram1346_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9031938191a4a98191a891a450a487a140a1a381a041a031 box17503_8_gram1346_run0_eq (box17503_8_gram1346_run8_eq)

private def box17503_8_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1346_run8 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1346_left : Option (Grid 11) := box17503_8_gram1346_leftRows.map Grid.ofRows
private theorem box17503_8_gram1346_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1346_run8 0 0 8 10 (-84480884863233) false = box17503_8_gram1346_left := by decide +kernel

private def box17503_8_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1346_run8 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1346_right : Option (Grid 11) := box17503_8_gram1346_rightRows.map Grid.ofRows
private theorem box17503_8_gram1346_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1346_run8 0 0 8 10 (-84480884863233) true = box17503_8_gram1346_right := by decide +kernel

private def box17503_8_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1346_left.bind (run row17503Orientation.signs 8 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a451a4608454a3a9436052978193814381a37184a082a0a25053a891a851a850a886a791a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_8_gram1347_run0 : Option (Grid 11) := box17503_8_gram1347_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1347_run0_eq : (box17503_8_gram1346_left.bind (run row17503Orientation.signs 8 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a451a4608454a3a9436052978193814381a37184a082a0a25053a891a851a850a886a791a4718387a184a140a1a981a081)) = box17503_8_gram1347_run0 := by decide +kernel

private def box17503_8_gram1347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1347_run0.bind (run row17503Orientation.signs 8 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a451a4608454a3a9436052978193814381a37184a082a0a25053a891a851a850a8))).map Grid.toRows)
private def box17503_8_gram1347_run8 : Option (Grid 11) := box17503_8_gram1347_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1347_run8_eq : (box17503_8_gram1347_run0.bind (run row17503Orientation.signs 8 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a451a4608454a3a9436052978193814381a37184a082a0a25053a891a851a850a8)) = box17503_8_gram1347_run8 := by decide +kernel

private def box17503_8_gram1347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1347_run8.bind (run row17503Orientation.signs 8 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a451a4608454a3a9436052978193814381))).map Grid.toRows)
private def box17503_8_gram1347_run16 : Option (Grid 11) := box17503_8_gram1347_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1347_run16_eq : (box17503_8_gram1347_run8.bind (run row17503Orientation.signs 8 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a451a4608454a3a9436052978193814381)) = box17503_8_gram1347_run16 := by decide +kernel

private def box17503_8_gram1347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1347_run16.bind (run row17503Orientation.signs 8 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a4))).map Grid.toRows)
private def box17503_8_gram1347_run24 : Option (Grid 11) := box17503_8_gram1347_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1347_run24_eq : (box17503_8_gram1347_run16.bind (run row17503Orientation.signs 8 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a4)) = box17503_8_gram1347_run24 := by decide +kernel

private def box17503_8_gram1347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1347_run24.bind (run row17503Orientation.signs 8 0x542042964096609454a392a3a253906260529381))).map Grid.toRows)
private def box17503_8_gram1347_run32 : Option (Grid 11) := box17503_8_gram1347_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1347_run32_eq : (box17503_8_gram1347_run24.bind (run row17503Orientation.signs 8 0x542042964096609454a392a3a253906260529381)) = box17503_8_gram1347_run32 := by decide +kernel

private def box17503_8_gram1347_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1347_run32.bind (run row17503Orientation.signs 2 0x54204296))).map Grid.toRows)
private def box17503_8_gram1347_run40 : Option (Grid 11) := box17503_8_gram1347_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1347_run40_eq : (box17503_8_gram1347_run32.bind (run row17503Orientation.signs 2 0x54204296)) = box17503_8_gram1347_run40 := by decide +kernel

private theorem box17503_8_gram1347_run : box17503_8_gram1346_left.bind (run row17503Orientation.signs 42 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a451a4608454a3a9436052978193814381a37184a082a0a25053a891a851a850a886a791a4718387a184a140a1a981a081) = box17503_8_gram1347_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a451a4608454a3a9436052978193814381a37184a082a0a25053a891a851a850a886a791a4718387a184a140a1a981a081 box17503_8_gram1347_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a451a4608454a3a9436052978193814381a37184a082a0a25053a891a851a850a8 box17503_8_gram1347_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a451a4608454a3a9436052978193814381 box17503_8_gram1347_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a4 box17503_8_gram1347_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x542042964096609454a392a3a253906260529381 box17503_8_gram1347_run32_eq (box17503_8_gram1347_run40_eq)))))

def box17503_8_gram1347 : Tree 11 := .close 42 0x542042964096609454a392a3a2539062605293819081927164802150652053a8a28591a451a4608454a3a9436052978193814381a37184a082a0a25053a891a851a850a886a791a4718387a184a140a1a981a081
private theorem box17503_8_gram1347_checked : box17503_8_gram1347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1346_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1347_run (by decide +kernel)

private def box17503_8_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1346_right.bind (run row17503Orientation.signs 6 0x6480605253a850a886a784a1))).map Grid.toRows)
private def box17503_8_gram1348_run0 : Option (Grid 11) := box17503_8_gram1348_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1348_run0_eq : (box17503_8_gram1346_right.bind (run row17503Orientation.signs 6 0x6480605253a850a886a784a1)) = box17503_8_gram1348_run0 := by decide +kernel

private theorem box17503_8_gram1348_run : box17503_8_gram1346_right.bind (run row17503Orientation.signs 6 0x6480605253a850a886a784a1) = box17503_8_gram1348_run0 :=
  box17503_8_gram1348_run0_eq

private def box17503_8_gram1348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1348_run0 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram1348_left : Option (Grid 11) := box17503_8_gram1348_leftRows.map Grid.ofRows
private theorem box17503_8_gram1348_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1348_run0 0 0 1 8 (112424931593711) false = box17503_8_gram1348_left := by decide +kernel

private def box17503_8_gram1348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1348_run0 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram1348_right : Option (Grid 11) := box17503_8_gram1348_rightRows.map Grid.ofRows
private theorem box17503_8_gram1348_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1348_run0 0 0 1 8 (112424931593711) true = box17503_8_gram1348_right := by decide +kernel

private def box17503_8_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1348_left.bind (run row17503Orientation.signs 8 0x432032a993a84296a28592a3a253a9434381408182a06480a25053a850a884a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1349_run0 : Option (Grid 11) := box17503_8_gram1349_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1349_run0_eq : (box17503_8_gram1348_left.bind (run row17503Orientation.signs 8 0x432032a993a84296a28592a3a253a9434381408182a06480a25053a850a884a140a1a3819381a0818031)) = box17503_8_gram1349_run0 := by decide +kernel

private def box17503_8_gram1349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1349_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a28592a3a253a9434381408182a06480a250))).map Grid.toRows)
private def box17503_8_gram1349_run8 : Option (Grid 11) := box17503_8_gram1349_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1349_run8_eq : (box17503_8_gram1349_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a28592a3a253a9434381408182a06480a250)) = box17503_8_gram1349_run8 := by decide +kernel

private def box17503_8_gram1349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1349_run8.bind (run row17503Orientation.signs 5 0x432032a993a84296a285))).map Grid.toRows)
private def box17503_8_gram1349_run16 : Option (Grid 11) := box17503_8_gram1349_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1349_run16_eq : (box17503_8_gram1349_run8.bind (run row17503Orientation.signs 5 0x432032a993a84296a285)) = box17503_8_gram1349_run16 := by decide +kernel

private theorem box17503_8_gram1349_run : box17503_8_gram1348_left.bind (run row17503Orientation.signs 21 0x432032a993a84296a28592a3a253a9434381408182a06480a25053a850a884a140a1a3819381a0818031) = box17503_8_gram1349_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x432032a993a84296a28592a3a253a9434381408182a06480a25053a850a884a140a1a3819381a0818031 box17503_8_gram1349_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x432032a993a84296a28592a3a253a9434381408182a06480a250 box17503_8_gram1349_run8_eq (box17503_8_gram1349_run16_eq))

def box17503_8_gram1349 : Tree 11 := .close 21 0x432032a993a84296a28592a3a253a9434381408182a06480a25053a850a884a140a1a3819381a0818031
private theorem box17503_8_gram1349_checked : box17503_8_gram1349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1348_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1349_run (by decide +kernel)

private def box17503_8_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1348_right.bind (run row17503Orientation.signs 8 0x2096609492a3a2539062605290819231a2502150652093a853a891a851a850a891a451a4608454a3a94384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1350_run0 : Option (Grid 11) := box17503_8_gram1350_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1350_run0_eq : (box17503_8_gram1348_right.bind (run row17503Orientation.signs 8 0x2096609492a3a2539062605290819231a2502150652093a853a891a851a850a891a451a4608454a3a94384a140a1a38193814381a0818031)) = box17503_8_gram1350_run0 := by decide +kernel

private def box17503_8_gram1350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1350_run0.bind (run row17503Orientation.signs 8 0x2096609492a3a2539062605290819231a2502150652093a853a891a851a850a891a451a4608454a3))).map Grid.toRows)
private def box17503_8_gram1350_run8 : Option (Grid 11) := box17503_8_gram1350_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1350_run8_eq : (box17503_8_gram1350_run0.bind (run row17503Orientation.signs 8 0x2096609492a3a2539062605290819231a2502150652093a853a891a851a850a891a451a4608454a3)) = box17503_8_gram1350_run8 := by decide +kernel

private def box17503_8_gram1350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1350_run8.bind (run row17503Orientation.signs 8 0x2096609492a3a2539062605290819231a2502150652093a8))).map Grid.toRows)
private def box17503_8_gram1350_run16 : Option (Grid 11) := box17503_8_gram1350_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1350_run16_eq : (box17503_8_gram1350_run8.bind (run row17503Orientation.signs 8 0x2096609492a3a2539062605290819231a2502150652093a8)) = box17503_8_gram1350_run16 := by decide +kernel

private def box17503_8_gram1350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1350_run16.bind (run row17503Orientation.signs 4 0x2096609492a3a253))).map Grid.toRows)
private def box17503_8_gram1350_run24 : Option (Grid 11) := box17503_8_gram1350_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1350_run24_eq : (box17503_8_gram1350_run16.bind (run row17503Orientation.signs 4 0x2096609492a3a253)) = box17503_8_gram1350_run24 := by decide +kernel

private theorem box17503_8_gram1350_run : box17503_8_gram1348_right.bind (run row17503Orientation.signs 28 0x2096609492a3a2539062605290819231a2502150652093a853a891a851a850a891a451a4608454a3a94384a140a1a38193814381a0818031) = box17503_8_gram1350_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x2096609492a3a2539062605290819231a2502150652093a853a891a851a850a891a451a4608454a3a94384a140a1a38193814381a0818031 box17503_8_gram1350_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x2096609492a3a2539062605290819231a2502150652093a853a891a851a850a891a451a4608454a3 box17503_8_gram1350_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x2096609492a3a2539062605290819231a2502150652093a8 box17503_8_gram1350_run16_eq (box17503_8_gram1350_run24_eq)))

def box17503_8_gram1350 : Tree 11 := .close 28 0x2096609492a3a2539062605290819231a2502150652093a853a891a851a850a891a451a4608454a3a94384a140a1a38193814381a0818031
private theorem box17503_8_gram1350_checked : box17503_8_gram1350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1348_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1350_run (by decide +kernel)

def box17503_8_gram1348 : Tree 11 := .split 6 0x6480605253a850a886a784a1 1 8 (112424931593711) box17503_8_gram1349 box17503_8_gram1350
private theorem box17503_8_gram1348_checked : box17503_8_gram1348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1346_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1348_run box17503_8_gram1348_left_eq box17503_8_gram1348_right_eq box17503_8_gram1349_checked box17503_8_gram1350_checked

def box17503_8_gram1346 : Tree 11 := .split 12 0x9031938191a4a98191a891a450a487a140a1a381a041a031 8 10 (-84480884863233) box17503_8_gram1347 box17503_8_gram1348
private theorem box17503_8_gram1346_checked : box17503_8_gram1346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1338_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1346_run box17503_8_gram1346_left_eq box17503_8_gram1346_right_eq box17503_8_gram1347_checked box17503_8_gram1348_checked

def box17503_8_gram1338 : Tree 11 := .split 1 0x8031 1 10 (185463671228634) box17503_8_gram1339 box17503_8_gram1346
private theorem box17503_8_gram1338_checked : box17503_8_gram1338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1337_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1338_run box17503_8_gram1338_left_eq box17503_8_gram1338_right_eq box17503_8_gram1339_checked box17503_8_gram1346_checked

private def box17503_8_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1337_right.bind (run row17503Orientation.signs 8 0x91a4a943605250a85043903153a854a354a193814381a371a94153a891a851a891a451a4718387a184a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram1351_run0 : Option (Grid 11) := box17503_8_gram1351_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1351_run0_eq : (box17503_8_gram1337_right.bind (run row17503Orientation.signs 8 0x91a4a943605250a85043903153a854a354a193814381a371a94153a891a851a891a451a4718387a184a140a1a981a381a0818031)) = box17503_8_gram1351_run0 := by decide +kernel

private def box17503_8_gram1351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1351_run0.bind (run row17503Orientation.signs 8 0x91a4a943605250a85043903153a854a354a193814381a371a94153a891a851a891a451a4))).map Grid.toRows)
private def box17503_8_gram1351_run8 : Option (Grid 11) := box17503_8_gram1351_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1351_run8_eq : (box17503_8_gram1351_run0.bind (run row17503Orientation.signs 8 0x91a4a943605250a85043903153a854a354a193814381a371a94153a891a851a891a451a4)) = box17503_8_gram1351_run8 := by decide +kernel

private def box17503_8_gram1351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1351_run8.bind (run row17503Orientation.signs 8 0x91a4a943605250a85043903153a854a354a19381))).map Grid.toRows)
private def box17503_8_gram1351_run16 : Option (Grid 11) := box17503_8_gram1351_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1351_run16_eq : (box17503_8_gram1351_run8.bind (run row17503Orientation.signs 8 0x91a4a943605250a85043903153a854a354a19381)) = box17503_8_gram1351_run16 := by decide +kernel

private def box17503_8_gram1351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1351_run16.bind (run row17503Orientation.signs 2 0x91a4a943))).map Grid.toRows)
private def box17503_8_gram1351_run24 : Option (Grid 11) := box17503_8_gram1351_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1351_run24_eq : (box17503_8_gram1351_run16.bind (run row17503Orientation.signs 2 0x91a4a943)) = box17503_8_gram1351_run24 := by decide +kernel

private theorem box17503_8_gram1351_run : box17503_8_gram1337_right.bind (run row17503Orientation.signs 26 0x91a4a943605250a85043903153a854a354a193814381a371a94153a891a851a891a451a4718387a184a140a1a981a381a0818031) = box17503_8_gram1351_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x91a4a943605250a85043903153a854a354a193814381a371a94153a891a851a891a451a4718387a184a140a1a981a381a0818031 box17503_8_gram1351_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x91a4a943605250a85043903153a854a354a193814381a371a94153a891a851a891a451a4 box17503_8_gram1351_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x91a4a943605250a85043903153a854a354a19381 box17503_8_gram1351_run16_eq (box17503_8_gram1351_run24_eq)))

private def box17503_8_gram1351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1351_run24 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram1351_left : Option (Grid 11) := box17503_8_gram1351_leftRows.map Grid.ofRows
private theorem box17503_8_gram1351_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1351_run24 0 0 1 10 (185463671228634) false = box17503_8_gram1351_left := by decide +kernel

private def box17503_8_gram1351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1351_run24 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram1351_right : Option (Grid 11) := box17503_8_gram1351_rightRows.map Grid.ofRows
private theorem box17503_8_gram1351_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1351_run24 0 0 1 10 (185463671228634) true = box17503_8_gram1351_right := by decide +kernel

private def box17503_8_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1351_left.bind (run row17503Orientation.signs 5 0x95a3938184a1a941a031))).map Grid.toRows)
private def box17503_8_gram1352_run0 : Option (Grid 11) := box17503_8_gram1352_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1352_run0_eq : (box17503_8_gram1351_left.bind (run row17503Orientation.signs 5 0x95a3938184a1a941a031)) = box17503_8_gram1352_run0 := by decide +kernel

private theorem box17503_8_gram1352_run : box17503_8_gram1351_left.bind (run row17503Orientation.signs 5 0x95a3938184a1a941a031) = box17503_8_gram1352_run0 :=
  box17503_8_gram1352_run0_eq

private def box17503_8_gram1352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1352_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1352_left : Option (Grid 11) := box17503_8_gram1352_leftRows.map Grid.ofRows
private theorem box17503_8_gram1352_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1352_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram1352_left := by decide +kernel

private def box17503_8_gram1352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1352_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1352_right : Option (Grid 11) := box17503_8_gram1352_rightRows.map Grid.ofRows
private theorem box17503_8_gram1352_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1352_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram1352_right := by decide +kernel

private def box17503_8_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1352_left.bind (run row17503Orientation.signs 8 0x50425098429654a3906243819081927192316480215095a891a451a4608484a354a3605297814381a3714251a941648053a891a851a850a886a791a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_8_gram1353_run0 : Option (Grid 11) := box17503_8_gram1353_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1353_run0_eq : (box17503_8_gram1352_left.bind (run row17503Orientation.signs 8 0x50425098429654a3906243819081927192316480215095a891a451a4608484a354a3605297814381a3714251a941648053a891a851a850a886a791a4718387a184a140a1a981a081)) = box17503_8_gram1353_run0 := by decide +kernel

private def box17503_8_gram1353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1353_run0.bind (run row17503Orientation.signs 8 0x50425098429654a3906243819081927192316480215095a891a451a4608484a354a3605297814381a3714251a941648053a891a851a850a8))).map Grid.toRows)
private def box17503_8_gram1353_run8 : Option (Grid 11) := box17503_8_gram1353_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1353_run8_eq : (box17503_8_gram1353_run0.bind (run row17503Orientation.signs 8 0x50425098429654a3906243819081927192316480215095a891a451a4608484a354a3605297814381a3714251a941648053a891a851a850a8)) = box17503_8_gram1353_run8 := by decide +kernel

private def box17503_8_gram1353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1353_run8.bind (run row17503Orientation.signs 8 0x50425098429654a3906243819081927192316480215095a891a451a4608484a354a3605297814381))).map Grid.toRows)
private def box17503_8_gram1353_run16 : Option (Grid 11) := box17503_8_gram1353_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1353_run16_eq : (box17503_8_gram1353_run8.bind (run row17503Orientation.signs 8 0x50425098429654a3906243819081927192316480215095a891a451a4608484a354a3605297814381)) = box17503_8_gram1353_run16 := by decide +kernel

private def box17503_8_gram1353_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1353_run16.bind (run row17503Orientation.signs 8 0x50425098429654a3906243819081927192316480215095a8))).map Grid.toRows)
private def box17503_8_gram1353_run24 : Option (Grid 11) := box17503_8_gram1353_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1353_run24_eq : (box17503_8_gram1353_run16.bind (run row17503Orientation.signs 8 0x50425098429654a3906243819081927192316480215095a8)) = box17503_8_gram1353_run24 := by decide +kernel

private def box17503_8_gram1353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1353_run24.bind (run row17503Orientation.signs 4 0x50425098429654a3))).map Grid.toRows)
private def box17503_8_gram1353_run32 : Option (Grid 11) := box17503_8_gram1353_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1353_run32_eq : (box17503_8_gram1353_run24.bind (run row17503Orientation.signs 4 0x50425098429654a3)) = box17503_8_gram1353_run32 := by decide +kernel

private theorem box17503_8_gram1353_run : box17503_8_gram1352_left.bind (run row17503Orientation.signs 36 0x50425098429654a3906243819081927192316480215095a891a451a4608484a354a3605297814381a3714251a941648053a891a851a850a886a791a4718387a184a140a1a981a081) = box17503_8_gram1353_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x50425098429654a3906243819081927192316480215095a891a451a4608484a354a3605297814381a3714251a941648053a891a851a850a886a791a4718387a184a140a1a981a081 box17503_8_gram1353_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x50425098429654a3906243819081927192316480215095a891a451a4608484a354a3605297814381a3714251a941648053a891a851a850a8 box17503_8_gram1353_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x50425098429654a3906243819081927192316480215095a891a451a4608484a354a3605297814381 box17503_8_gram1353_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x50425098429654a3906243819081927192316480215095a8 box17503_8_gram1353_run24_eq (box17503_8_gram1353_run32_eq))))

def box17503_8_gram1353 : Tree 11 := .close 36 0x50425098429654a3906243819081927192316480215095a891a451a4608484a354a3605297814381a3714251a941648053a891a851a850a886a791a4718387a184a140a1a981a081
private theorem box17503_8_gram1353_checked : box17503_8_gram1353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1352_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1353_run (by decide +kernel)

private def box17503_8_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1352_right.bind (run row17503Orientation.signs 8 0x93a8a94343814251215093a851a484a354a3a943438193a884a3a9436052438151a850a884a34381))).map Grid.toRows)
private def box17503_8_gram1354_run0 : Option (Grid 11) := box17503_8_gram1354_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1354_run0_eq : (box17503_8_gram1352_right.bind (run row17503Orientation.signs 8 0x93a8a94343814251215093a851a484a354a3a943438193a884a3a9436052438151a850a884a34381)) = box17503_8_gram1354_run0 := by decide +kernel

private def box17503_8_gram1354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1354_run0.bind (run row17503Orientation.signs 8 0x93a8a94343814251215093a851a484a354a3a943438193a8))).map Grid.toRows)
private def box17503_8_gram1354_run8 : Option (Grid 11) := box17503_8_gram1354_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1354_run8_eq : (box17503_8_gram1354_run0.bind (run row17503Orientation.signs 8 0x93a8a94343814251215093a851a484a354a3a943438193a8)) = box17503_8_gram1354_run8 := by decide +kernel

private def box17503_8_gram1354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1354_run8.bind (run row17503Orientation.signs 4 0x93a8a94343814251))).map Grid.toRows)
private def box17503_8_gram1354_run16 : Option (Grid 11) := box17503_8_gram1354_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1354_run16_eq : (box17503_8_gram1354_run8.bind (run row17503Orientation.signs 4 0x93a8a94343814251)) = box17503_8_gram1354_run16 := by decide +kernel

private theorem box17503_8_gram1354_run : box17503_8_gram1352_right.bind (run row17503Orientation.signs 20 0x93a8a94343814251215093a851a484a354a3a943438193a884a3a9436052438151a850a884a34381) = box17503_8_gram1354_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a8a94343814251215093a851a484a354a3a943438193a884a3a9436052438151a850a884a34381 box17503_8_gram1354_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a94343814251215093a851a484a354a3a943438193a8 box17503_8_gram1354_run8_eq (box17503_8_gram1354_run16_eq))

private def box17503_8_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1354_run16 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1354_left : Option (Grid 11) := box17503_8_gram1354_leftRows.map Grid.ofRows
private theorem box17503_8_gram1354_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1354_run16 0 0 1 8 (136899671002453) false = box17503_8_gram1354_left := by decide +kernel

private def box17503_8_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1354_run16 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1354_right : Option (Grid 11) := box17503_8_gram1354_rightRows.map Grid.ofRows
private theorem box17503_8_gram1354_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1354_run16 0 0 1 8 (136899671002453) true = box17503_8_gram1354_right := by decide +kernel

private def box17503_8_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1354_left.bind (run row17503Orientation.signs 8 0x428082408420429682959285408182a06480a250425095a850a886a754a3a94387a184a140a14381a0818031))).map Grid.toRows)
private def box17503_8_gram1355_run0 : Option (Grid 11) := box17503_8_gram1355_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1355_run0_eq : (box17503_8_gram1354_left.bind (run row17503Orientation.signs 8 0x428082408420429682959285408182a06480a250425095a850a886a754a3a94387a184a140a14381a0818031)) = box17503_8_gram1355_run0 := by decide +kernel

private def box17503_8_gram1355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1355_run0.bind (run row17503Orientation.signs 8 0x428082408420429682959285408182a06480a250425095a850a886a7))).map Grid.toRows)
private def box17503_8_gram1355_run8 : Option (Grid 11) := box17503_8_gram1355_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1355_run8_eq : (box17503_8_gram1355_run0.bind (run row17503Orientation.signs 8 0x428082408420429682959285408182a06480a250425095a850a886a7)) = box17503_8_gram1355_run8 := by decide +kernel

private def box17503_8_gram1355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1355_run8.bind (run row17503Orientation.signs 6 0x428082408420429682959285))).map Grid.toRows)
private def box17503_8_gram1355_run16 : Option (Grid 11) := box17503_8_gram1355_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1355_run16_eq : (box17503_8_gram1355_run8.bind (run row17503Orientation.signs 6 0x428082408420429682959285)) = box17503_8_gram1355_run16 := by decide +kernel

private theorem box17503_8_gram1355_run : box17503_8_gram1354_left.bind (run row17503Orientation.signs 22 0x428082408420429682959285408182a06480a250425095a850a886a754a3a94387a184a140a14381a0818031) = box17503_8_gram1355_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x428082408420429682959285408182a06480a250425095a850a886a754a3a94387a184a140a14381a0818031 box17503_8_gram1355_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x428082408420429682959285408182a06480a250425095a850a886a7 box17503_8_gram1355_run8_eq (box17503_8_gram1355_run16_eq))

def box17503_8_gram1355 : Tree 11 := .close 22 0x428082408420429682959285408182a06480a250425095a850a886a754a3a94387a184a140a14381a0818031
private theorem box17503_8_gram1355_checked : box17503_8_gram1355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1354_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1355_run (by decide +kernel)

private def box17503_8_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1354_right.bind (run row17503Orientation.signs 8 0x842082a94296829592a382a3a253a9434381a25142516480215095a893a853a851a850a886a751a484a354a3a94387a184a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1356_run0 : Option (Grid 11) := box17503_8_gram1356_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1356_run0_eq : (box17503_8_gram1354_right.bind (run row17503Orientation.signs 8 0x842082a94296829592a382a3a253a9434381a25142516480215095a893a853a851a850a886a751a484a354a3a94387a184a140a1a3814381a0818031)) = box17503_8_gram1356_run0 := by decide +kernel

private def box17503_8_gram1356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1356_run0.bind (run row17503Orientation.signs 8 0x842082a94296829592a382a3a253a9434381a25142516480215095a893a853a851a850a886a751a484a354a3))).map Grid.toRows)
private def box17503_8_gram1356_run8 : Option (Grid 11) := box17503_8_gram1356_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1356_run8_eq : (box17503_8_gram1356_run0.bind (run row17503Orientation.signs 8 0x842082a94296829592a382a3a253a9434381a25142516480215095a893a853a851a850a886a751a484a354a3)) = box17503_8_gram1356_run8 := by decide +kernel

private def box17503_8_gram1356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1356_run8.bind (run row17503Orientation.signs 8 0x842082a94296829592a382a3a253a9434381a25142516480215095a8))).map Grid.toRows)
private def box17503_8_gram1356_run16 : Option (Grid 11) := box17503_8_gram1356_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1356_run16_eq : (box17503_8_gram1356_run8.bind (run row17503Orientation.signs 8 0x842082a94296829592a382a3a253a9434381a25142516480215095a8)) = box17503_8_gram1356_run16 := by decide +kernel

private def box17503_8_gram1356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1356_run16.bind (run row17503Orientation.signs 6 0x842082a94296829592a382a3))).map Grid.toRows)
private def box17503_8_gram1356_run24 : Option (Grid 11) := box17503_8_gram1356_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1356_run24_eq : (box17503_8_gram1356_run16.bind (run row17503Orientation.signs 6 0x842082a94296829592a382a3)) = box17503_8_gram1356_run24 := by decide +kernel

private theorem box17503_8_gram1356_run : box17503_8_gram1354_right.bind (run row17503Orientation.signs 30 0x842082a94296829592a382a3a253a9434381a25142516480215095a893a853a851a850a886a751a484a354a3a94387a184a140a1a3814381a0818031) = box17503_8_gram1356_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x842082a94296829592a382a3a253a9434381a25142516480215095a893a853a851a850a886a751a484a354a3a94387a184a140a1a3814381a0818031 box17503_8_gram1356_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x842082a94296829592a382a3a253a9434381a25142516480215095a893a853a851a850a886a751a484a354a3 box17503_8_gram1356_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x842082a94296829592a382a3a253a9434381a25142516480215095a8 box17503_8_gram1356_run16_eq (box17503_8_gram1356_run24_eq)))

def box17503_8_gram1356 : Tree 11 := .close 30 0x842082a94296829592a382a3a253a9434381a25142516480215095a893a853a851a850a886a751a484a354a3a94387a184a140a1a3814381a0818031
private theorem box17503_8_gram1356_checked : box17503_8_gram1356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1354_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1356_run (by decide +kernel)

def box17503_8_gram1354 : Tree 11 := .split 20 0x93a8a94343814251215093a851a484a354a3a943438193a884a3a9436052438151a850a884a34381 1 8 (136899671002453) box17503_8_gram1355 box17503_8_gram1356
private theorem box17503_8_gram1354_checked : box17503_8_gram1354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1352_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1354_run box17503_8_gram1354_left_eq box17503_8_gram1354_right_eq box17503_8_gram1355_checked box17503_8_gram1356_checked

def box17503_8_gram1352 : Tree 11 := .split 5 0x95a3938184a1a941a031 8 10 (-84480884863233) box17503_8_gram1353 box17503_8_gram1354
private theorem box17503_8_gram1352_checked : box17503_8_gram1352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1351_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1352_run box17503_8_gram1352_left_eq box17503_8_gram1352_right_eq box17503_8_gram1353_checked box17503_8_gram1354_checked

private def box17503_8_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1351_right.bind (run row17503Orientation.signs 8 0x9052504295329381908192312150324051984296928591a451a495a354a3a94393814381a371425182a06480a250215053a891a851a850a886a791a451a484a3718387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_8_gram1357_run0 : Option (Grid 11) := box17503_8_gram1357_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1357_run0_eq : (box17503_8_gram1351_right.bind (run row17503Orientation.signs 8 0x9052504295329381908192312150324051984296928591a451a495a354a3a94393814381a371425182a06480a250215053a891a851a850a886a791a451a484a3718387a184a140a1a981a081a371a031)) = box17503_8_gram1357_run0 := by decide +kernel

private def box17503_8_gram1357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1357_run0.bind (run row17503Orientation.signs 8 0x9052504295329381908192312150324051984296928591a451a495a354a3a94393814381a371425182a06480a250215053a891a851a850a886a791a451a484a3))).map Grid.toRows)
private def box17503_8_gram1357_run8 : Option (Grid 11) := box17503_8_gram1357_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1357_run8_eq : (box17503_8_gram1357_run0.bind (run row17503Orientation.signs 8 0x9052504295329381908192312150324051984296928591a451a495a354a3a94393814381a371425182a06480a250215053a891a851a850a886a791a451a484a3)) = box17503_8_gram1357_run8 := by decide +kernel

private def box17503_8_gram1357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1357_run8.bind (run row17503Orientation.signs 8 0x9052504295329381908192312150324051984296928591a451a495a354a3a94393814381a371425182a06480a2502150))).map Grid.toRows)
private def box17503_8_gram1357_run16 : Option (Grid 11) := box17503_8_gram1357_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1357_run16_eq : (box17503_8_gram1357_run8.bind (run row17503Orientation.signs 8 0x9052504295329381908192312150324051984296928591a451a495a354a3a94393814381a371425182a06480a2502150)) = box17503_8_gram1357_run16 := by decide +kernel

private def box17503_8_gram1357_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1357_run16.bind (run row17503Orientation.signs 8 0x9052504295329381908192312150324051984296928591a451a495a354a3a943))).map Grid.toRows)
private def box17503_8_gram1357_run24 : Option (Grid 11) := box17503_8_gram1357_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1357_run24_eq : (box17503_8_gram1357_run16.bind (run row17503Orientation.signs 8 0x9052504295329381908192312150324051984296928591a451a495a354a3a943)) = box17503_8_gram1357_run24 := by decide +kernel

private def box17503_8_gram1357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1357_run24.bind (run row17503Orientation.signs 8 0x90525042953293819081923121503240))).map Grid.toRows)
private def box17503_8_gram1357_run32 : Option (Grid 11) := box17503_8_gram1357_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1357_run32_eq : (box17503_8_gram1357_run24.bind (run row17503Orientation.signs 8 0x90525042953293819081923121503240)) = box17503_8_gram1357_run32 := by decide +kernel

private theorem box17503_8_gram1357_run : box17503_8_gram1351_right.bind (run row17503Orientation.signs 40 0x9052504295329381908192312150324051984296928591a451a495a354a3a94393814381a371425182a06480a250215053a891a851a850a886a791a451a484a3718387a184a140a1a981a081a371a031) = box17503_8_gram1357_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9052504295329381908192312150324051984296928591a451a495a354a3a94393814381a371425182a06480a250215053a891a851a850a886a791a451a484a3718387a184a140a1a981a081a371a031 box17503_8_gram1357_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9052504295329381908192312150324051984296928591a451a495a354a3a94393814381a371425182a06480a250215053a891a851a850a886a791a451a484a3 box17503_8_gram1357_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9052504295329381908192312150324051984296928591a451a495a354a3a94393814381a371425182a06480a2502150 box17503_8_gram1357_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9052504295329381908192312150324051984296928591a451a495a354a3a943 box17503_8_gram1357_run24_eq (box17503_8_gram1357_run32_eq))))

def box17503_8_gram1357 : Tree 11 := .close 40 0x9052504295329381908192312150324051984296928591a451a495a354a3a94393814381a371425182a06480a250215053a891a851a850a886a791a451a484a3718387a184a140a1a981a081a371a031
private theorem box17503_8_gram1357_checked : box17503_8_gram1357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1351_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1357_run (by decide +kernel)

def box17503_8_gram1351 : Tree 11 := .split 26 0x91a4a943605250a85043903153a854a354a193814381a371a94153a891a851a891a451a4718387a184a140a1a981a381a0818031 1 10 (185463671228634) box17503_8_gram1352 box17503_8_gram1357
private theorem box17503_8_gram1351_checked : box17503_8_gram1351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1337_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1351_run box17503_8_gram1351_left_eq box17503_8_gram1351_right_eq box17503_8_gram1352_checked box17503_8_gram1357_checked

def box17503_8_gram1337 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram1338 box17503_8_gram1351
theorem box17503_8_gram1337_checked : box17503_8_gram1337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1336_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1337_run box17503_8_gram1337_left_eq box17503_8_gram1337_right_eq box17503_8_gram1338_checked box17503_8_gram1351_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

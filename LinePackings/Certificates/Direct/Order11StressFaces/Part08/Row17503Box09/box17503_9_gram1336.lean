module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram1336_run : box17503_9_gram1310_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1310_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1310_right

private def box17503_9_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1310_right 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram1336_left : Option (Grid 11) := box17503_9_gram1336_leftRows.map Grid.ofRows
private theorem box17503_9_gram1336_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1310_right 0 0 1 8 (174126806918569) false = box17503_9_gram1336_left := by decide +kernel

private def box17503_9_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1310_right 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram1336_right : Option (Grid 11) := box17503_9_gram1336_rightRows.map Grid.ofRows
private theorem box17503_9_gram1336_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1310_right 0 0 1 8 (174126806918569) true = box17503_9_gram1336_right := by decide +kernel

private def box17503_9_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1336_left.bind (run row17503Orientation.signs 2 0x43818031))).map Grid.toRows)
private def box17503_9_gram1337_run0 : Option (Grid 11) := box17503_9_gram1337_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1337_run0_eq : (box17503_9_gram1336_left.bind (run row17503Orientation.signs 2 0x43818031)) = box17503_9_gram1337_run0 := by decide +kernel

private theorem box17503_9_gram1337_run : box17503_9_gram1336_left.bind (run row17503Orientation.signs 2 0x43818031) = box17503_9_gram1337_run0 :=
  box17503_9_gram1337_run0_eq

private def box17503_9_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1337_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram1337_left : Option (Grid 11) := box17503_9_gram1337_leftRows.map Grid.ofRows
private theorem box17503_9_gram1337_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1337_run0 0 0 1 10 (110497207829156) false = box17503_9_gram1337_left := by decide +kernel

private def box17503_9_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1337_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram1337_right : Option (Grid 11) := box17503_9_gram1337_rightRows.map Grid.ofRows
private theorem box17503_9_gram1337_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1337_run0 0 0 1 10 (110497207829156) true = box17503_9_gram1337_right := by decide +kernel

private def box17503_9_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1337_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_9_gram1338_run0 : Option (Grid 11) := box17503_9_gram1338_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1338_run0_eq : (box17503_9_gram1337_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_9_gram1338_run0 := by decide +kernel

private theorem box17503_9_gram1338_run : box17503_9_gram1337_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_9_gram1338_run0 :=
  box17503_9_gram1338_run0_eq

def box17503_9_gram1338 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_9_gram1338_checked : box17503_9_gram1338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1337_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1338_run (by decide +kernel)

private def box17503_9_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1337_right.bind (run row17503Orientation.signs 5 0x9381918487a384a1a381))).map Grid.toRows)
private def box17503_9_gram1339_run0 : Option (Grid 11) := box17503_9_gram1339_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1339_run0_eq : (box17503_9_gram1337_right.bind (run row17503Orientation.signs 5 0x9381918487a384a1a381)) = box17503_9_gram1339_run0 := by decide +kernel

private theorem box17503_9_gram1339_run : box17503_9_gram1337_right.bind (run row17503Orientation.signs 5 0x9381918487a384a1a381) = box17503_9_gram1339_run0 :=
  box17503_9_gram1339_run0_eq

private def box17503_9_gram1339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1339_run0 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1339_left : Option (Grid 11) := box17503_9_gram1339_leftRows.map Grid.ofRows
private theorem box17503_9_gram1339_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1339_run0 0 0 8 10 (-9903862959274) false = box17503_9_gram1339_left := by decide +kernel

private def box17503_9_gram1339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1339_run0 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1339_right : Option (Grid 11) := box17503_9_gram1339_rightRows.map Grid.ofRows
private theorem box17503_9_gram1339_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1339_run0 0 0 8 10 (-9903862959274) true = box17503_9_gram1339_right := by decide +kernel

private def box17503_9_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1339_left.bind (run row17503Orientation.signs 8 0x93212130321021977296927691849781923184a03270723093a8a974918374a140a19781a3717451703154a871a851a8a087708387a1))).map Grid.toRows)
private def box17503_9_gram1340_run0 : Option (Grid 11) := box17503_9_gram1340_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1340_run0_eq : (box17503_9_gram1339_left.bind (run row17503Orientation.signs 8 0x93212130321021977296927691849781923184a03270723093a8a974918374a140a19781a3717451703154a871a851a8a087708387a1)) = box17503_9_gram1340_run0 := by decide +kernel

private def box17503_9_gram1340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1340_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927691849781923184a03270723093a8a974918374a140a19781a371))).map Grid.toRows)
private def box17503_9_gram1340_run8 : Option (Grid 11) := box17503_9_gram1340_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1340_run8_eq : (box17503_9_gram1340_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927691849781923184a03270723093a8a974918374a140a19781a371)) = box17503_9_gram1340_run8 := by decide +kernel

private def box17503_9_gram1340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1340_run8.bind (run row17503Orientation.signs 8 0x93212130321021977296927691849781923184a03270))).map Grid.toRows)
private def box17503_9_gram1340_run16 : Option (Grid 11) := box17503_9_gram1340_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1340_run16_eq : (box17503_9_gram1340_run8.bind (run row17503Orientation.signs 8 0x93212130321021977296927691849781923184a03270)) = box17503_9_gram1340_run16 := by decide +kernel

private def box17503_9_gram1340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1340_run16.bind (run row17503Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box17503_9_gram1340_run24 : Option (Grid 11) := box17503_9_gram1340_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1340_run24_eq : (box17503_9_gram1340_run16.bind (run row17503Orientation.signs 3 0x932121303210)) = box17503_9_gram1340_run24 := by decide +kernel

private theorem box17503_9_gram1340_run : box17503_9_gram1339_left.bind (run row17503Orientation.signs 27 0x93212130321021977296927691849781923184a03270723093a8a974918374a140a19781a3717451703154a871a851a8a087708387a1) = box17503_9_gram1340_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x93212130321021977296927691849781923184a03270723093a8a974918374a140a19781a3717451703154a871a851a8a087708387a1 box17503_9_gram1340_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x93212130321021977296927691849781923184a03270723093a8a974918374a140a19781a371 box17503_9_gram1340_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x93212130321021977296927691849781923184a03270 box17503_9_gram1340_run16_eq (box17503_9_gram1340_run24_eq)))

def box17503_9_gram1340 : Tree 11 := .close 27 0x93212130321021977296927691849781923184a03270723093a8a974918374a140a19781a3717451703154a871a851a8a087708387a1
private theorem box17503_9_gram1340_checked : box17503_9_gram1340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1339_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1340_run (by decide +kernel)

private def box17503_9_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1339_right.bind (run row17503Orientation.signs 8 0x90769084605440a19781a08165719031803184a054a051a850a86198a187a087718351837083817387a1403175a853a8439887a384a1))).map Grid.toRows)
private def box17503_9_gram1341_run0 : Option (Grid 11) := box17503_9_gram1341_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1341_run0_eq : (box17503_9_gram1339_right.bind (run row17503Orientation.signs 8 0x90769084605440a19781a08165719031803184a054a051a850a86198a187a087718351837083817387a1403175a853a8439887a384a1)) = box17503_9_gram1341_run0 := by decide +kernel

private def box17503_9_gram1341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1341_run0.bind (run row17503Orientation.signs 8 0x90769084605440a19781a08165719031803184a054a051a850a86198a187a087718351837083))).map Grid.toRows)
private def box17503_9_gram1341_run8 : Option (Grid 11) := box17503_9_gram1341_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1341_run8_eq : (box17503_9_gram1341_run0.bind (run row17503Orientation.signs 8 0x90769084605440a19781a08165719031803184a054a051a850a86198a187a087718351837083)) = box17503_9_gram1341_run8 := by decide +kernel

private def box17503_9_gram1341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1341_run8.bind (run row17503Orientation.signs 8 0x90769084605440a19781a08165719031803184a054a0))).map Grid.toRows)
private def box17503_9_gram1341_run16 : Option (Grid 11) := box17503_9_gram1341_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1341_run16_eq : (box17503_9_gram1341_run8.bind (run row17503Orientation.signs 8 0x90769084605440a19781a08165719031803184a054a0)) = box17503_9_gram1341_run16 := by decide +kernel

private def box17503_9_gram1341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1341_run16.bind (run row17503Orientation.signs 3 0x907690846054))).map Grid.toRows)
private def box17503_9_gram1341_run24 : Option (Grid 11) := box17503_9_gram1341_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1341_run24_eq : (box17503_9_gram1341_run16.bind (run row17503Orientation.signs 3 0x907690846054)) = box17503_9_gram1341_run24 := by decide +kernel

private theorem box17503_9_gram1341_run : box17503_9_gram1339_right.bind (run row17503Orientation.signs 27 0x90769084605440a19781a08165719031803184a054a051a850a86198a187a087718351837083817387a1403175a853a8439887a384a1) = box17503_9_gram1341_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x90769084605440a19781a08165719031803184a054a051a850a86198a187a087718351837083817387a1403175a853a8439887a384a1 box17503_9_gram1341_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x90769084605440a19781a08165719031803184a054a051a850a86198a187a087718351837083 box17503_9_gram1341_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x90769084605440a19781a08165719031803184a054a0 box17503_9_gram1341_run16_eq (box17503_9_gram1341_run24_eq)))

def box17503_9_gram1341 : Tree 11 := .close 27 0x90769084605440a19781a08165719031803184a054a051a850a86198a187a087718351837083817387a1403175a853a8439887a384a1
private theorem box17503_9_gram1341_checked : box17503_9_gram1341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1339_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1341_run (by decide +kernel)

def box17503_9_gram1339 : Tree 11 := .split 5 0x9381918487a384a1a381 8 10 (-9903862959274) box17503_9_gram1340 box17503_9_gram1341
private theorem box17503_9_gram1339_checked : box17503_9_gram1339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1337_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1339_run box17503_9_gram1339_left_eq box17503_9_gram1339_right_eq box17503_9_gram1340_checked box17503_9_gram1341_checked

def box17503_9_gram1337 : Tree 11 := .split 2 0x43818031 1 10 (110497207829156) box17503_9_gram1338 box17503_9_gram1339
private theorem box17503_9_gram1337_checked : box17503_9_gram1337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1336_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1337_run box17503_9_gram1337_left_eq box17503_9_gram1337_right_eq box17503_9_gram1338_checked box17503_9_gram1339_checked

private def box17503_9_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1336_right.bind (run row17503Orientation.signs 8 0x4381904151a89184918384a184318031))).map Grid.toRows)
private def box17503_9_gram1342_run0 : Option (Grid 11) := box17503_9_gram1342_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1342_run0_eq : (box17503_9_gram1336_right.bind (run row17503Orientation.signs 8 0x4381904151a89184918384a184318031)) = box17503_9_gram1342_run0 := by decide +kernel

private theorem box17503_9_gram1342_run : box17503_9_gram1336_right.bind (run row17503Orientation.signs 8 0x4381904151a89184918384a184318031) = box17503_9_gram1342_run0 :=
  box17503_9_gram1342_run0_eq

private def box17503_9_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1342_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram1342_left : Option (Grid 11) := box17503_9_gram1342_leftRows.map Grid.ofRows
private theorem box17503_9_gram1342_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1342_run0 0 0 1 10 (110497207829156) false = box17503_9_gram1342_left := by decide +kernel

private def box17503_9_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1342_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram1342_right : Option (Grid 11) := box17503_9_gram1342_rightRows.map Grid.ofRows
private theorem box17503_9_gram1342_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1342_run0 0 0 1 10 (110497207829156) true = box17503_9_gram1342_right := by decide +kernel

private def box17503_9_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1342_left.bind (run row17503Orientation.signs 8 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8a941918393a8a941918393a8a371a94175a871a8a3879183708387a19381745187a59184918375a184a154a1a3819381))).map Grid.toRows)
private def box17503_9_gram1343_run0 : Option (Grid 11) := box17503_9_gram1343_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1343_run0_eq : (box17503_9_gram1342_left.bind (run row17503Orientation.signs 8 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8a941918393a8a941918393a8a371a94175a871a8a3879183708387a19381745187a59184918375a184a154a1a3819381)) = box17503_9_gram1343_run0 := by decide +kernel

private def box17503_9_gram1343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1343_run0.bind (run row17503Orientation.signs 8 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8a941918393a8a941918393a8a371a94175a871a8a3879183708387a193817451))).map Grid.toRows)
private def box17503_9_gram1343_run8 : Option (Grid 11) := box17503_9_gram1343_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1343_run8_eq : (box17503_9_gram1343_run0.bind (run row17503Orientation.signs 8 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8a941918393a8a941918393a8a371a94175a871a8a3879183708387a193817451)) = box17503_9_gram1343_run8 := by decide +kernel

private def box17503_9_gram1343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1343_run8.bind (run row17503Orientation.signs 8 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8a941918393a8a941918393a8a371a941))).map Grid.toRows)
private def box17503_9_gram1343_run16 : Option (Grid 11) := box17503_9_gram1343_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1343_run16_eq : (box17503_9_gram1343_run8.bind (run row17503Orientation.signs 8 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8a941918393a8a941918393a8a371a941)) = box17503_9_gram1343_run16 := by decide +kernel

private def box17503_9_gram1343_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1343_run16.bind (run row17503Orientation.signs 8 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8))).map Grid.toRows)
private def box17503_9_gram1343_run24 : Option (Grid 11) := box17503_9_gram1343_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1343_run24_eq : (box17503_9_gram1343_run16.bind (run row17503Orientation.signs 8 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8)) = box17503_9_gram1343_run24 := by decide +kernel

private def box17503_9_gram1343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1343_run24.bind (run row17503Orientation.signs 8 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a983))).map Grid.toRows)
private def box17503_9_gram1343_run32 : Option (Grid 11) := box17503_9_gram1343_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1343_run32_eq : (box17503_9_gram1343_run24.bind (run row17503Orientation.signs 8 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a983)) = box17503_9_gram1343_run32 := by decide +kernel

private def box17503_9_gram1343_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1343_run32.bind (run row17503Orientation.signs 5 0x93a891a8a9839183a941))).map Grid.toRows)
private def box17503_9_gram1343_run40 : Option (Grid 11) := box17503_9_gram1343_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1343_run40_eq : (box17503_9_gram1343_run32.bind (run row17503Orientation.signs 5 0x93a891a8a9839183a941)) = box17503_9_gram1343_run40 := by decide +kernel

private theorem box17503_9_gram1343_run : box17503_9_gram1342_left.bind (run row17503Orientation.signs 45 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8a941918393a8a941918393a8a371a94175a871a8a3879183708387a19381745187a59184918375a184a154a1a3819381) = box17503_9_gram1343_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8a941918393a8a941918393a8a371a94175a871a8a3879183708387a19381745187a59184918375a184a154a1a3819381 box17503_9_gram1343_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8a941918393a8a941918393a8a371a94175a871a8a3879183708387a193817451 box17503_9_gram1343_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8a941918393a8a941918393a8a371a941 box17503_9_gram1343_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8 box17503_9_gram1343_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a983 box17503_9_gram1343_run32_eq (box17503_9_gram1343_run40_eq)))))

private def box17503_9_gram1343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1343_run40 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1343_left : Option (Grid 11) := box17503_9_gram1343_leftRows.map Grid.ofRows
private theorem box17503_9_gram1343_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1343_run40 0 0 8 10 (-9903862959274) false = box17503_9_gram1343_left := by decide +kernel

private def box17503_9_gram1343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1343_run40 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1343_right : Option (Grid 11) := box17503_9_gram1343_rightRows.map Grid.ofRows
private theorem box17503_9_gram1343_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1343_run40 0 0 8 10 (-9903862959274) true = box17503_9_gram1343_right := by decide +kernel

private def box17503_9_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1343_left.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a9839183508340a1a941723097a893a853a891a850a8a087a983918354a1a371a251a941703193a891a871a851a8a387a9839183a941))).map Grid.toRows)
private def box17503_9_gram1344_run0 : Option (Grid 11) := box17503_9_gram1344_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1344_run0_eq : (box17503_9_gram1343_left.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a9839183508340a1a941723097a893a853a891a850a8a087a983918354a1a371a251a941703193a891a871a851a8a387a9839183a941)) = box17503_9_gram1344_run0 := by decide +kernel

private def box17503_9_gram1344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1344_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a9839183508340a1a941723097a893a853a891a850a8a087a983918354a1a371a251a9417031))).map Grid.toRows)
private def box17503_9_gram1344_run8 : Option (Grid 11) := box17503_9_gram1344_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1344_run8_eq : (box17503_9_gram1344_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a9839183508340a1a941723097a893a853a891a850a8a087a983918354a1a371a251a9417031)) = box17503_9_gram1344_run8 := by decide +kernel

private def box17503_9_gram1344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1344_run8.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a9839183508340a1a941723097a893a853a891a850a8))).map Grid.toRows)
private def box17503_9_gram1344_run16 : Option (Grid 11) := box17503_9_gram1344_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1344_run16_eq : (box17503_9_gram1344_run8.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a9839183508340a1a941723097a893a853a891a850a8)) = box17503_9_gram1344_run16 := by decide +kernel

private def box17503_9_gram1344_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1344_run16.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a98391835083))).map Grid.toRows)
private def box17503_9_gram1344_run24 : Option (Grid 11) := box17503_9_gram1344_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1344_run24_eq : (box17503_9_gram1344_run16.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a98391835083)) = box17503_9_gram1344_run24 := by decide +kernel

private def box17503_9_gram1344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1344_run24.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291))).map Grid.toRows)
private def box17503_9_gram1344_run32 : Option (Grid 11) := box17503_9_gram1344_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1344_run32_eq : (box17503_9_gram1344_run24.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291)) = box17503_9_gram1344_run32 := by decide +kernel

private def box17503_9_gram1344_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1344_run32.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a290a9809580a94095402130))).map Grid.toRows)
private def box17503_9_gram1344_run40 : Option (Grid 11) := box17503_9_gram1344_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1344_run40_eq : (box17503_9_gram1344_run32.bind (run row17503Orientation.signs 8 0x40988094905292a1a251a290a9809580a94095402130)) = box17503_9_gram1344_run40 := by decide +kernel

private def box17503_9_gram1344_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1344_run40.bind (run row17503Orientation.signs 3 0x409880949052))).map Grid.toRows)
private def box17503_9_gram1344_run48 : Option (Grid 11) := box17503_9_gram1344_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1344_run48_eq : (box17503_9_gram1344_run40.bind (run row17503Orientation.signs 3 0x409880949052)) = box17503_9_gram1344_run48 := by decide +kernel

private theorem box17503_9_gram1344_run : box17503_9_gram1343_left.bind (run row17503Orientation.signs 51 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a9839183508340a1a941723097a893a853a891a850a8a087a983918354a1a371a251a941703193a891a871a851a8a387a9839183a941) = box17503_9_gram1344_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a9839183508340a1a941723097a893a853a891a850a8a087a983918354a1a371a251a941703193a891a871a851a8a387a9839183a941 box17503_9_gram1344_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a9839183508340a1a941723097a893a853a891a850a8a087a983918354a1a371a251a9417031 box17503_9_gram1344_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a9839183508340a1a941723097a893a853a891a850a8 box17503_9_gram1344_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a98391835083 box17503_9_gram1344_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291 box17503_9_gram1344_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094905292a1a251a290a9809580a94095402130 box17503_9_gram1344_run40_eq (box17503_9_gram1344_run48_eq))))))

def box17503_9_gram1344 : Tree 11 := .close 51 0x40988094905292a1a251a290a9809580a9409540213091a890a8927632a5905295a192a1a291a94197a895a891a89276a9839183508340a1a941723097a893a853a891a850a8a087a983918354a1a371a251a941703193a891a871a851a8a387a9839183a941
private theorem box17503_9_gram1344_checked : box17503_9_gram1344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1343_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1344_run (by decide +kernel)

private def box17503_9_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1343_right.bind (run row17503Orientation.signs 8 0x312021977296927697a491a4a98374a1a371725192313270723093a891a871a851a881a7a3877285a983708387a1))).map Grid.toRows)
private def box17503_9_gram1345_run0 : Option (Grid 11) := box17503_9_gram1345_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1345_run0_eq : (box17503_9_gram1343_right.bind (run row17503Orientation.signs 8 0x312021977296927697a491a4a98374a1a371725192313270723093a891a871a851a881a7a3877285a983708387a1)) = box17503_9_gram1345_run0 := by decide +kernel

private def box17503_9_gram1345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1345_run0.bind (run row17503Orientation.signs 8 0x312021977296927697a491a4a98374a1a371725192313270723093a891a8))).map Grid.toRows)
private def box17503_9_gram1345_run8 : Option (Grid 11) := box17503_9_gram1345_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1345_run8_eq : (box17503_9_gram1345_run0.bind (run row17503Orientation.signs 8 0x312021977296927697a491a4a98374a1a371725192313270723093a891a8)) = box17503_9_gram1345_run8 := by decide +kernel

private def box17503_9_gram1345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1345_run8.bind (run row17503Orientation.signs 7 0x312021977296927697a491a4a983))).map Grid.toRows)
private def box17503_9_gram1345_run16 : Option (Grid 11) := box17503_9_gram1345_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1345_run16_eq : (box17503_9_gram1345_run8.bind (run row17503Orientation.signs 7 0x312021977296927697a491a4a983)) = box17503_9_gram1345_run16 := by decide +kernel

private theorem box17503_9_gram1345_run : box17503_9_gram1343_right.bind (run row17503Orientation.signs 23 0x312021977296927697a491a4a98374a1a371725192313270723093a891a871a851a881a7a3877285a983708387a1) = box17503_9_gram1345_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312021977296927697a491a4a98374a1a371725192313270723093a891a871a851a881a7a3877285a983708387a1 box17503_9_gram1345_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312021977296927697a491a4a98374a1a371725192313270723093a891a8 box17503_9_gram1345_run8_eq (box17503_9_gram1345_run16_eq))

def box17503_9_gram1345 : Tree 11 := .close 23 0x312021977296927697a491a4a98374a1a371725192313270723093a891a871a851a881a7a3877285a983708387a1
private theorem box17503_9_gram1345_checked : box17503_9_gram1345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1343_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1345_run (by decide +kernel)

def box17503_9_gram1343 : Tree 11 := .split 45 0x93a891a8a9839183a94193a891a8a9839183a94193a891a8a9839183a94193a8a9839183a94193a891a8a941918393a8a941918393a8a371a94175a871a8a3879183708387a19381745187a59184918375a184a154a1a3819381 8 10 (-9903862959274) box17503_9_gram1344 box17503_9_gram1345
private theorem box17503_9_gram1343_checked : box17503_9_gram1343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1342_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1343_run box17503_9_gram1343_left_eq box17503_9_gram1343_right_eq box17503_9_gram1344_checked box17503_9_gram1345_checked

private def box17503_9_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1342_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381a0879183708387a1938187a5918375a19381a25151a4918484a1))).map Grid.toRows)
private def box17503_9_gram1346_run0 : Option (Grid 11) := box17503_9_gram1346_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1346_run0_eq : (box17503_9_gram1342_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381a0879183708387a1938187a5918375a19381a25151a4918484a1)) = box17503_9_gram1346_run0 := by decide +kernel

private def box17503_9_gram1346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1346_run0.bind (run row17503Orientation.signs 8 0x918393819183938191839381a0879183708387a19381))).map Grid.toRows)
private def box17503_9_gram1346_run8 : Option (Grid 11) := box17503_9_gram1346_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1346_run8_eq : (box17503_9_gram1346_run0.bind (run row17503Orientation.signs 8 0x918393819183938191839381a0879183708387a19381)) = box17503_9_gram1346_run8 := by decide +kernel

private def box17503_9_gram1346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1346_run8.bind (run row17503Orientation.signs 3 0x918393819183))).map Grid.toRows)
private def box17503_9_gram1346_run16 : Option (Grid 11) := box17503_9_gram1346_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1346_run16_eq : (box17503_9_gram1346_run8.bind (run row17503Orientation.signs 3 0x918393819183)) = box17503_9_gram1346_run16 := by decide +kernel

private theorem box17503_9_gram1346_run : box17503_9_gram1342_right.bind (run row17503Orientation.signs 19 0x918393819183938191839381a0879183708387a1938187a5918375a19381a25151a4918484a1) = box17503_9_gram1346_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x918393819183938191839381a0879183708387a1938187a5918375a19381a25151a4918484a1 box17503_9_gram1346_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x918393819183938191839381a0879183708387a19381 box17503_9_gram1346_run8_eq (box17503_9_gram1346_run16_eq))

private def box17503_9_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1346_run16 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1346_left : Option (Grid 11) := box17503_9_gram1346_leftRows.map Grid.ofRows
private theorem box17503_9_gram1346_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1346_run16 0 0 8 10 (-9903862959274) false = box17503_9_gram1346_left := by decide +kernel

private def box17503_9_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1346_run16 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1346_right : Option (Grid 11) := box17503_9_gram1346_rightRows.map Grid.ofRows
private theorem box17503_9_gram1346_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1346_run16 0 0 8 10 (-9903862959274) true = box17503_9_gram1346_right := by decide +kernel

private def box17503_9_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1346_left.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a8a941918393a8a37171a8a381a941))).map Grid.toRows)
private def box17503_9_gram1347_run0 : Option (Grid 11) := box17503_9_gram1347_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1347_run0_eq : (box17503_9_gram1346_left.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a8a941918393a8a37171a8a381a941)) = box17503_9_gram1347_run0 := by decide +kernel

private def box17503_9_gram1347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1347_run0.bind (run row17503Orientation.signs 4 0x93a891a8a9419183))).map Grid.toRows)
private def box17503_9_gram1347_run8 : Option (Grid 11) := box17503_9_gram1347_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1347_run8_eq : (box17503_9_gram1347_run0.bind (run row17503Orientation.signs 4 0x93a891a8a9419183)) = box17503_9_gram1347_run8 := by decide +kernel

private theorem box17503_9_gram1347_run : box17503_9_gram1346_left.bind (run row17503Orientation.signs 12 0x93a891a8a941918393a8a941918393a8a37171a8a381a941) = box17503_9_gram1347_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a891a8a941918393a8a941918393a8a37171a8a381a941 box17503_9_gram1347_run0_eq (box17503_9_gram1347_run8_eq)

private def box17503_9_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1347_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1347_left : Option (Grid 11) := box17503_9_gram1347_leftRows.map Grid.ofRows
private theorem box17503_9_gram1347_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1347_run8 0 0 1 8 (186321595754437) false = box17503_9_gram1347_left := by decide +kernel

private def box17503_9_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1347_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1347_right : Option (Grid 11) := box17503_9_gram1347_rightRows.map Grid.ofRows
private theorem box17503_9_gram1347_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1347_run8 0 0 1 8 (186321595754437) true = box17503_9_gram1347_right := by decide +kernel

private def box17503_9_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1347_left.bind (run row17503Orientation.signs 8 0x409890766072729692a1a251a941403197a851a870a84398918487a184a1a981a0818031))).map Grid.toRows)
private def box17503_9_gram1348_run0 : Option (Grid 11) := box17503_9_gram1348_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1348_run0_eq : (box17503_9_gram1347_left.bind (run row17503Orientation.signs 8 0x409890766072729692a1a251a941403197a851a870a84398918487a184a1a981a0818031)) = box17503_9_gram1348_run0 := by decide +kernel

private def box17503_9_gram1348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1348_run0.bind (run row17503Orientation.signs 8 0x409890766072729692a1a251a941403197a851a8))).map Grid.toRows)
private def box17503_9_gram1348_run8 : Option (Grid 11) := box17503_9_gram1348_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1348_run8_eq : (box17503_9_gram1348_run0.bind (run row17503Orientation.signs 8 0x409890766072729692a1a251a941403197a851a8)) = box17503_9_gram1348_run8 := by decide +kernel

private def box17503_9_gram1348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1348_run8.bind (run row17503Orientation.signs 2 0x40989076))).map Grid.toRows)
private def box17503_9_gram1348_run16 : Option (Grid 11) := box17503_9_gram1348_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1348_run16_eq : (box17503_9_gram1348_run8.bind (run row17503Orientation.signs 2 0x40989076)) = box17503_9_gram1348_run16 := by decide +kernel

private theorem box17503_9_gram1348_run : box17503_9_gram1347_left.bind (run row17503Orientation.signs 18 0x409890766072729692a1a251a941403197a851a870a84398918487a184a1a981a0818031) = box17503_9_gram1348_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x409890766072729692a1a251a941403197a851a870a84398918487a184a1a981a0818031 box17503_9_gram1348_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x409890766072729692a1a251a941403197a851a8 box17503_9_gram1348_run8_eq (box17503_9_gram1348_run16_eq))

def box17503_9_gram1348 : Tree 11 := .close 18 0x409890766072729692a1a251a941403197a851a870a84398918487a184a1a981a0818031
private theorem box17503_9_gram1348_checked : box17503_9_gram1348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1347_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1348_run (by decide +kernel)

private def box17503_9_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1347_right.bind (run row17503Orientation.signs 8 0xa97697a1a941a690a98091a890a8a098907691836072a94197a893a891a87296918392a1a94197a893a891a89183a251a94193a851a870a89184918384a1a381a081a9418031))).map Grid.toRows)
private def box17503_9_gram1349_run0 : Option (Grid 11) := box17503_9_gram1349_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1349_run0_eq : (box17503_9_gram1347_right.bind (run row17503Orientation.signs 8 0xa97697a1a941a690a98091a890a8a098907691836072a94197a893a891a87296918392a1a94197a893a891a89183a251a94193a851a870a89184918384a1a381a081a9418031)) = box17503_9_gram1349_run0 := by decide +kernel

private def box17503_9_gram1349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1349_run0.bind (run row17503Orientation.signs 8 0xa97697a1a941a690a98091a890a8a098907691836072a94197a893a891a87296918392a1a94197a893a891a89183a251a94193a851a8))).map Grid.toRows)
private def box17503_9_gram1349_run8 : Option (Grid 11) := box17503_9_gram1349_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1349_run8_eq : (box17503_9_gram1349_run0.bind (run row17503Orientation.signs 8 0xa97697a1a941a690a98091a890a8a098907691836072a94197a893a891a87296918392a1a94197a893a891a89183a251a94193a851a8)) = box17503_9_gram1349_run8 := by decide +kernel

private def box17503_9_gram1349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1349_run8.bind (run row17503Orientation.signs 8 0xa97697a1a941a690a98091a890a8a098907691836072a94197a893a891a87296918392a1a941))).map Grid.toRows)
private def box17503_9_gram1349_run16 : Option (Grid 11) := box17503_9_gram1349_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1349_run16_eq : (box17503_9_gram1349_run8.bind (run row17503Orientation.signs 8 0xa97697a1a941a690a98091a890a8a098907691836072a94197a893a891a87296918392a1a941)) = box17503_9_gram1349_run16 := by decide +kernel

private def box17503_9_gram1349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1349_run16.bind (run row17503Orientation.signs 8 0xa97697a1a941a690a98091a890a8a098907691836072))).map Grid.toRows)
private def box17503_9_gram1349_run24 : Option (Grid 11) := box17503_9_gram1349_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1349_run24_eq : (box17503_9_gram1349_run16.bind (run row17503Orientation.signs 8 0xa97697a1a941a690a98091a890a8a098907691836072)) = box17503_9_gram1349_run24 := by decide +kernel

private def box17503_9_gram1349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1349_run24.bind (run row17503Orientation.signs 3 0xa97697a1a941))).map Grid.toRows)
private def box17503_9_gram1349_run32 : Option (Grid 11) := box17503_9_gram1349_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1349_run32_eq : (box17503_9_gram1349_run24.bind (run row17503Orientation.signs 3 0xa97697a1a941)) = box17503_9_gram1349_run32 := by decide +kernel

private theorem box17503_9_gram1349_run : box17503_9_gram1347_right.bind (run row17503Orientation.signs 35 0xa97697a1a941a690a98091a890a8a098907691836072a94197a893a891a87296918392a1a94197a893a891a89183a251a94193a851a870a89184918384a1a381a081a9418031) = box17503_9_gram1349_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa97697a1a941a690a98091a890a8a098907691836072a94197a893a891a87296918392a1a94197a893a891a89183a251a94193a851a870a89184918384a1a381a081a9418031 box17503_9_gram1349_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa97697a1a941a690a98091a890a8a098907691836072a94197a893a891a87296918392a1a94197a893a891a89183a251a94193a851a8 box17503_9_gram1349_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa97697a1a941a690a98091a890a8a098907691836072a94197a893a891a87296918392a1a941 box17503_9_gram1349_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa97697a1a941a690a98091a890a8a098907691836072 box17503_9_gram1349_run24_eq (box17503_9_gram1349_run32_eq))))

def box17503_9_gram1349 : Tree 11 := .close 35 0xa97697a1a941a690a98091a890a8a098907691836072a94197a893a891a87296918392a1a94197a893a891a89183a251a94193a851a870a89184918384a1a381a081a9418031
private theorem box17503_9_gram1349_checked : box17503_9_gram1349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1347_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1349_run (by decide +kernel)

def box17503_9_gram1347 : Tree 11 := .split 12 0x93a891a8a941918393a8a941918393a8a37171a8a381a941 1 8 (186321595754437) box17503_9_gram1348 box17503_9_gram1349
private theorem box17503_9_gram1347_checked : box17503_9_gram1347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1346_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1347_run box17503_9_gram1347_left_eq box17503_9_gram1347_right_eq box17503_9_gram1348_checked box17503_9_gram1349_checked

private def box17503_9_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1346_right.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a941923197a893a891a89183a941213093a832a59183a9417031403193a853a871a84398a387a285918487a184a1a381a081a941))).map Grid.toRows)
private def box17503_9_gram1350_run0 : Option (Grid 11) := box17503_9_gram1350_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1350_run0_eq : (box17503_9_gram1346_right.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a941923197a893a891a89183a941213093a832a59183a9417031403193a853a871a84398a387a285918487a184a1a381a081a941)) = box17503_9_gram1350_run0 := by decide +kernel

private def box17503_9_gram1350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1350_run0.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a941923197a893a891a89183a941213093a832a59183a9417031403193a853a871a84398))).map Grid.toRows)
private def box17503_9_gram1350_run8 : Option (Grid 11) := box17503_9_gram1350_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1350_run8_eq : (box17503_9_gram1350_run0.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a941923197a893a891a89183a941213093a832a59183a9417031403193a853a871a84398)) = box17503_9_gram1350_run8 := by decide +kernel

private def box17503_9_gram1350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1350_run8.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a941923197a893a891a89183a941213093a832a5))).map Grid.toRows)
private def box17503_9_gram1350_run16 : Option (Grid 11) := box17503_9_gram1350_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1350_run16_eq : (box17503_9_gram1350_run8.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a941923197a893a891a89183a941213093a832a5)) = box17503_9_gram1350_run16 := by decide +kernel

private def box17503_9_gram1350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1350_run16.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a9419231))).map Grid.toRows)
private def box17503_9_gram1350_run24 : Option (Grid 11) := box17503_9_gram1350_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1350_run24_eq : (box17503_9_gram1350_run16.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a9419231)) = box17503_9_gram1350_run24 := by decide +kernel

private def box17503_9_gram1350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1350_run24.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a941903197a891a8729691839271a941))).map Grid.toRows)
private def box17503_9_gram1350_run32 : Option (Grid 11) := box17503_9_gram1350_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1350_run32_eq : (box17503_9_gram1350_run24.bind (run row17503Orientation.signs 8 0x84a08490a098409890766072a941903197a891a8729691839271a941)) = box17503_9_gram1350_run32 := by decide +kernel

private def box17503_9_gram1350_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1350_run32.bind (run row17503Orientation.signs 6 0x84a08490a098409890766072))).map Grid.toRows)
private def box17503_9_gram1350_run40 : Option (Grid 11) := box17503_9_gram1350_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1350_run40_eq : (box17503_9_gram1350_run32.bind (run row17503Orientation.signs 6 0x84a08490a098409890766072)) = box17503_9_gram1350_run40 := by decide +kernel

private theorem box17503_9_gram1350_run : box17503_9_gram1346_right.bind (run row17503Orientation.signs 46 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a941923197a893a891a89183a941213093a832a59183a9417031403193a853a871a84398a387a285918487a184a1a381a081a941) = box17503_9_gram1350_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a941923197a893a891a89183a941213093a832a59183a9417031403193a853a871a84398a387a285918487a184a1a381a081a941 box17503_9_gram1350_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a941923197a893a891a89183a941213093a832a59183a9417031403193a853a871a84398 box17503_9_gram1350_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a941923197a893a891a89183a941213093a832a5 box17503_9_gram1350_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a9419231 box17503_9_gram1350_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x84a08490a098409890766072a941903197a891a8729691839271a941 box17503_9_gram1350_run32_eq (box17503_9_gram1350_run40_eq)))))

def box17503_9_gram1350 : Tree 11 := .close 46 0x84a08490a098409890766072a941903197a891a8729691839271a941923197a893a891a872969183a941923197a893a891a89183a941213093a832a59183a9417031403193a853a871a84398a387a285918487a184a1a381a081a941
private theorem box17503_9_gram1350_checked : box17503_9_gram1350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1346_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1350_run (by decide +kernel)

def box17503_9_gram1346 : Tree 11 := .split 19 0x918393819183938191839381a0879183708387a1938187a5918375a19381a25151a4918484a1 8 10 (-9903862959274) box17503_9_gram1347 box17503_9_gram1350
private theorem box17503_9_gram1346_checked : box17503_9_gram1346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1342_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1346_run box17503_9_gram1346_left_eq box17503_9_gram1346_right_eq box17503_9_gram1347_checked box17503_9_gram1350_checked

def box17503_9_gram1342 : Tree 11 := .split 8 0x4381904151a89184918384a184318031 1 10 (110497207829156) box17503_9_gram1343 box17503_9_gram1346
private theorem box17503_9_gram1342_checked : box17503_9_gram1342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1336_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1342_run box17503_9_gram1342_left_eq box17503_9_gram1342_right_eq box17503_9_gram1343_checked box17503_9_gram1346_checked

def box17503_9_gram1336 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram1337 box17503_9_gram1342
theorem box17503_9_gram1336_checked : box17503_9_gram1336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1310_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1336_run box17503_9_gram1336_left_eq box17503_9_gram1336_right_eq box17503_9_gram1337_checked box17503_9_gram1342_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

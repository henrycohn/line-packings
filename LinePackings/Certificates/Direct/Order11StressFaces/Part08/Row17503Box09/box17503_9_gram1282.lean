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
private theorem box17503_9_gram1282_run : box17503_9_gram1281_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1281_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1281_left

private def box17503_9_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1281_left 0 0 1 10 (123071375937892) false).map Grid.toRows)
private def box17503_9_gram1282_left : Option (Grid 11) := box17503_9_gram1282_leftRows.map Grid.ofRows
private theorem box17503_9_gram1282_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1281_left 0 0 1 10 (123071375937892) false = box17503_9_gram1282_left := by decide +kernel

private def box17503_9_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1281_left 0 0 1 10 (123071375937892) true).map Grid.toRows)
private def box17503_9_gram1282_right : Option (Grid 11) := box17503_9_gram1282_rightRows.map Grid.ofRows
private theorem box17503_9_gram1282_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1281_left 0 0 1 10 (123071375937892) true = box17503_9_gram1282_right := by decide +kernel

private def box17503_9_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1282_left.bind (run row17503Orientation.signs 3 0xa083a381a371))).map Grid.toRows)
private def box17503_9_gram1283_run0 : Option (Grid 11) := box17503_9_gram1283_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1283_run0_eq : (box17503_9_gram1282_left.bind (run row17503Orientation.signs 3 0xa083a381a371)) = box17503_9_gram1283_run0 := by decide +kernel

private theorem box17503_9_gram1283_run : box17503_9_gram1282_left.bind (run row17503Orientation.signs 3 0xa083a381a371) = box17503_9_gram1283_run0 :=
  box17503_9_gram1283_run0_eq

private def box17503_9_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1283_run0 0 0 8 10 (-22478031068009) false).map Grid.toRows)
private def box17503_9_gram1283_left : Option (Grid 11) := box17503_9_gram1283_leftRows.map Grid.ofRows
private theorem box17503_9_gram1283_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1283_run0 0 0 8 10 (-22478031068009) false = box17503_9_gram1283_left := by decide +kernel

private def box17503_9_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1283_run0 0 0 8 10 (-22478031068009) true).map Grid.toRows)
private def box17503_9_gram1283_right : Option (Grid 11) := box17503_9_gram1283_rightRows.map Grid.ofRows
private theorem box17503_9_gram1283_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1283_run0 0 0 8 10 (-22478031068009) true = box17503_9_gram1283_right := by decide +kernel

private theorem box17503_9_gram1284_run : box17503_9_gram1283_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1283_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1283_left

private def box17503_9_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1283_left 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1284_left : Option (Grid 11) := box17503_9_gram1284_leftRows.map Grid.ofRows
private theorem box17503_9_gram1284_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1283_left 0 0 1 8 (125347651575098) false = box17503_9_gram1284_left := by decide +kernel

private def box17503_9_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1283_left 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1284_right : Option (Grid 11) := box17503_9_gram1284_rightRows.map Grid.ofRows
private theorem box17503_9_gram1284_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1283_left 0 0 1 8 (125347651575098) true = box17503_9_gram1284_right := by decide +kernel

private def box17503_9_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1284_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_9_gram1285_run0 : Option (Grid 11) := box17503_9_gram1285_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1285_run0_eq : (box17503_9_gram1284_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_9_gram1285_run0 := by decide +kernel

private theorem box17503_9_gram1285_run : box17503_9_gram1284_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_9_gram1285_run0 :=
  box17503_9_gram1285_run0_eq

def box17503_9_gram1285 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_9_gram1285_checked : box17503_9_gram1285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1284_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1285_run (by decide +kernel)

private def box17503_9_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1284_right.bind (run row17503Orientation.signs 5 0x518353a887a3a3818031))).map Grid.toRows)
private def box17503_9_gram1286_run0 : Option (Grid 11) := box17503_9_gram1286_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1286_run0_eq : (box17503_9_gram1284_right.bind (run row17503Orientation.signs 5 0x518353a887a3a3818031)) = box17503_9_gram1286_run0 := by decide +kernel

private theorem box17503_9_gram1286_run : box17503_9_gram1284_right.bind (run row17503Orientation.signs 5 0x518353a887a3a3818031) = box17503_9_gram1286_run0 :=
  box17503_9_gram1286_run0_eq

private def box17503_9_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1286_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram1286_left : Option (Grid 11) := box17503_9_gram1286_leftRows.map Grid.ofRows
private theorem box17503_9_gram1286_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1286_run0 0 0 1 10 (110497207829156) false = box17503_9_gram1286_left := by decide +kernel

private def box17503_9_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1286_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram1286_right : Option (Grid 11) := box17503_9_gram1286_rightRows.map Grid.ofRows
private theorem box17503_9_gram1286_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1286_run0 0 0 1 10 (110497207829156) true = box17503_9_gram1286_right := by decide +kernel

private def box17503_9_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1286_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_9_gram1287_run0 : Option (Grid 11) := box17503_9_gram1287_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1287_run0_eq : (box17503_9_gram1286_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_9_gram1287_run0 := by decide +kernel

private theorem box17503_9_gram1287_run : box17503_9_gram1286_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_9_gram1287_run0 :=
  box17503_9_gram1287_run0_eq

def box17503_9_gram1287 : Tree 11 := .close 2 0x817387a1
private theorem box17503_9_gram1287_checked : box17503_9_gram1287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1286_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1287_run (by decide +kernel)

private def box17503_9_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1286_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1a981978174819381a871a371873182a075a85187a087918471837083817387a175a1a25175a871a851a887a384a1a381))).map Grid.toRows)
private def box17503_9_gram1288_run0 : Option (Grid 11) := box17503_9_gram1288_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1288_run0_eq : (box17503_9_gram1286_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1a981978174819381a871a371873182a075a85187a087918471837083817387a175a1a25175a871a851a887a384a1a381)) = box17503_9_gram1288_run0 := by decide +kernel

private def box17503_9_gram1288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1288_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1a981978174819381a871a371873182a075a85187a087918471837083817387a1))).map Grid.toRows)
private def box17503_9_gram1288_run8 : Option (Grid 11) := box17503_9_gram1288_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1288_run8_eq : (box17503_9_gram1288_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1a981978174819381a871a371873182a075a85187a087918471837083817387a1)) = box17503_9_gram1288_run8 := by decide +kernel

private def box17503_9_gram1288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1288_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1a981978174819381a871a371873182a0))).map Grid.toRows)
private def box17503_9_gram1288_run16 : Option (Grid 11) := box17503_9_gram1288_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1288_run16_eq : (box17503_9_gram1288_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1a981978174819381a871a371873182a0)) = box17503_9_gram1288_run16 := by decide +kernel

private def box17503_9_gram1288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1288_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1))).map Grid.toRows)
private def box17503_9_gram1288_run24 : Option (Grid 11) := box17503_9_gram1288_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1288_run24_eq : (box17503_9_gram1288_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2857285a97475a174a1)) = box17503_9_gram1288_run24 := by decide +kernel

private def box17503_9_gram1288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1288_run24.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_9_gram1288_run32 : Option (Grid 11) := box17503_9_gram1288_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1288_run32_eq : (box17503_9_gram1288_run24.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_9_gram1288_run32 := by decide +kernel

private theorem box17503_9_gram1288_run : box17503_9_gram1286_right.bind (run row17503Orientation.signs 34 0x321032a921a993a89276a2857285a97475a174a1a981978174819381a871a371873182a075a85187a087918471837083817387a175a1a25175a871a851a887a384a1a381) = box17503_9_gram1288_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x321032a921a993a89276a2857285a97475a174a1a981978174819381a871a371873182a075a85187a087918471837083817387a175a1a25175a871a851a887a384a1a381 box17503_9_gram1288_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a89276a2857285a97475a174a1a981978174819381a871a371873182a075a85187a087918471837083817387a1 box17503_9_gram1288_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a89276a2857285a97475a174a1a981978174819381a871a371873182a0 box17503_9_gram1288_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a89276a2857285a97475a174a1 box17503_9_gram1288_run24_eq (box17503_9_gram1288_run32_eq))))

def box17503_9_gram1288 : Tree 11 := .close 34 0x321032a921a993a89276a2857285a97475a174a1a981978174819381a871a371873182a075a85187a087918471837083817387a175a1a25175a871a851a887a384a1a381
private theorem box17503_9_gram1288_checked : box17503_9_gram1288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1286_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1288_run (by decide +kernel)

def box17503_9_gram1286 : Tree 11 := .split 5 0x518353a887a3a3818031 1 10 (110497207829156) box17503_9_gram1287 box17503_9_gram1288
private theorem box17503_9_gram1286_checked : box17503_9_gram1286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1284_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1286_run box17503_9_gram1286_left_eq box17503_9_gram1286_right_eq box17503_9_gram1287_checked box17503_9_gram1288_checked

def box17503_9_gram1284 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram1285 box17503_9_gram1286
private theorem box17503_9_gram1284_checked : box17503_9_gram1284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1283_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1284_run box17503_9_gram1284_left_eq box17503_9_gram1284_right_eq box17503_9_gram1285_checked box17503_9_gram1286_checked

private theorem box17503_9_gram1289_run : box17503_9_gram1283_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1283_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1283_right

private def box17503_9_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1283_right 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1289_left : Option (Grid 11) := box17503_9_gram1289_leftRows.map Grid.ofRows
private theorem box17503_9_gram1289_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1283_right 0 0 1 8 (125347651575098) false = box17503_9_gram1289_left := by decide +kernel

private def box17503_9_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1283_right 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1289_right : Option (Grid 11) := box17503_9_gram1289_rightRows.map Grid.ofRows
private theorem box17503_9_gram1289_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1283_right 0 0 1 8 (125347651575098) true = box17503_9_gram1289_right := by decide +kernel

private def box17503_9_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1289_left.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_9_gram1290_run0 : Option (Grid 11) := box17503_9_gram1290_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1290_run0_eq : (box17503_9_gram1289_left.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_9_gram1290_run0 := by decide +kernel

private theorem box17503_9_gram1290_run : box17503_9_gram1289_left.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_9_gram1290_run0 :=
  box17503_9_gram1290_run0_eq

def box17503_9_gram1290 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_9_gram1290_checked : box17503_9_gram1290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1289_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1290_run (by decide +kernel)

private def box17503_9_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1289_right.bind (run row17503Orientation.signs 8 0x807387a171a887a3a381a380a0818031))).map Grid.toRows)
private def box17503_9_gram1291_run0 : Option (Grid 11) := box17503_9_gram1291_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1291_run0_eq : (box17503_9_gram1289_right.bind (run row17503Orientation.signs 8 0x807387a171a887a3a381a380a0818031)) = box17503_9_gram1291_run0 := by decide +kernel

private theorem box17503_9_gram1291_run : box17503_9_gram1289_right.bind (run row17503Orientation.signs 8 0x807387a171a887a3a381a380a0818031) = box17503_9_gram1291_run0 :=
  box17503_9_gram1291_run0_eq

def box17503_9_gram1291 : Tree 11 := .close 8 0x807387a171a887a3a381a380a0818031
private theorem box17503_9_gram1291_checked : box17503_9_gram1291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1289_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1291_run (by decide +kernel)

def box17503_9_gram1289 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram1290 box17503_9_gram1291
private theorem box17503_9_gram1289_checked : box17503_9_gram1289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1283_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1289_run box17503_9_gram1289_left_eq box17503_9_gram1289_right_eq box17503_9_gram1290_checked box17503_9_gram1291_checked

def box17503_9_gram1283 : Tree 11 := .split 3 0xa083a381a371 8 10 (-22478031068009) box17503_9_gram1284 box17503_9_gram1289
private theorem box17503_9_gram1283_checked : box17503_9_gram1283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1282_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1283_run box17503_9_gram1283_left_eq box17503_9_gram1283_right_eq box17503_9_gram1284_checked box17503_9_gram1289_checked

private def box17503_9_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1282_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_9_gram1292_run0 : Option (Grid 11) := box17503_9_gram1292_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1292_run0_eq : (box17503_9_gram1282_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_9_gram1292_run0 := by decide +kernel

private theorem box17503_9_gram1292_run : box17503_9_gram1282_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_9_gram1292_run0 :=
  box17503_9_gram1292_run0_eq

private def box17503_9_gram1292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1292_run0 0 0 8 10 (-22478031068009) false).map Grid.toRows)
private def box17503_9_gram1292_left : Option (Grid 11) := box17503_9_gram1292_leftRows.map Grid.ofRows
private theorem box17503_9_gram1292_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1292_run0 0 0 8 10 (-22478031068009) false = box17503_9_gram1292_left := by decide +kernel

private def box17503_9_gram1292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1292_run0 0 0 8 10 (-22478031068009) true).map Grid.toRows)
private def box17503_9_gram1292_right : Option (Grid 11) := box17503_9_gram1292_rightRows.map Grid.ofRows
private theorem box17503_9_gram1292_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1292_run0 0 0 8 10 (-22478031068009) true = box17503_9_gram1292_right := by decide +kernel

private theorem box17503_9_gram1293_run : box17503_9_gram1292_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1292_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1292_left

private def box17503_9_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1292_left 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1293_left : Option (Grid 11) := box17503_9_gram1293_leftRows.map Grid.ofRows
private theorem box17503_9_gram1293_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1292_left 0 0 1 8 (125347651575098) false = box17503_9_gram1293_left := by decide +kernel

private def box17503_9_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1292_left 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1293_right : Option (Grid 11) := box17503_9_gram1293_rightRows.map Grid.ofRows
private theorem box17503_9_gram1293_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1292_left 0 0 1 8 (125347651575098) true = box17503_9_gram1293_right := by decide +kernel

private def box17503_9_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1293_left.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381403184a082a043819081a251403184a021304310321051a843814081904184a021a0518050a891a440a1a981a0818031))).map Grid.toRows)
private def box17503_9_gram1294_run0 : Option (Grid 11) := box17503_9_gram1294_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1294_run0_eq : (box17503_9_gram1293_left.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381403184a082a043819081a251403184a021304310321051a843814081904184a021a0518050a891a440a1a981a0818031)) = box17503_9_gram1294_run0 := by decide +kernel

private def box17503_9_gram1294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1294_run0.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381403184a082a043819081a251403184a021304310321051a843814081904184a0))).map Grid.toRows)
private def box17503_9_gram1294_run8 : Option (Grid 11) := box17503_9_gram1294_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1294_run8_eq : (box17503_9_gram1294_run0.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381403184a082a043819081a251403184a021304310321051a843814081904184a0)) = box17503_9_gram1294_run8 := by decide +kernel

private def box17503_9_gram1294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1294_run8.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381403184a082a043819081a251403184a0))).map Grid.toRows)
private def box17503_9_gram1294_run16 : Option (Grid 11) := box17503_9_gram1294_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1294_run16_eq : (box17503_9_gram1294_run8.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381403184a082a043819081a251403184a0)) = box17503_9_gram1294_run16 := by decide +kernel

private def box17503_9_gram1294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1294_run16.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381))).map Grid.toRows)
private def box17503_9_gram1294_run24 : Option (Grid 11) := box17503_9_gram1294_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1294_run24_eq : (box17503_9_gram1294_run16.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381)) = box17503_9_gram1294_run24 := by decide +kernel

private def box17503_9_gram1294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1294_run24.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341))).map Grid.toRows)
private def box17503_9_gram1294_run32 : Option (Grid 11) := box17503_9_gram1294_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1294_run32_eq : (box17503_9_gram1294_run24.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341)) = box17503_9_gram1294_run32 := by decide +kernel

private def box17503_9_gram1294_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1294_run32.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a03240213043104298a28591849381438192314031))).map Grid.toRows)
private def box17503_9_gram1294_run40 : Option (Grid 11) := box17503_9_gram1294_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1294_run40_eq : (box17503_9_gram1294_run32.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a03240213043104298a28591849381438192314031)) = box17503_9_gram1294_run40 := by decide +kernel

private def box17503_9_gram1294_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1294_run40.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a032402130))).map Grid.toRows)
private def box17503_9_gram1294_run48 : Option (Grid 11) := box17503_9_gram1294_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1294_run48_eq : (box17503_9_gram1294_run40.bind (run row17503Orientation.signs 8 0x9084409343929062603293819231403184a042a032402130)) = box17503_9_gram1294_run48 := by decide +kernel

private def box17503_9_gram1294_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1294_run48.bind (run row17503Orientation.signs 4 0x9084409343929062))).map Grid.toRows)
private def box17503_9_gram1294_run56 : Option (Grid 11) := box17503_9_gram1294_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1294_run56_eq : (box17503_9_gram1294_run48.bind (run row17503Orientation.signs 4 0x9084409343929062)) = box17503_9_gram1294_run56 := by decide +kernel

private theorem box17503_9_gram1294_run : box17503_9_gram1293_left.bind (run row17503Orientation.signs 60 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381403184a082a043819081a251403184a021304310321051a843814081904184a021a0518050a891a440a1a981a0818031) = box17503_9_gram1294_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381403184a082a043819081a251403184a021304310321051a843814081904184a021a0518050a891a440a1a981a0818031 box17503_9_gram1294_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381403184a082a043819081a251403184a021304310321051a843814081904184a0 box17503_9_gram1294_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381403184a082a043819081a251403184a0 box17503_9_gram1294_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381 box17503_9_gram1294_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341 box17503_9_gram1294_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x9084409343929062603293819231403184a042a03240213043104298a28591849381438192314031 box17503_9_gram1294_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x9084409343929062603293819231403184a042a032402130 box17503_9_gram1294_run48_eq (box17503_9_gram1294_run56_eq)))))))

def box17503_9_gram1294 : Tree 11 := .close 60 0x9084409343929062603293819231403184a042a03240213043104298a2859184938143819231403184a082a042a032a04310a2854381a341403184a082a04310a285918493814381403184a082a043819081a251403184a021304310321051a843814081904184a021a0518050a891a440a1a981a0818031
private theorem box17503_9_gram1294_checked : box17503_9_gram1294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1293_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1294_run (by decide +kernel)

private def box17503_9_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1293_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_9_gram1295_run0 : Option (Grid 11) := box17503_9_gram1295_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1295_run0_eq : (box17503_9_gram1293_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_9_gram1295_run0 := by decide +kernel

private theorem box17503_9_gram1295_run : box17503_9_gram1293_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_9_gram1295_run0 :=
  box17503_9_gram1295_run0_eq

private def box17503_9_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1295_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1295_left : Option (Grid 11) := box17503_9_gram1295_leftRows.map Grid.ofRows
private theorem box17503_9_gram1295_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1295_run0 0 0 1 10 (135645544046627) false = box17503_9_gram1295_left := by decide +kernel

private def box17503_9_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1295_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1295_right : Option (Grid 11) := box17503_9_gram1295_rightRows.map Grid.ofRows
private theorem box17503_9_gram1295_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1295_run0 0 0 1 10 (135645544046627) true = box17503_9_gram1295_right := by decide +kernel

private def box17503_9_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1295_left.bind (run row17503Orientation.signs 8 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285923182a042a021a0a28582a032a8a28582a0a28582a0a28582a0a285938182a091844381a25184a051a840a1a081a371))).map Grid.toRows)
private def box17503_9_gram1296_run0 : Option (Grid 11) := box17503_9_gram1296_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1296_run0_eq : (box17503_9_gram1295_left.bind (run row17503Orientation.signs 8 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285923182a042a021a0a28582a032a8a28582a0a28582a0a28582a0a285938182a091844381a25184a051a840a1a081a371)) = box17503_9_gram1296_run0 := by decide +kernel

private def box17503_9_gram1296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1296_run0.bind (run row17503Orientation.signs 8 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285923182a042a021a0a28582a032a8a28582a0a28582a0a28582a0a285938182a0))).map Grid.toRows)
private def box17503_9_gram1296_run8 : Option (Grid 11) := box17503_9_gram1296_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1296_run8_eq : (box17503_9_gram1296_run0.bind (run row17503Orientation.signs 8 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285923182a042a021a0a28582a032a8a28582a0a28582a0a28582a0a285938182a0)) = box17503_9_gram1296_run8 := by decide +kernel

private def box17503_9_gram1296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1296_run8.bind (run row17503Orientation.signs 8 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285923182a042a021a0a28582a032a8a285))).map Grid.toRows)
private def box17503_9_gram1296_run16 : Option (Grid 11) := box17503_9_gram1296_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1296_run16_eq : (box17503_9_gram1296_run8.bind (run row17503Orientation.signs 8 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285923182a042a021a0a28582a032a8a285)) = box17503_9_gram1296_run16 := by decide +kernel

private def box17503_9_gram1296_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1296_run16.bind (run row17503Orientation.signs 8 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285))).map Grid.toRows)
private def box17503_9_gram1296_run24 : Option (Grid 11) := box17503_9_gram1296_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1296_run24_eq : (box17503_9_gram1296_run16.bind (run row17503Orientation.signs 8 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285)) = box17503_9_gram1296_run24 := by decide +kernel

private def box17503_9_gram1296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1296_run24.bind (run row17503Orientation.signs 8 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4))).map Grid.toRows)
private def box17503_9_gram1296_run32 : Option (Grid 11) := box17503_9_gram1296_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1296_run32_eq : (box17503_9_gram1296_run24.bind (run row17503Orientation.signs 8 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4)) = box17503_9_gram1296_run32 := by decide +kernel

private def box17503_9_gram1296_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1296_run32.bind (run row17503Orientation.signs 8 0x4298a28591a421a4a9829381923182a021a032404298))).map Grid.toRows)
private def box17503_9_gram1296_run40 : Option (Grid 11) := box17503_9_gram1296_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1296_run40_eq : (box17503_9_gram1296_run32.bind (run row17503Orientation.signs 8 0x4298a28591a421a4a9829381923182a021a032404298)) = box17503_9_gram1296_run40 := by decide +kernel

private def box17503_9_gram1296_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1296_run40.bind (run row17503Orientation.signs 3 0x4298a28591a4))).map Grid.toRows)
private def box17503_9_gram1296_run48 : Option (Grid 11) := box17503_9_gram1296_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1296_run48_eq : (box17503_9_gram1296_run40.bind (run row17503Orientation.signs 3 0x4298a28591a4)) = box17503_9_gram1296_run48 := by decide +kernel

private theorem box17503_9_gram1296_run : box17503_9_gram1295_left.bind (run row17503Orientation.signs 51 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285923182a042a021a0a28582a032a8a28582a0a28582a0a28582a0a285938182a091844381a25184a051a840a1a081a371) = box17503_9_gram1296_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285923182a042a021a0a28582a032a8a28582a0a28582a0a28582a0a285938182a091844381a25184a051a840a1a081a371 box17503_9_gram1296_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285923182a042a021a0a28582a032a8a28582a0a28582a0a28582a0a285938182a0 box17503_9_gram1296_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285923182a042a021a0a28582a032a8a285 box17503_9_gram1296_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285 box17503_9_gram1296_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4 box17503_9_gram1296_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x4298a28591a421a4a9829381923182a021a032404298 box17503_9_gram1296_run40_eq (box17503_9_gram1296_run48_eq))))))

private def box17503_9_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1296_run48 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1296_left : Option (Grid 11) := box17503_9_gram1296_leftRows.map Grid.ofRows
private theorem box17503_9_gram1296_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1296_run48 0 0 8 10 (-35052199176745) false = box17503_9_gram1296_left := by decide +kernel

private def box17503_9_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1296_run48 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1296_right : Option (Grid 11) := box17503_9_gram1296_rightRows.map Grid.ofRows
private theorem box17503_9_gram1296_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1296_run48 0 0 8 10 (-35052199176745) true = box17503_9_gram1296_right := by decide +kernel

private def box17503_9_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1296_left.bind (run row17503Orientation.signs 8 0x9231932121a03210a087a28591a421a442937083a98287a1923182a021a032404298a28591a421a487a3a982a38193814381923184a082a021a03240))).map Grid.toRows)
private def box17503_9_gram1297_run0 : Option (Grid 11) := box17503_9_gram1297_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1297_run0_eq : (box17503_9_gram1296_left.bind (run row17503Orientation.signs 8 0x9231932121a03210a087a28591a421a442937083a98287a1923182a021a032404298a28591a421a487a3a982a38193814381923184a082a021a03240)) = box17503_9_gram1297_run0 := by decide +kernel

private def box17503_9_gram1297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1297_run0.bind (run row17503Orientation.signs 8 0x9231932121a03210a087a28591a421a442937083a98287a1923182a021a032404298a28591a421a487a3a982))).map Grid.toRows)
private def box17503_9_gram1297_run8 : Option (Grid 11) := box17503_9_gram1297_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1297_run8_eq : (box17503_9_gram1297_run0.bind (run row17503Orientation.signs 8 0x9231932121a03210a087a28591a421a442937083a98287a1923182a021a032404298a28591a421a487a3a982)) = box17503_9_gram1297_run8 := by decide +kernel

private def box17503_9_gram1297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1297_run8.bind (run row17503Orientation.signs 8 0x9231932121a03210a087a28591a421a442937083a98287a1923182a0))).map Grid.toRows)
private def box17503_9_gram1297_run16 : Option (Grid 11) := box17503_9_gram1297_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1297_run16_eq : (box17503_9_gram1297_run8.bind (run row17503Orientation.signs 8 0x9231932121a03210a087a28591a421a442937083a98287a1923182a0)) = box17503_9_gram1297_run16 := by decide +kernel

private def box17503_9_gram1297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1297_run16.bind (run row17503Orientation.signs 6 0x9231932121a03210a087a285))).map Grid.toRows)
private def box17503_9_gram1297_run24 : Option (Grid 11) := box17503_9_gram1297_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1297_run24_eq : (box17503_9_gram1297_run16.bind (run row17503Orientation.signs 6 0x9231932121a03210a087a285)) = box17503_9_gram1297_run24 := by decide +kernel

private theorem box17503_9_gram1297_run : box17503_9_gram1296_left.bind (run row17503Orientation.signs 30 0x9231932121a03210a087a28591a421a442937083a98287a1923182a021a032404298a28591a421a487a3a982a38193814381923184a082a021a03240) = box17503_9_gram1297_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9231932121a03210a087a28591a421a442937083a98287a1923182a021a032404298a28591a421a487a3a982a38193814381923184a082a021a03240 box17503_9_gram1297_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9231932121a03210a087a28591a421a442937083a98287a1923182a021a032404298a28591a421a487a3a982 box17503_9_gram1297_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9231932121a03210a087a28591a421a442937083a98287a1923182a0 box17503_9_gram1297_run16_eq (box17503_9_gram1297_run24_eq)))

def box17503_9_gram1297 : Tree 11 := .close 30 0x9231932121a03210a087a28591a421a442937083a98287a1923182a021a032404298a28591a421a487a3a982a38193814381923184a082a021a03240
private theorem box17503_9_gram1297_checked : box17503_9_gram1297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1296_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1297_run (by decide +kernel)

private def box17503_9_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1296_right.bind (run row17503Orientation.signs 8 0x21766195728591a471836592958287a175a195819231a92182a021a032406120431075a851a842986198a28591a487a3a982865240a1a381a081923184a082a0))).map Grid.toRows)
private def box17503_9_gram1298_run0 : Option (Grid 11) := box17503_9_gram1298_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1298_run0_eq : (box17503_9_gram1296_right.bind (run row17503Orientation.signs 8 0x21766195728591a471836592958287a175a195819231a92182a021a032406120431075a851a842986198a28591a487a3a982865240a1a381a081923184a082a0)) = box17503_9_gram1298_run0 := by decide +kernel

private def box17503_9_gram1298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1298_run0.bind (run row17503Orientation.signs 8 0x21766195728591a471836592958287a175a195819231a92182a021a032406120431075a851a842986198a28591a487a3))).map Grid.toRows)
private def box17503_9_gram1298_run8 : Option (Grid 11) := box17503_9_gram1298_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1298_run8_eq : (box17503_9_gram1298_run0.bind (run row17503Orientation.signs 8 0x21766195728591a471836592958287a175a195819231a92182a021a032406120431075a851a842986198a28591a487a3)) = box17503_9_gram1298_run8 := by decide +kernel

private def box17503_9_gram1298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1298_run8.bind (run row17503Orientation.signs 8 0x21766195728591a471836592958287a175a195819231a92182a021a032406120))).map Grid.toRows)
private def box17503_9_gram1298_run16 : Option (Grid 11) := box17503_9_gram1298_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1298_run16_eq : (box17503_9_gram1298_run8.bind (run row17503Orientation.signs 8 0x21766195728591a471836592958287a175a195819231a92182a021a032406120)) = box17503_9_gram1298_run16 := by decide +kernel

private def box17503_9_gram1298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1298_run16.bind (run row17503Orientation.signs 8 0x21766195728591a471836592958287a1))).map Grid.toRows)
private def box17503_9_gram1298_run24 : Option (Grid 11) := box17503_9_gram1298_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1298_run24_eq : (box17503_9_gram1298_run16.bind (run row17503Orientation.signs 8 0x21766195728591a471836592958287a1)) = box17503_9_gram1298_run24 := by decide +kernel

private theorem box17503_9_gram1298_run : box17503_9_gram1296_right.bind (run row17503Orientation.signs 32 0x21766195728591a471836592958287a175a195819231a92182a021a032406120431075a851a842986198a28591a487a3a982865240a1a381a081923184a082a0) = box17503_9_gram1298_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21766195728591a471836592958287a175a195819231a92182a021a032406120431075a851a842986198a28591a487a3a982865240a1a381a081923184a082a0 box17503_9_gram1298_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21766195728591a471836592958287a175a195819231a92182a021a032406120431075a851a842986198a28591a487a3 box17503_9_gram1298_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21766195728591a471836592958287a175a195819231a92182a021a032406120 box17503_9_gram1298_run16_eq (box17503_9_gram1298_run24_eq)))

def box17503_9_gram1298 : Tree 11 := .close 32 0x21766195728591a471836592958287a175a195819231a92182a021a032406120431075a851a842986198a28591a487a3a982865240a1a381a081923184a082a0
private theorem box17503_9_gram1298_checked : box17503_9_gram1298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1296_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1298_run (by decide +kernel)

def box17503_9_gram1296 : Tree 11 := .split 51 0x4298a28591a421a4a9829381923182a021a032404298a28591a421a4a982938182a0429891a4a982a285924382a042a032404298a285923182a042a021a0a28582a032a8a28582a0a28582a0a28582a0a285938182a091844381a25184a051a840a1a081a371 8 10 (-35052199176745) box17503_9_gram1297 box17503_9_gram1298
private theorem box17503_9_gram1296_checked : box17503_9_gram1296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1295_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1296_run box17503_9_gram1296_left_eq box17503_9_gram1296_right_eq box17503_9_gram1297_checked box17503_9_gram1298_checked

private def box17503_9_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1295_right.bind (run row17503Orientation.signs 8 0xa28592434298923182a042a021a032a8a28582a0a28582a0a28582a0a28582a0a285938182a091844381a25184a051a851a440a1a381a041))).map Grid.toRows)
private def box17503_9_gram1299_run0 : Option (Grid 11) := box17503_9_gram1299_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1299_run0_eq : (box17503_9_gram1295_right.bind (run row17503Orientation.signs 8 0xa28592434298923182a042a021a032a8a28582a0a28582a0a28582a0a28582a0a285938182a091844381a25184a051a851a440a1a381a041)) = box17503_9_gram1299_run0 := by decide +kernel

private def box17503_9_gram1299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1299_run0.bind (run row17503Orientation.signs 8 0xa28592434298923182a042a021a032a8a28582a0a28582a0a28582a0a28582a0a285938182a09184))).map Grid.toRows)
private def box17503_9_gram1299_run8 : Option (Grid 11) := box17503_9_gram1299_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1299_run8_eq : (box17503_9_gram1299_run0.bind (run row17503Orientation.signs 8 0xa28592434298923182a042a021a032a8a28582a0a28582a0a28582a0a28582a0a285938182a09184)) = box17503_9_gram1299_run8 := by decide +kernel

private def box17503_9_gram1299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1299_run8.bind (run row17503Orientation.signs 8 0xa28592434298923182a042a021a032a8a28582a0a28582a0))).map Grid.toRows)
private def box17503_9_gram1299_run16 : Option (Grid 11) := box17503_9_gram1299_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1299_run16_eq : (box17503_9_gram1299_run8.bind (run row17503Orientation.signs 8 0xa28592434298923182a042a021a032a8a28582a0a28582a0)) = box17503_9_gram1299_run16 := by decide +kernel

private def box17503_9_gram1299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1299_run16.bind (run row17503Orientation.signs 4 0xa285924342989231))).map Grid.toRows)
private def box17503_9_gram1299_run24 : Option (Grid 11) := box17503_9_gram1299_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1299_run24_eq : (box17503_9_gram1299_run16.bind (run row17503Orientation.signs 4 0xa285924342989231)) = box17503_9_gram1299_run24 := by decide +kernel

private theorem box17503_9_gram1299_run : box17503_9_gram1295_right.bind (run row17503Orientation.signs 28 0xa28592434298923182a042a021a032a8a28582a0a28582a0a28582a0a28582a0a285938182a091844381a25184a051a851a440a1a381a041) = box17503_9_gram1299_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa28592434298923182a042a021a032a8a28582a0a28582a0a28582a0a28582a0a285938182a091844381a25184a051a851a440a1a381a041 box17503_9_gram1299_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa28592434298923182a042a021a032a8a28582a0a28582a0a28582a0a28582a0a285938182a09184 box17503_9_gram1299_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa28592434298923182a042a021a032a8a28582a0a28582a0 box17503_9_gram1299_run16_eq (box17503_9_gram1299_run24_eq)))

private def box17503_9_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1299_run24 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1299_left : Option (Grid 11) := box17503_9_gram1299_leftRows.map Grid.ofRows
private theorem box17503_9_gram1299_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1299_run24 0 0 8 10 (-35052199176745) false = box17503_9_gram1299_left := by decide +kernel

private def box17503_9_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1299_run24 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1299_right : Option (Grid 11) := box17503_9_gram1299_rightRows.map Grid.ofRows
private theorem box17503_9_gram1299_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1299_run24 0 0 8 10 (-35052199176745) true = box17503_9_gram1299_right := by decide +kernel

private def box17503_9_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1299_left.bind (run row17503Orientation.signs 8 0x809490626032923121a03210a28591a421a4a98282a021a04298a2859243438184a0))).map Grid.toRows)
private def box17503_9_gram1300_run0 : Option (Grid 11) := box17503_9_gram1300_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1300_run0_eq : (box17503_9_gram1299_left.bind (run row17503Orientation.signs 8 0x809490626032923121a03210a28591a421a4a98282a021a04298a2859243438184a0)) = box17503_9_gram1300_run0 := by decide +kernel

private def box17503_9_gram1300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1300_run0.bind (run row17503Orientation.signs 8 0x809490626032923121a03210a28591a421a4))).map Grid.toRows)
private def box17503_9_gram1300_run8 : Option (Grid 11) := box17503_9_gram1300_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1300_run8_eq : (box17503_9_gram1300_run0.bind (run row17503Orientation.signs 8 0x809490626032923121a03210a28591a421a4)) = box17503_9_gram1300_run8 := by decide +kernel

private def box17503_9_gram1300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1300_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram1300_run16 : Option (Grid 11) := box17503_9_gram1300_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1300_run16_eq : (box17503_9_gram1300_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram1300_run16 := by decide +kernel

private theorem box17503_9_gram1300_run : box17503_9_gram1299_left.bind (run row17503Orientation.signs 17 0x809490626032923121a03210a28591a421a4a98282a021a04298a2859243438184a0) = box17503_9_gram1300_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490626032923121a03210a28591a421a4a98282a021a04298a2859243438184a0 box17503_9_gram1300_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490626032923121a03210a28591a421a4 box17503_9_gram1300_run8_eq (box17503_9_gram1300_run16_eq))

def box17503_9_gram1300 : Tree 11 := .close 17 0x809490626032923121a03210a28591a421a4a98282a021a04298a2859243438184a0
private theorem box17503_9_gram1300_checked : box17503_9_gram1300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1299_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1300_run (by decide +kernel)

private def box17503_9_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1299_right.bind (run row17503Orientation.signs 8 0x6073639260929062603293819231903121a0321070a8a28591a421a487a3a9829381923182a032404298a28591a4a982a08184a082a0))).map Grid.toRows)
private def box17503_9_gram1301_run0 : Option (Grid 11) := box17503_9_gram1301_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1301_run0_eq : (box17503_9_gram1299_right.bind (run row17503Orientation.signs 8 0x6073639260929062603293819231903121a0321070a8a28591a421a487a3a9829381923182a032404298a28591a4a982a08184a082a0)) = box17503_9_gram1301_run0 := by decide +kernel

private def box17503_9_gram1301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1301_run0.bind (run row17503Orientation.signs 8 0x6073639260929062603293819231903121a0321070a8a28591a421a487a3a9829381923182a0))).map Grid.toRows)
private def box17503_9_gram1301_run8 : Option (Grid 11) := box17503_9_gram1301_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1301_run8_eq : (box17503_9_gram1301_run0.bind (run row17503Orientation.signs 8 0x6073639260929062603293819231903121a0321070a8a28591a421a487a3a9829381923182a0)) = box17503_9_gram1301_run8 := by decide +kernel

private def box17503_9_gram1301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1301_run8.bind (run row17503Orientation.signs 8 0x6073639260929062603293819231903121a0321070a8))).map Grid.toRows)
private def box17503_9_gram1301_run16 : Option (Grid 11) := box17503_9_gram1301_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1301_run16_eq : (box17503_9_gram1301_run8.bind (run row17503Orientation.signs 8 0x6073639260929062603293819231903121a0321070a8)) = box17503_9_gram1301_run16 := by decide +kernel

private def box17503_9_gram1301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1301_run16.bind (run row17503Orientation.signs 3 0x607363926092))).map Grid.toRows)
private def box17503_9_gram1301_run24 : Option (Grid 11) := box17503_9_gram1301_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1301_run24_eq : (box17503_9_gram1301_run16.bind (run row17503Orientation.signs 3 0x607363926092)) = box17503_9_gram1301_run24 := by decide +kernel

private theorem box17503_9_gram1301_run : box17503_9_gram1299_right.bind (run row17503Orientation.signs 27 0x6073639260929062603293819231903121a0321070a8a28591a421a487a3a9829381923182a032404298a28591a4a982a08184a082a0) = box17503_9_gram1301_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x6073639260929062603293819231903121a0321070a8a28591a421a487a3a9829381923182a032404298a28591a4a982a08184a082a0 box17503_9_gram1301_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x6073639260929062603293819231903121a0321070a8a28591a421a487a3a9829381923182a0 box17503_9_gram1301_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x6073639260929062603293819231903121a0321070a8 box17503_9_gram1301_run16_eq (box17503_9_gram1301_run24_eq)))

def box17503_9_gram1301 : Tree 11 := .close 27 0x6073639260929062603293819231903121a0321070a8a28591a421a487a3a9829381923182a032404298a28591a4a982a08184a082a0
private theorem box17503_9_gram1301_checked : box17503_9_gram1301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1299_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1301_run (by decide +kernel)

def box17503_9_gram1299 : Tree 11 := .split 28 0xa28592434298923182a042a021a032a8a28582a0a28582a0a28582a0a28582a0a285938182a091844381a25184a051a851a440a1a381a041 8 10 (-35052199176745) box17503_9_gram1300 box17503_9_gram1301
private theorem box17503_9_gram1299_checked : box17503_9_gram1299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1295_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1299_run box17503_9_gram1299_left_eq box17503_9_gram1299_right_eq box17503_9_gram1300_checked box17503_9_gram1301_checked

def box17503_9_gram1295 : Tree 11 := .split 2 0xa0818031 1 10 (135645544046627) box17503_9_gram1296 box17503_9_gram1299
private theorem box17503_9_gram1295_checked : box17503_9_gram1295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1293_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1295_run box17503_9_gram1295_left_eq box17503_9_gram1295_right_eq box17503_9_gram1296_checked box17503_9_gram1299_checked

def box17503_9_gram1293 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram1294 box17503_9_gram1295
private theorem box17503_9_gram1293_checked : box17503_9_gram1293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1292_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1293_run box17503_9_gram1293_left_eq box17503_9_gram1293_right_eq box17503_9_gram1294_checked box17503_9_gram1295_checked

private def box17503_9_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1292_right.bind (run row17503Orientation.signs 2 0xa28591a4))).map Grid.toRows)
private def box17503_9_gram1302_run0 : Option (Grid 11) := box17503_9_gram1302_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1302_run0_eq : (box17503_9_gram1292_right.bind (run row17503Orientation.signs 2 0xa28591a4)) = box17503_9_gram1302_run0 := by decide +kernel

private theorem box17503_9_gram1302_run : box17503_9_gram1292_right.bind (run row17503Orientation.signs 2 0xa28591a4) = box17503_9_gram1302_run0 :=
  box17503_9_gram1302_run0_eq

private def box17503_9_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1302_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1302_left : Option (Grid 11) := box17503_9_gram1302_leftRows.map Grid.ofRows
private theorem box17503_9_gram1302_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1302_run0 0 0 1 8 (125347651575098) false = box17503_9_gram1302_left := by decide +kernel

private def box17503_9_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1302_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1302_right : Option (Grid 11) := box17503_9_gram1302_rightRows.map Grid.ofRows
private theorem box17503_9_gram1302_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1302_run0 0 0 1 8 (125347651575098) true = box17503_9_gram1302_right := by decide +kernel

private def box17503_9_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1302_left.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321070a887a3938121a0a31091a4a981a0818031))).map Grid.toRows)
private def box17503_9_gram1303_run0 : Option (Grid 11) := box17503_9_gram1303_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1303_run0_eq : (box17503_9_gram1302_left.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321070a887a3938121a0a31091a4a981a0818031)) = box17503_9_gram1303_run0 := by decide +kernel

private def box17503_9_gram1303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1303_run0.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321070a8))).map Grid.toRows)
private def box17503_9_gram1303_run8 : Option (Grid 11) := box17503_9_gram1303_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1303_run8_eq : (box17503_9_gram1303_run0.bind (run row17503Orientation.signs 8 0x6073639260929062923190312130321070a8)) = box17503_9_gram1303_run8 := by decide +kernel

private def box17503_9_gram1303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1303_run8.bind (run row17503Orientation.signs 1 0x6073))).map Grid.toRows)
private def box17503_9_gram1303_run16 : Option (Grid 11) := box17503_9_gram1303_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1303_run16_eq : (box17503_9_gram1303_run8.bind (run row17503Orientation.signs 1 0x6073)) = box17503_9_gram1303_run16 := by decide +kernel

private theorem box17503_9_gram1303_run : box17503_9_gram1302_left.bind (run row17503Orientation.signs 17 0x6073639260929062923190312130321070a887a3938121a0a31091a4a981a0818031) = box17503_9_gram1303_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x6073639260929062923190312130321070a887a3938121a0a31091a4a981a0818031 box17503_9_gram1303_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x6073639260929062923190312130321070a8 box17503_9_gram1303_run8_eq (box17503_9_gram1303_run16_eq))

def box17503_9_gram1303 : Tree 11 := .close 17 0x6073639260929062923190312130321070a887a3938121a0a31091a4a981a0818031
private theorem box17503_9_gram1303_checked : box17503_9_gram1303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1302_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1303_run (by decide +kernel)

private def box17503_9_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1302_right.bind (run row17503Orientation.signs 8 0x4031438184a04031438184a04031438184a04031438184a04031a3804381a0818031))).map Grid.toRows)
private def box17503_9_gram1304_run0 : Option (Grid 11) := box17503_9_gram1304_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1304_run0_eq : (box17503_9_gram1302_right.bind (run row17503Orientation.signs 8 0x4031438184a04031438184a04031438184a04031438184a04031a3804381a0818031)) = box17503_9_gram1304_run0 := by decide +kernel

private def box17503_9_gram1304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1304_run0.bind (run row17503Orientation.signs 8 0x4031438184a04031438184a04031438184a0))).map Grid.toRows)
private def box17503_9_gram1304_run8 : Option (Grid 11) := box17503_9_gram1304_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1304_run8_eq : (box17503_9_gram1304_run0.bind (run row17503Orientation.signs 8 0x4031438184a04031438184a04031438184a0)) = box17503_9_gram1304_run8 := by decide +kernel

private def box17503_9_gram1304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1304_run8.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_9_gram1304_run16 : Option (Grid 11) := box17503_9_gram1304_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1304_run16_eq : (box17503_9_gram1304_run8.bind (run row17503Orientation.signs 1 0x4031)) = box17503_9_gram1304_run16 := by decide +kernel

private theorem box17503_9_gram1304_run : box17503_9_gram1302_right.bind (run row17503Orientation.signs 17 0x4031438184a04031438184a04031438184a04031438184a04031a3804381a0818031) = box17503_9_gram1304_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x4031438184a04031438184a04031438184a04031438184a04031a3804381a0818031 box17503_9_gram1304_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x4031438184a04031438184a04031438184a0 box17503_9_gram1304_run8_eq (box17503_9_gram1304_run16_eq))

private def box17503_9_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1304_run16 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1304_left : Option (Grid 11) := box17503_9_gram1304_leftRows.map Grid.ofRows
private theorem box17503_9_gram1304_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1304_run16 0 0 1 10 (135645544046627) false = box17503_9_gram1304_left := by decide +kernel

private def box17503_9_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1304_run16 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1304_right : Option (Grid 11) := box17503_9_gram1304_rightRows.map Grid.ofRows
private theorem box17503_9_gram1304_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1304_run16 0 0 1 10 (135645544046627) true = box17503_9_gram1304_right := by decide +kernel

private def box17503_9_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1304_left.bind (run row17503Orientation.signs 8 0x9276728597818731923121a0327072302130321075a8a087918471837083817387a1938184a021a0918487a340a1a381a08184a0))).map Grid.toRows)
private def box17503_9_gram1305_run0 : Option (Grid 11) := box17503_9_gram1305_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1305_run0_eq : (box17503_9_gram1304_left.bind (run row17503Orientation.signs 8 0x9276728597818731923121a0327072302130321075a8a087918471837083817387a1938184a021a0918487a340a1a381a08184a0)) = box17503_9_gram1305_run0 := by decide +kernel

private def box17503_9_gram1305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1305_run0.bind (run row17503Orientation.signs 8 0x9276728597818731923121a0327072302130321075a8a087918471837083817387a19381))).map Grid.toRows)
private def box17503_9_gram1305_run8 : Option (Grid 11) := box17503_9_gram1305_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1305_run8_eq : (box17503_9_gram1305_run0.bind (run row17503Orientation.signs 8 0x9276728597818731923121a0327072302130321075a8a087918471837083817387a19381)) = box17503_9_gram1305_run8 := by decide +kernel

private def box17503_9_gram1305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1305_run8.bind (run row17503Orientation.signs 8 0x9276728597818731923121a03270723021303210))).map Grid.toRows)
private def box17503_9_gram1305_run16 : Option (Grid 11) := box17503_9_gram1305_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1305_run16_eq : (box17503_9_gram1305_run8.bind (run row17503Orientation.signs 8 0x9276728597818731923121a03270723021303210)) = box17503_9_gram1305_run16 := by decide +kernel

private def box17503_9_gram1305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1305_run16.bind (run row17503Orientation.signs 2 0x92767285))).map Grid.toRows)
private def box17503_9_gram1305_run24 : Option (Grid 11) := box17503_9_gram1305_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1305_run24_eq : (box17503_9_gram1305_run16.bind (run row17503Orientation.signs 2 0x92767285)) = box17503_9_gram1305_run24 := by decide +kernel

private theorem box17503_9_gram1305_run : box17503_9_gram1304_left.bind (run row17503Orientation.signs 26 0x9276728597818731923121a0327072302130321075a8a087918471837083817387a1938184a021a0918487a340a1a381a08184a0) = box17503_9_gram1305_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9276728597818731923121a0327072302130321075a8a087918471837083817387a1938184a021a0918487a340a1a381a08184a0 box17503_9_gram1305_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9276728597818731923121a0327072302130321075a8a087918471837083817387a19381 box17503_9_gram1305_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9276728597818731923121a03270723021303210 box17503_9_gram1305_run16_eq (box17503_9_gram1305_run24_eq)))

def box17503_9_gram1305 : Tree 11 := .close 26 0x9276728597818731923121a0327072302130321075a8a087918471837083817387a1938184a021a0918487a340a1a381a08184a0
private theorem box17503_9_gram1305_checked : box17503_9_gram1305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1304_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1305_run (by decide +kernel)

private def box17503_9_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1304_right.bind (run row17503Orientation.signs 3 0x51a440a1a041))).map Grid.toRows)
private def box17503_9_gram1306_run0 : Option (Grid 11) := box17503_9_gram1306_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1306_run0_eq : (box17503_9_gram1304_right.bind (run row17503Orientation.signs 3 0x51a440a1a041)) = box17503_9_gram1306_run0 := by decide +kernel

private theorem box17503_9_gram1306_run : box17503_9_gram1304_right.bind (run row17503Orientation.signs 3 0x51a440a1a041) = box17503_9_gram1306_run0 :=
  box17503_9_gram1306_run0_eq

private def box17503_9_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1306_run0 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1306_left : Option (Grid 11) := box17503_9_gram1306_leftRows.map Grid.ofRows
private theorem box17503_9_gram1306_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1306_run0 0 0 8 10 (-9903862959274) false = box17503_9_gram1306_left := by decide +kernel

private def box17503_9_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1306_run0 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1306_right : Option (Grid 11) := box17503_9_gram1306_rightRows.map Grid.ofRows
private theorem box17503_9_gram1306_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1306_run0 0 0 8 10 (-9903862959274) true = box17503_9_gram1306_right := by decide +kernel

private def box17503_9_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1306_left.bind (run row17503Orientation.signs 8 0x8094906260329231403184a03240213043104298403182a042a0324043104298a28543819231403184a082a042a04310a2853285403182a043109381a2514031431053a851a8a2859184a381438184a0))).map Grid.toRows)
private def box17503_9_gram1307_run0 : Option (Grid 11) := box17503_9_gram1307_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1307_run0_eq : (box17503_9_gram1306_left.bind (run row17503Orientation.signs 8 0x8094906260329231403184a03240213043104298403182a042a0324043104298a28543819231403184a082a042a04310a2853285403182a043109381a2514031431053a851a8a2859184a381438184a0)) = box17503_9_gram1307_run0 := by decide +kernel

private def box17503_9_gram1307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1307_run0.bind (run row17503Orientation.signs 8 0x8094906260329231403184a03240213043104298403182a042a0324043104298a28543819231403184a082a042a04310a2853285403182a043109381a2514031))).map Grid.toRows)
private def box17503_9_gram1307_run8 : Option (Grid 11) := box17503_9_gram1307_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1307_run8_eq : (box17503_9_gram1307_run0.bind (run row17503Orientation.signs 8 0x8094906260329231403184a03240213043104298403182a042a0324043104298a28543819231403184a082a042a04310a2853285403182a043109381a2514031)) = box17503_9_gram1307_run8 := by decide +kernel

private def box17503_9_gram1307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1307_run8.bind (run row17503Orientation.signs 8 0x8094906260329231403184a03240213043104298403182a042a0324043104298a28543819231403184a082a042a04310))).map Grid.toRows)
private def box17503_9_gram1307_run16 : Option (Grid 11) := box17503_9_gram1307_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1307_run16_eq : (box17503_9_gram1307_run8.bind (run row17503Orientation.signs 8 0x8094906260329231403184a03240213043104298403182a042a0324043104298a28543819231403184a082a042a04310)) = box17503_9_gram1307_run16 := by decide +kernel

private def box17503_9_gram1307_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1307_run16.bind (run row17503Orientation.signs 8 0x8094906260329231403184a03240213043104298403182a042a0324043104298))).map Grid.toRows)
private def box17503_9_gram1307_run24 : Option (Grid 11) := box17503_9_gram1307_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1307_run24_eq : (box17503_9_gram1307_run16.bind (run row17503Orientation.signs 8 0x8094906260329231403184a03240213043104298403182a042a0324043104298)) = box17503_9_gram1307_run24 := by decide +kernel

private def box17503_9_gram1307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1307_run24.bind (run row17503Orientation.signs 8 0x8094906260329231403184a032402130))).map Grid.toRows)
private def box17503_9_gram1307_run32 : Option (Grid 11) := box17503_9_gram1307_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1307_run32_eq : (box17503_9_gram1307_run24.bind (run row17503Orientation.signs 8 0x8094906260329231403184a032402130)) = box17503_9_gram1307_run32 := by decide +kernel

private theorem box17503_9_gram1307_run : box17503_9_gram1306_left.bind (run row17503Orientation.signs 40 0x8094906260329231403184a03240213043104298403182a042a0324043104298a28543819231403184a082a042a04310a2853285403182a043109381a2514031431053a851a8a2859184a381438184a0) = box17503_9_gram1307_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x8094906260329231403184a03240213043104298403182a042a0324043104298a28543819231403184a082a042a04310a2853285403182a043109381a2514031431053a851a8a2859184a381438184a0 box17503_9_gram1307_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x8094906260329231403184a03240213043104298403182a042a0324043104298a28543819231403184a082a042a04310a2853285403182a043109381a2514031 box17503_9_gram1307_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x8094906260329231403184a03240213043104298403182a042a0324043104298a28543819231403184a082a042a04310 box17503_9_gram1307_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x8094906260329231403184a03240213043104298403182a042a0324043104298 box17503_9_gram1307_run24_eq (box17503_9_gram1307_run32_eq))))

def box17503_9_gram1307 : Tree 11 := .close 40 0x8094906260329231403184a03240213043104298403182a042a0324043104298a28543819231403184a082a042a04310a2853285403182a043109381a2514031431053a851a8a2859184a381438184a0
private theorem box17503_9_gram1307_checked : box17503_9_gram1307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1306_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1307_run (by decide +kernel)

private def box17503_9_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1306_right.bind (run row17503Orientation.signs 8 0x9321213032102193938121303210918484a021a0a28540a1a081))).map Grid.toRows)
private def box17503_9_gram1308_run0 : Option (Grid 11) := box17503_9_gram1308_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1308_run0_eq : (box17503_9_gram1306_right.bind (run row17503Orientation.signs 8 0x9321213032102193938121303210918484a021a0a28540a1a081)) = box17503_9_gram1308_run0 := by decide +kernel

private def box17503_9_gram1308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1308_run0.bind (run row17503Orientation.signs 5 0x93212130321021939381))).map Grid.toRows)
private def box17503_9_gram1308_run8 : Option (Grid 11) := box17503_9_gram1308_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1308_run8_eq : (box17503_9_gram1308_run0.bind (run row17503Orientation.signs 5 0x93212130321021939381)) = box17503_9_gram1308_run8 := by decide +kernel

private theorem box17503_9_gram1308_run : box17503_9_gram1306_right.bind (run row17503Orientation.signs 13 0x9321213032102193938121303210918484a021a0a28540a1a081) = box17503_9_gram1308_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9321213032102193938121303210918484a021a0a28540a1a081 box17503_9_gram1308_run0_eq (box17503_9_gram1308_run8_eq)

def box17503_9_gram1308 : Tree 11 := .close 13 0x9321213032102193938121303210918484a021a0a28540a1a081
private theorem box17503_9_gram1308_checked : box17503_9_gram1308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1306_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1308_run (by decide +kernel)

def box17503_9_gram1306 : Tree 11 := .split 3 0x51a440a1a041 8 10 (-9903862959274) box17503_9_gram1307 box17503_9_gram1308
private theorem box17503_9_gram1306_checked : box17503_9_gram1306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1304_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1306_run box17503_9_gram1306_left_eq box17503_9_gram1306_right_eq box17503_9_gram1307_checked box17503_9_gram1308_checked

def box17503_9_gram1304 : Tree 11 := .split 17 0x4031438184a04031438184a04031438184a04031438184a04031a3804381a0818031 1 10 (135645544046627) box17503_9_gram1305 box17503_9_gram1306
private theorem box17503_9_gram1304_checked : box17503_9_gram1304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1302_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1304_run box17503_9_gram1304_left_eq box17503_9_gram1304_right_eq box17503_9_gram1305_checked box17503_9_gram1306_checked

def box17503_9_gram1302 : Tree 11 := .split 2 0xa28591a4 1 8 (125347651575098) box17503_9_gram1303 box17503_9_gram1304
private theorem box17503_9_gram1302_checked : box17503_9_gram1302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1292_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1302_run box17503_9_gram1302_left_eq box17503_9_gram1302_right_eq box17503_9_gram1303_checked box17503_9_gram1304_checked

def box17503_9_gram1292 : Tree 11 := .split 2 0x51a4a041 8 10 (-22478031068009) box17503_9_gram1293 box17503_9_gram1302
private theorem box17503_9_gram1292_checked : box17503_9_gram1292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1282_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1292_run box17503_9_gram1292_left_eq box17503_9_gram1292_right_eq box17503_9_gram1293_checked box17503_9_gram1302_checked

def box17503_9_gram1282 : Tree 11 := .split 0 0x0 1 10 (123071375937892) box17503_9_gram1283 box17503_9_gram1292
theorem box17503_9_gram1282_checked : box17503_9_gram1282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1281_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1282_run box17503_9_gram1282_left_eq box17503_9_gram1282_right_eq box17503_9_gram1283_checked box17503_9_gram1292_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

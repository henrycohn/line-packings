module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.Bounds

/-! # Gram checks for row 30129 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_8_gram128_run : box30129_8_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram0_right

private def box30129_8_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram0_right 0 0 4 5 (116833522949415) false).map Grid.toRows)
private def box30129_8_gram128_left : Option (Grid 12) := box30129_8_gram128_leftRows.map Grid.ofRows
private theorem box30129_8_gram128_left_eq : splitChild? row30129Orientation.signs box30129_8_gram0_right 0 0 4 5 (116833522949415) false = box30129_8_gram128_left := by decide +kernel

private def box30129_8_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram0_right 0 0 4 5 (116833522949415) true).map Grid.toRows)
private def box30129_8_gram128_right : Option (Grid 12) := box30129_8_gram128_rightRows.map Grid.ofRows
private theorem box30129_8_gram128_right_eq : splitChild? row30129Orientation.signs box30129_8_gram0_right 0 0 4 5 (116833522949415) true = box30129_8_gram128_right := by decide +kernel

private def box30129_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram128_left.bind (run row30129Orientation.signs 3 0xb49542959154))).map Grid.toRows)
private def box30129_8_gram129_run0 : Option (Grid 12) := box30129_8_gram129_run0Rows.map Grid.ofRows
private theorem box30129_8_gram129_run0_eq : (box30129_8_gram128_left.bind (run row30129Orientation.signs 3 0xb49542959154)) = box30129_8_gram129_run0 := by decide +kernel

private theorem box30129_8_gram129_run : box30129_8_gram128_left.bind (run row30129Orientation.signs 3 0xb49542959154) = box30129_8_gram129_run0 :=
  box30129_8_gram129_run0_eq

private def box30129_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram129_run0 0 0 2 8 (11855182823638) false).map Grid.toRows)
private def box30129_8_gram129_left : Option (Grid 12) := box30129_8_gram129_leftRows.map Grid.ofRows
private theorem box30129_8_gram129_left_eq : splitChild? row30129Orientation.signs box30129_8_gram129_run0 0 0 2 8 (11855182823638) false = box30129_8_gram129_left := by decide +kernel

private def box30129_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram129_run0 0 0 2 8 (11855182823638) true).map Grid.toRows)
private def box30129_8_gram129_right : Option (Grid 12) := box30129_8_gram129_rightRows.map Grid.ofRows
private theorem box30129_8_gram129_right_eq : splitChild? row30129Orientation.signs box30129_8_gram129_run0 0 0 2 8 (11855182823638) true = box30129_8_gram129_right := by decide +kernel

private def box30129_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram129_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_8_gram130_run0 : Option (Grid 12) := box30129_8_gram130_run0Rows.map Grid.ofRows
private theorem box30129_8_gram130_run0_eq : (box30129_8_gram129_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_8_gram130_run0 := by decide +kernel

private theorem box30129_8_gram130_run : box30129_8_gram129_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_8_gram130_run0 :=
  box30129_8_gram130_run0_eq

private def box30129_8_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram130_run0 0 0 5 8 (-83567690755010) false).map Grid.toRows)
private def box30129_8_gram130_left : Option (Grid 12) := box30129_8_gram130_leftRows.map Grid.ofRows
private theorem box30129_8_gram130_left_eq : splitChild? row30129Orientation.signs box30129_8_gram130_run0 0 0 5 8 (-83567690755010) false = box30129_8_gram130_left := by decide +kernel

private def box30129_8_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram130_run0 0 0 5 8 (-83567690755010) true).map Grid.toRows)
private def box30129_8_gram130_right : Option (Grid 12) := box30129_8_gram130_rightRows.map Grid.ofRows
private theorem box30129_8_gram130_right_eq : splitChild? row30129Orientation.signs box30129_8_gram130_run0 0 0 5 8 (-83567690755010) true = box30129_8_gram130_right := by decide +kernel

private def box30129_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram130_left.bind (run row30129Orientation.signs 20 0x82b5b2844251542142b882b5b2852194b2845492425185baba852194549242b8b4988295b2859852))).map Grid.toRows)
private def box30129_8_gram131_run0 : Option (Grid 12) := box30129_8_gram131_run0Rows.map Grid.ofRows
private theorem box30129_8_gram131_run0_eq : (box30129_8_gram130_left.bind (run row30129Orientation.signs 20 0x82b5b2844251542142b882b5b2852194b2845492425185baba852194549242b8b4988295b2859852)) = box30129_8_gram131_run0 := by decide +kernel

private theorem box30129_8_gram131_run : box30129_8_gram130_left.bind (run row30129Orientation.signs 20 0x82b5b2844251542142b882b5b2852194b2845492425185baba852194549242b8b4988295b2859852) = box30129_8_gram131_run0 :=
  box30129_8_gram131_run0_eq

def box30129_8_gram131 : Tree 12 := .close 20 0x82b5b2844251542142b882b5b2852194b2845492425185baba852194549242b8b4988295b2859852
private theorem box30129_8_gram131_checked : box30129_8_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram130_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram131_run (by decide +kernel)

private def box30129_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram130_right.bind (run row30129Orientation.signs 4 0x219442b8ba85b285))).map Grid.toRows)
private def box30129_8_gram132_run0 : Option (Grid 12) := box30129_8_gram132_run0Rows.map Grid.ofRows
private theorem box30129_8_gram132_run0_eq : (box30129_8_gram130_right.bind (run row30129Orientation.signs 4 0x219442b8ba85b285)) = box30129_8_gram132_run0 := by decide +kernel

private theorem box30129_8_gram132_run : box30129_8_gram130_right.bind (run row30129Orientation.signs 4 0x219442b8ba85b285) = box30129_8_gram132_run0 :=
  box30129_8_gram132_run0_eq

private def box30129_8_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram132_run0 0 0 4 5 (71693881273668) false).map Grid.toRows)
private def box30129_8_gram132_left : Option (Grid 12) := box30129_8_gram132_leftRows.map Grid.ofRows
private theorem box30129_8_gram132_left_eq : splitChild? row30129Orientation.signs box30129_8_gram132_run0 0 0 4 5 (71693881273668) false = box30129_8_gram132_left := by decide +kernel

private def box30129_8_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram132_run0 0 0 4 5 (71693881273668) true).map Grid.toRows)
private def box30129_8_gram132_right : Option (Grid 12) := box30129_8_gram132_rightRows.map Grid.ofRows
private theorem box30129_8_gram132_right_eq : splitChild? row30129Orientation.signs box30129_8_gram132_run0 0 0 4 5 (71693881273668) true = box30129_8_gram132_right := by decide +kernel

private def box30129_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram132_left.bind (run row30129Orientation.signs 4 0xb98498424295b485))).map Grid.toRows)
private def box30129_8_gram133_run0 : Option (Grid 12) := box30129_8_gram133_run0Rows.map Grid.ofRows
private theorem box30129_8_gram133_run0_eq : (box30129_8_gram132_left.bind (run row30129Orientation.signs 4 0xb98498424295b485)) = box30129_8_gram133_run0 := by decide +kernel

private theorem box30129_8_gram133_run : box30129_8_gram132_left.bind (run row30129Orientation.signs 4 0xb98498424295b485) = box30129_8_gram133_run0 :=
  box30129_8_gram133_run0_eq

def box30129_8_gram133 : Tree 12 := .close 4 0xb98498424295b485
private theorem box30129_8_gram133_checked : box30129_8_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram132_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram133_run (by decide +kernel)

private def box30129_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram132_right.bind (run row30129Orientation.signs 15 0xb284b49898424251a4b8b49821949842425142b8b4982194915498424251))).map Grid.toRows)
private def box30129_8_gram134_run0 : Option (Grid 12) := box30129_8_gram134_run0Rows.map Grid.ofRows
private theorem box30129_8_gram134_run0_eq : (box30129_8_gram132_right.bind (run row30129Orientation.signs 15 0xb284b49898424251a4b8b49821949842425142b8b4982194915498424251)) = box30129_8_gram134_run0 := by decide +kernel

private theorem box30129_8_gram134_run : box30129_8_gram132_right.bind (run row30129Orientation.signs 15 0xb284b49898424251a4b8b49821949842425142b8b4982194915498424251) = box30129_8_gram134_run0 :=
  box30129_8_gram134_run0_eq

private def box30129_8_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram134_run0 0 0 2 8 (-24639482030453) false).map Grid.toRows)
private def box30129_8_gram134_left : Option (Grid 12) := box30129_8_gram134_leftRows.map Grid.ofRows
private theorem box30129_8_gram134_left_eq : splitChild? row30129Orientation.signs box30129_8_gram134_run0 0 0 2 8 (-24639482030453) false = box30129_8_gram134_left := by decide +kernel

private def box30129_8_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram134_run0 0 0 2 8 (-24639482030453) true).map Grid.toRows)
private def box30129_8_gram134_right : Option (Grid 12) := box30129_8_gram134_rightRows.map Grid.ofRows
private theorem box30129_8_gram134_right_eq : splitChild? row30129Orientation.signs box30129_8_gram134_run0 0 0 2 8 (-24639482030453) true = box30129_8_gram134_right := by decide +kernel

private def box30129_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram134_left.bind (run row30129Orientation.signs 3 0xb984984242b8))).map Grid.toRows)
private def box30129_8_gram135_run0 : Option (Grid 12) := box30129_8_gram135_run0Rows.map Grid.ofRows
private theorem box30129_8_gram135_run0_eq : (box30129_8_gram134_left.bind (run row30129Orientation.signs 3 0xb984984242b8)) = box30129_8_gram135_run0 := by decide +kernel

private theorem box30129_8_gram135_run : box30129_8_gram134_left.bind (run row30129Orientation.signs 3 0xb984984242b8) = box30129_8_gram135_run0 :=
  box30129_8_gram135_run0_eq

def box30129_8_gram135 : Tree 12 := .close 3 0xb984984242b8
private theorem box30129_8_gram135_checked : box30129_8_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram134_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram135_run (by decide +kernel)

private def box30129_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram134_right.bind (run row30129Orientation.signs 7 0x42a8429882b58594b28498b29842))).map Grid.toRows)
private def box30129_8_gram136_run0 : Option (Grid 12) := box30129_8_gram136_run0Rows.map Grid.ofRows
private theorem box30129_8_gram136_run0_eq : (box30129_8_gram134_right.bind (run row30129Orientation.signs 7 0x42a8429882b58594b28498b29842)) = box30129_8_gram136_run0 := by decide +kernel

private theorem box30129_8_gram136_run : box30129_8_gram134_right.bind (run row30129Orientation.signs 7 0x42a8429882b58594b28498b29842) = box30129_8_gram136_run0 :=
  box30129_8_gram136_run0_eq

def box30129_8_gram136 : Tree 12 := .close 7 0x42a8429882b58594b28498b29842
private theorem box30129_8_gram136_checked : box30129_8_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram134_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram136_run (by decide +kernel)

def box30129_8_gram134 : Tree 12 := .split 15 0xb284b49898424251a4b8b49821949842425142b8b4982194915498424251 2 8 (-24639482030453) box30129_8_gram135 box30129_8_gram136
private theorem box30129_8_gram134_checked : box30129_8_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram132_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram134_run box30129_8_gram134_left_eq box30129_8_gram134_right_eq box30129_8_gram135_checked box30129_8_gram136_checked

def box30129_8_gram132 : Tree 12 := .split 4 0x219442b8ba85b285 4 5 (71693881273668) box30129_8_gram133 box30129_8_gram134
private theorem box30129_8_gram132_checked : box30129_8_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram130_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram132_run box30129_8_gram132_left_eq box30129_8_gram132_right_eq box30129_8_gram133_checked box30129_8_gram134_checked

def box30129_8_gram130 : Tree 12 := .split 1 0x9852 5 8 (-83567690755010) box30129_8_gram131 box30129_8_gram132
private theorem box30129_8_gram130_checked : box30129_8_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram129_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram130_run box30129_8_gram130_left_eq box30129_8_gram130_right_eq box30129_8_gram131_checked box30129_8_gram132_checked

private def box30129_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram129_right.bind (run row30129Orientation.signs 28 0x4251542142b882b521b5b285b294b19485b25492b25142b9b49821b5b285b19421948592b152984242b8b4982198b285819498b285929852))).map Grid.toRows)
private def box30129_8_gram137_run0 : Option (Grid 12) := box30129_8_gram137_run0Rows.map Grid.ofRows
private theorem box30129_8_gram137_run0_eq : (box30129_8_gram129_right.bind (run row30129Orientation.signs 28 0x4251542142b882b521b5b285b294b19485b25492b25142b9b49821b5b285b19421948592b152984242b8b4982198b285819498b285929852)) = box30129_8_gram137_run0 := by decide +kernel

private theorem box30129_8_gram137_run : box30129_8_gram129_right.bind (run row30129Orientation.signs 28 0x4251542142b882b521b5b285b294b19485b25492b25142b9b49821b5b285b19421948592b152984242b8b4982198b285819498b285929852) = box30129_8_gram137_run0 :=
  box30129_8_gram137_run0_eq

def box30129_8_gram137 : Tree 12 := .close 28 0x4251542142b882b521b5b285b294b19485b25492b25142b9b49821b5b285b19421948592b152984242b8b4982198b285819498b285929852
private theorem box30129_8_gram137_checked : box30129_8_gram137.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram129_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram137_run (by decide +kernel)

def box30129_8_gram129 : Tree 12 := .split 3 0xb49542959154 2 8 (11855182823638) box30129_8_gram130 box30129_8_gram137
private theorem box30129_8_gram129_checked : box30129_8_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram128_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram129_run box30129_8_gram129_left_eq box30129_8_gram129_right_eq box30129_8_gram130_checked box30129_8_gram137_checked

private def box30129_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram128_right.bind (run row30129Orientation.signs 3 0xb48581a4a451))).map Grid.toRows)
private def box30129_8_gram138_run0 : Option (Grid 12) := box30129_8_gram138_run0Rows.map Grid.ofRows
private theorem box30129_8_gram138_run0_eq : (box30129_8_gram128_right.bind (run row30129Orientation.signs 3 0xb48581a4a451)) = box30129_8_gram138_run0 := by decide +kernel

private theorem box30129_8_gram138_run : box30129_8_gram128_right.bind (run row30129Orientation.signs 3 0xb48581a4a451) = box30129_8_gram138_run0 :=
  box30129_8_gram138_run0_eq

private def box30129_8_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram138_run0 0 0 2 8 (11855182823638) false).map Grid.toRows)
private def box30129_8_gram138_left : Option (Grid 12) := box30129_8_gram138_leftRows.map Grid.ofRows
private theorem box30129_8_gram138_left_eq : splitChild? row30129Orientation.signs box30129_8_gram138_run0 0 0 2 8 (11855182823638) false = box30129_8_gram138_left := by decide +kernel

private def box30129_8_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram138_run0 0 0 2 8 (11855182823638) true).map Grid.toRows)
private def box30129_8_gram138_right : Option (Grid 12) := box30129_8_gram138_rightRows.map Grid.ofRows
private theorem box30129_8_gram138_right_eq : splitChild? row30129Orientation.signs box30129_8_gram138_run0 0 0 2 8 (11855182823638) true = box30129_8_gram138_right := by decide +kernel

private theorem box30129_8_gram139_run : box30129_8_gram138_left.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram138_left :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram138_left

private def box30129_8_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram138_left 0 0 5 8 (-83567690755010) false).map Grid.toRows)
private def box30129_8_gram139_left : Option (Grid 12) := box30129_8_gram139_leftRows.map Grid.ofRows
private theorem box30129_8_gram139_left_eq : splitChild? row30129Orientation.signs box30129_8_gram138_left 0 0 5 8 (-83567690755010) false = box30129_8_gram139_left := by decide +kernel

private def box30129_8_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram138_left 0 0 5 8 (-83567690755010) true).map Grid.toRows)
private def box30129_8_gram139_right : Option (Grid 12) := box30129_8_gram139_rightRows.map Grid.ofRows
private theorem box30129_8_gram139_right_eq : splitChild? row30129Orientation.signs box30129_8_gram138_left 0 0 5 8 (-83567690755010) true = box30129_8_gram139_right := by decide +kernel

private def box30129_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram139_left.bind (run row30129Orientation.signs 9 0x82b5b2848254425154b821a5b485a2854285))).map Grid.toRows)
private def box30129_8_gram140_run0 : Option (Grid 12) := box30129_8_gram140_run0Rows.map Grid.ofRows
private theorem box30129_8_gram140_run0_eq : (box30129_8_gram139_left.bind (run row30129Orientation.signs 9 0x82b5b2848254425154b821a5b485a2854285)) = box30129_8_gram140_run0 := by decide +kernel

private theorem box30129_8_gram140_run : box30129_8_gram139_left.bind (run row30129Orientation.signs 9 0x82b5b2848254425154b821a5b485a2854285) = box30129_8_gram140_run0 :=
  box30129_8_gram140_run0_eq

def box30129_8_gram140 : Tree 12 := .close 9 0x82b5b2848254425154b821a5b485a2854285
private theorem box30129_8_gram140_checked : box30129_8_gram140.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram139_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram140_run (by decide +kernel)

private def box30129_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram139_right.bind (run row30129Orientation.signs 1 0xb285))).map Grid.toRows)
private def box30129_8_gram141_run0 : Option (Grid 12) := box30129_8_gram141_run0Rows.map Grid.ofRows
private theorem box30129_8_gram141_run0_eq : (box30129_8_gram139_right.bind (run row30129Orientation.signs 1 0xb285)) = box30129_8_gram141_run0 := by decide +kernel

private theorem box30129_8_gram141_run : box30129_8_gram139_right.bind (run row30129Orientation.signs 1 0xb285) = box30129_8_gram141_run0 :=
  box30129_8_gram141_run0_eq

private def box30129_8_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram141_run0 0 0 4 5 (161973164625161) false).map Grid.toRows)
private def box30129_8_gram141_left : Option (Grid 12) := box30129_8_gram141_leftRows.map Grid.ofRows
private theorem box30129_8_gram141_left_eq : splitChild? row30129Orientation.signs box30129_8_gram141_run0 0 0 4 5 (161973164625161) false = box30129_8_gram141_left := by decide +kernel

private def box30129_8_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram141_run0 0 0 4 5 (161973164625161) true).map Grid.toRows)
private def box30129_8_gram141_right : Option (Grid 12) := box30129_8_gram141_rightRows.map Grid.ofRows
private theorem box30129_8_gram141_right_eq : splitChild? row30129Orientation.signs box30129_8_gram141_run0 0 0 4 5 (161973164625161) true = box30129_8_gram141_right := by decide +kernel

private def box30129_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram141_left.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_8_gram142_run0 : Option (Grid 12) := box30129_8_gram142_run0Rows.map Grid.ofRows
private theorem box30129_8_gram142_run0_eq : (box30129_8_gram141_left.bind (run row30129Orientation.signs 1 0x9154)) = box30129_8_gram142_run0 := by decide +kernel

private theorem box30129_8_gram142_run : box30129_8_gram141_left.bind (run row30129Orientation.signs 1 0x9154) = box30129_8_gram142_run0 :=
  box30129_8_gram142_run0_eq

private def box30129_8_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram142_run0 0 0 2 8 (-24639482030453) false).map Grid.toRows)
private def box30129_8_gram142_left : Option (Grid 12) := box30129_8_gram142_leftRows.map Grid.ofRows
private theorem box30129_8_gram142_left_eq : splitChild? row30129Orientation.signs box30129_8_gram142_run0 0 0 2 8 (-24639482030453) false = box30129_8_gram142_left := by decide +kernel

private def box30129_8_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram142_run0 0 0 2 8 (-24639482030453) true).map Grid.toRows)
private def box30129_8_gram142_right : Option (Grid 12) := box30129_8_gram142_rightRows.map Grid.ofRows
private theorem box30129_8_gram142_right_eq : splitChild? row30129Orientation.signs box30129_8_gram142_run0 0 0 2 8 (-24639482030453) true = box30129_8_gram142_right := by decide +kernel

private def box30129_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram142_left.bind (run row30129Orientation.signs 13 0xb9849842425142b8b4982198984242512194425142b821989852))).map Grid.toRows)
private def box30129_8_gram143_run0 : Option (Grid 12) := box30129_8_gram143_run0Rows.map Grid.ofRows
private theorem box30129_8_gram143_run0_eq : (box30129_8_gram142_left.bind (run row30129Orientation.signs 13 0xb9849842425142b8b4982198984242512194425142b821989852)) = box30129_8_gram143_run0 := by decide +kernel

private theorem box30129_8_gram143_run : box30129_8_gram142_left.bind (run row30129Orientation.signs 13 0xb9849842425142b8b4982198984242512194425142b821989852) = box30129_8_gram143_run0 :=
  box30129_8_gram143_run0_eq

def box30129_8_gram143 : Tree 12 := .close 13 0xb9849842425142b8b4982198984242512194425142b821989852
private theorem box30129_8_gram143_checked : box30129_8_gram143.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram142_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram143_run (by decide +kernel)

private def box30129_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram142_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989852))).map Grid.toRows)
private def box30129_8_gram144_run0 : Option (Grid 12) := box30129_8_gram144_run0Rows.map Grid.ofRows
private theorem box30129_8_gram144_run0_eq : (box30129_8_gram142_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989852)) = box30129_8_gram144_run0 := by decide +kernel

private theorem box30129_8_gram144_run : box30129_8_gram142_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989852) = box30129_8_gram144_run0 :=
  box30129_8_gram144_run0_eq

def box30129_8_gram144 : Tree 12 := .close 6 0xb9849842425142b821989852
private theorem box30129_8_gram144_checked : box30129_8_gram144.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram142_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram144_run (by decide +kernel)

def box30129_8_gram142 : Tree 12 := .split 1 0x9154 2 8 (-24639482030453) box30129_8_gram143 box30129_8_gram144
private theorem box30129_8_gram142_checked : box30129_8_gram142.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram141_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram142_run box30129_8_gram142_left_eq box30129_8_gram142_right_eq box30129_8_gram143_checked box30129_8_gram144_checked

private def box30129_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram141_right.bind (run row30129Orientation.signs 4 0x219581a49154a451))).map Grid.toRows)
private def box30129_8_gram145_run0 : Option (Grid 12) := box30129_8_gram145_run0Rows.map Grid.ofRows
private theorem box30129_8_gram145_run0_eq : (box30129_8_gram141_right.bind (run row30129Orientation.signs 4 0x219581a49154a451)) = box30129_8_gram145_run0 := by decide +kernel

private theorem box30129_8_gram145_run : box30129_8_gram141_right.bind (run row30129Orientation.signs 4 0x219581a49154a451) = box30129_8_gram145_run0 :=
  box30129_8_gram145_run0_eq

private def box30129_8_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram145_run0 0 0 2 8 (-24639482030453) false).map Grid.toRows)
private def box30129_8_gram145_left : Option (Grid 12) := box30129_8_gram145_leftRows.map Grid.ofRows
private theorem box30129_8_gram145_left_eq : splitChild? row30129Orientation.signs box30129_8_gram145_run0 0 0 2 8 (-24639482030453) false = box30129_8_gram145_left := by decide +kernel

private def box30129_8_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram145_run0 0 0 2 8 (-24639482030453) true).map Grid.toRows)
private def box30129_8_gram145_right : Option (Grid 12) := box30129_8_gram145_rightRows.map Grid.ofRows
private theorem box30129_8_gram145_right_eq : splitChild? row30129Orientation.signs box30129_8_gram145_run0 0 0 2 8 (-24639482030453) true = box30129_8_gram145_right := by decide +kernel

private theorem box30129_8_gram146_run : box30129_8_gram145_left.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram145_left :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram145_left

private def box30129_8_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram145_left 0 0 5 8 (-52899362576551) false).map Grid.toRows)
private def box30129_8_gram146_left : Option (Grid 12) := box30129_8_gram146_leftRows.map Grid.ofRows
private theorem box30129_8_gram146_left_eq : splitChild? row30129Orientation.signs box30129_8_gram145_left 0 0 5 8 (-52899362576551) false = box30129_8_gram146_left := by decide +kernel

private def box30129_8_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram145_left 0 0 5 8 (-52899362576551) true).map Grid.toRows)
private def box30129_8_gram146_right : Option (Grid 12) := box30129_8_gram146_rightRows.map Grid.ofRows
private theorem box30129_8_gram146_right_eq : splitChild? row30129Orientation.signs box30129_8_gram145_left 0 0 5 8 (-52899362576551) true = box30129_8_gram146_right := by decide +kernel

private def box30129_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram146_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_8_gram147_run0 : Option (Grid 12) := box30129_8_gram147_run0Rows.map Grid.ofRows
private theorem box30129_8_gram147_run0_eq : (box30129_8_gram146_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_8_gram147_run0 := by decide +kernel

private theorem box30129_8_gram147_run : box30129_8_gram146_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_8_gram147_run0 :=
  box30129_8_gram147_run0_eq

def box30129_8_gram147 : Tree 12 := .close 1 0x8054
private theorem box30129_8_gram147_checked : box30129_8_gram147.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram146_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram147_run (by decide +kernel)

private def box30129_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram146_right.bind (run row30129Orientation.signs 1 0x4285))).map Grid.toRows)
private def box30129_8_gram148_run0 : Option (Grid 12) := box30129_8_gram148_run0Rows.map Grid.ofRows
private theorem box30129_8_gram148_run0_eq : (box30129_8_gram146_right.bind (run row30129Orientation.signs 1 0x4285)) = box30129_8_gram148_run0 := by decide +kernel

private theorem box30129_8_gram148_run : box30129_8_gram146_right.bind (run row30129Orientation.signs 1 0x4285) = box30129_8_gram148_run0 :=
  box30129_8_gram148_run0_eq

private def box30129_8_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram148_run0 0 0 4 5 (184542985463034) false).map Grid.toRows)
private def box30129_8_gram148_left : Option (Grid 12) := box30129_8_gram148_leftRows.map Grid.ofRows
private theorem box30129_8_gram148_left_eq : splitChild? row30129Orientation.signs box30129_8_gram148_run0 0 0 4 5 (184542985463034) false = box30129_8_gram148_left := by decide +kernel

private def box30129_8_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram148_run0 0 0 4 5 (184542985463034) true).map Grid.toRows)
private def box30129_8_gram148_right : Option (Grid 12) := box30129_8_gram148_rightRows.map Grid.ofRows
private theorem box30129_8_gram148_right_eq : splitChild? row30129Orientation.signs box30129_8_gram148_run0 0 0 4 5 (184542985463034) true = box30129_8_gram148_right := by decide +kernel

private def box30129_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram148_left.bind (run row30129Orientation.signs 11 0xb98498424251b4982185215498424251219491544251))).map Grid.toRows)
private def box30129_8_gram149_run0 : Option (Grid 12) := box30129_8_gram149_run0Rows.map Grid.ofRows
private theorem box30129_8_gram149_run0_eq : (box30129_8_gram148_left.bind (run row30129Orientation.signs 11 0xb98498424251b4982185215498424251219491544251)) = box30129_8_gram149_run0 := by decide +kernel

private theorem box30129_8_gram149_run : box30129_8_gram148_left.bind (run row30129Orientation.signs 11 0xb98498424251b4982185215498424251219491544251) = box30129_8_gram149_run0 :=
  box30129_8_gram149_run0_eq

def box30129_8_gram149 : Tree 12 := .close 11 0xb98498424251b4982185215498424251219491544251
private theorem box30129_8_gram149_checked : box30129_8_gram149.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram148_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram149_run (by decide +kernel)

private def box30129_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram148_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_8_gram150_run0 : Option (Grid 12) := box30129_8_gram150_run0Rows.map Grid.ofRows
private theorem box30129_8_gram150_run0_eq : (box30129_8_gram148_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_8_gram150_run0 := by decide +kernel

private theorem box30129_8_gram150_run : box30129_8_gram148_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_8_gram150_run0 :=
  box30129_8_gram150_run0_eq

def box30129_8_gram150 : Tree 12 := .close 1 0x8054
private theorem box30129_8_gram150_checked : box30129_8_gram150.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram148_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram150_run (by decide +kernel)

def box30129_8_gram148 : Tree 12 := .split 1 0x4285 4 5 (184542985463034) box30129_8_gram149 box30129_8_gram150
private theorem box30129_8_gram148_checked : box30129_8_gram148.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram146_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram148_run box30129_8_gram148_left_eq box30129_8_gram148_right_eq box30129_8_gram149_checked box30129_8_gram150_checked

def box30129_8_gram146 : Tree 12 := .split 0 0x0 5 8 (-52899362576551) box30129_8_gram147 box30129_8_gram148
private theorem box30129_8_gram146_checked : box30129_8_gram146.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram145_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram146_run box30129_8_gram146_left_eq box30129_8_gram146_right_eq box30129_8_gram147_checked box30129_8_gram148_checked

private def box30129_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram145_right.bind (run row30129Orientation.signs 8 0x51945482918298424251219842859852))).map Grid.toRows)
private def box30129_8_gram151_run0 : Option (Grid 12) := box30129_8_gram151_run0Rows.map Grid.ofRows
private theorem box30129_8_gram151_run0_eq : (box30129_8_gram145_right.bind (run row30129Orientation.signs 8 0x51945482918298424251219842859852)) = box30129_8_gram151_run0 := by decide +kernel

private theorem box30129_8_gram151_run : box30129_8_gram145_right.bind (run row30129Orientation.signs 8 0x51945482918298424251219842859852) = box30129_8_gram151_run0 :=
  box30129_8_gram151_run0_eq

def box30129_8_gram151 : Tree 12 := .close 8 0x51945482918298424251219842859852
private theorem box30129_8_gram151_checked : box30129_8_gram151.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram145_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram151_run (by decide +kernel)

def box30129_8_gram145 : Tree 12 := .split 4 0x219581a49154a451 2 8 (-24639482030453) box30129_8_gram146 box30129_8_gram151
private theorem box30129_8_gram145_checked : box30129_8_gram145.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram141_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram145_run box30129_8_gram145_left_eq box30129_8_gram145_right_eq box30129_8_gram146_checked box30129_8_gram151_checked

def box30129_8_gram141 : Tree 12 := .split 1 0xb285 4 5 (161973164625161) box30129_8_gram142 box30129_8_gram145
private theorem box30129_8_gram141_checked : box30129_8_gram141.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram139_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram141_run box30129_8_gram141_left_eq box30129_8_gram141_right_eq box30129_8_gram142_checked box30129_8_gram145_checked

def box30129_8_gram139 : Tree 12 := .split 0 0x0 5 8 (-83567690755010) box30129_8_gram140 box30129_8_gram141
private theorem box30129_8_gram139_checked : box30129_8_gram139.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram138_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram139_run box30129_8_gram139_left_eq box30129_8_gram139_right_eq box30129_8_gram140_checked box30129_8_gram141_checked

private def box30129_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram138_right.bind (run row30129Orientation.signs 23 0x42b8b29882b5b294b4929842425142b9b49821b5b19421949182b1529842425142a8b4982198b285859291829852))).map Grid.toRows)
private def box30129_8_gram152_run0 : Option (Grid 12) := box30129_8_gram152_run0Rows.map Grid.ofRows
private theorem box30129_8_gram152_run0_eq : (box30129_8_gram138_right.bind (run row30129Orientation.signs 23 0x42b8b29882b5b294b4929842425142b9b49821b5b19421949182b1529842425142a8b4982198b285859291829852)) = box30129_8_gram152_run0 := by decide +kernel

private theorem box30129_8_gram152_run : box30129_8_gram138_right.bind (run row30129Orientation.signs 23 0x42b8b29882b5b294b4929842425142b9b49821b5b19421949182b1529842425142a8b4982198b285859291829852) = box30129_8_gram152_run0 :=
  box30129_8_gram152_run0_eq

def box30129_8_gram152 : Tree 12 := .close 23 0x42b8b29882b5b294b4929842425142b9b49821b5b19421949182b1529842425142a8b4982198b285859291829852
private theorem box30129_8_gram152_checked : box30129_8_gram152.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram138_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram152_run (by decide +kernel)

def box30129_8_gram138 : Tree 12 := .split 3 0xb48581a4a451 2 8 (11855182823638) box30129_8_gram139 box30129_8_gram152
private theorem box30129_8_gram138_checked : box30129_8_gram138.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram128_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram138_run box30129_8_gram138_left_eq box30129_8_gram138_right_eq box30129_8_gram139_checked box30129_8_gram152_checked

def box30129_8_gram128 : Tree 12 := .split 0 0x0 4 5 (116833522949415) box30129_8_gram129 box30129_8_gram138
theorem box30129_8_gram128_checked : box30129_8_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram128_run box30129_8_gram128_left_eq box30129_8_gram128_right_eq box30129_8_gram129_checked box30129_8_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.Bounds

/-! # Gram checks for row 12134 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_9_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram142_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_9_gram212_run0 : Option (Grid 12) := box12134_9_gram212_run0Rows.map Grid.ofRows
private theorem box12134_9_gram212_run0_eq : (box12134_9_gram142_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_9_gram212_run0 := by decide +kernel

private theorem box12134_9_gram212_run : box12134_9_gram142_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_9_gram212_run0 :=
  box12134_9_gram212_run0_eq

private def box12134_9_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram212_run0 0 0 3 9 (161441033371359) false).map Grid.toRows)
private def box12134_9_gram212_left : Option (Grid 12) := box12134_9_gram212_leftRows.map Grid.ofRows
private theorem box12134_9_gram212_left_eq : splitChild? row12134Orientation.signs box12134_9_gram212_run0 0 0 3 9 (161441033371359) false = box12134_9_gram212_left := by decide +kernel

private def box12134_9_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram212_run0 0 0 3 9 (161441033371359) true).map Grid.toRows)
private def box12134_9_gram212_right : Option (Grid 12) := box12134_9_gram212_rightRows.map Grid.ofRows
private theorem box12134_9_gram212_right_eq : splitChild? row12134Orientation.signs box12134_9_gram212_run0 0 0 3 9 (161441033371359) true = box12134_9_gram212_right := by decide +kernel

private theorem box12134_9_gram213_run : box12134_9_gram212_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram212_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram212_left

private def box12134_9_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram212_left 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box12134_9_gram213_left : Option (Grid 12) := box12134_9_gram213_leftRows.map Grid.ofRows
private theorem box12134_9_gram213_left_eq : splitChild? row12134Orientation.signs box12134_9_gram212_left 0 0 3 10 (-69358615698396) false = box12134_9_gram213_left := by decide +kernel

private def box12134_9_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram212_left 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box12134_9_gram213_right : Option (Grid 12) := box12134_9_gram213_rightRows.map Grid.ofRows
private theorem box12134_9_gram213_right_eq : splitChild? row12134Orientation.signs box12134_9_gram212_left 0 0 3 10 (-69358615698396) true = box12134_9_gram213_right := by decide +kernel

private theorem box12134_9_gram214_run : box12134_9_gram213_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram213_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram213_left

private def box12134_9_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram213_left 0 0 9 10 (161441033371359) false).map Grid.toRows)
private def box12134_9_gram214_left : Option (Grid 12) := box12134_9_gram214_leftRows.map Grid.ofRows
private theorem box12134_9_gram214_left_eq : splitChild? row12134Orientation.signs box12134_9_gram213_left 0 0 9 10 (161441033371359) false = box12134_9_gram214_left := by decide +kernel

private def box12134_9_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram213_left 0 0 9 10 (161441033371359) true).map Grid.toRows)
private def box12134_9_gram214_right : Option (Grid 12) := box12134_9_gram214_rightRows.map Grid.ofRows
private theorem box12134_9_gram214_right_eq : splitChild? row12134Orientation.signs box12134_9_gram213_left 0 0 9 10 (161441033371359) true = box12134_9_gram214_right := by decide +kernel

private def box12134_9_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram214_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_9_gram215_run0 : Option (Grid 12) := box12134_9_gram215_run0Rows.map Grid.ofRows
private theorem box12134_9_gram215_run0_eq : (box12134_9_gram214_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_9_gram215_run0 := by decide +kernel

private theorem box12134_9_gram215_run : box12134_9_gram214_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_9_gram215_run0 :=
  box12134_9_gram215_run0_eq

private def box12134_9_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram215_run0 0 0 3 9 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram215_left : Option (Grid 12) := box12134_9_gram215_leftRows.map Grid.ofRows
private theorem box12134_9_gram215_left_eq : splitChild? row12134Orientation.signs box12134_9_gram215_run0 0 0 3 9 (138420428953118) false = box12134_9_gram215_left := by decide +kernel

private def box12134_9_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram215_run0 0 0 3 9 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram215_right : Option (Grid 12) := box12134_9_gram215_rightRows.map Grid.ofRows
private theorem box12134_9_gram215_right_eq : splitChild? row12134Orientation.signs box12134_9_gram215_run0 0 0 3 9 (138420428953118) true = box12134_9_gram215_right := by decide +kernel

private def box12134_9_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram215_left.bind (run row12134Orientation.signs 5 0x817387a3a89381939031))).map Grid.toRows)
private def box12134_9_gram216_run0 : Option (Grid 12) := box12134_9_gram216_run0Rows.map Grid.ofRows
private theorem box12134_9_gram216_run0_eq : (box12134_9_gram215_left.bind (run row12134Orientation.signs 5 0x817387a3a89381939031)) = box12134_9_gram216_run0 := by decide +kernel

private theorem box12134_9_gram216_run : box12134_9_gram215_left.bind (run row12134Orientation.signs 5 0x817387a3a89381939031) = box12134_9_gram216_run0 :=
  box12134_9_gram216_run0_eq

private def box12134_9_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram216_run0 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box12134_9_gram216_left : Option (Grid 12) := box12134_9_gram216_leftRows.map Grid.ofRows
private theorem box12134_9_gram216_left_eq : splitChild? row12134Orientation.signs box12134_9_gram216_run0 0 0 3 10 (-92379220116637) false = box12134_9_gram216_left := by decide +kernel

private def box12134_9_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram216_run0 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box12134_9_gram216_right : Option (Grid 12) := box12134_9_gram216_rightRows.map Grid.ofRows
private theorem box12134_9_gram216_right_eq : splitChild? row12134Orientation.signs box12134_9_gram216_run0 0 0 3 10 (-92379220116637) true = box12134_9_gram216_right := by decide +kernel

private def box12134_9_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram216_left.bind (run row12134Orientation.signs 13 0xa83181a0a810a894a19491838173a0737081847187a3a893a093))).map Grid.toRows)
private def box12134_9_gram217_run0 : Option (Grid 12) := box12134_9_gram217_run0Rows.map Grid.ofRows
private theorem box12134_9_gram217_run0_eq : (box12134_9_gram216_left.bind (run row12134Orientation.signs 13 0xa83181a0a810a894a19491838173a0737081847187a3a893a093)) = box12134_9_gram217_run0 := by decide +kernel

private theorem box12134_9_gram217_run : box12134_9_gram216_left.bind (run row12134Orientation.signs 13 0xa83181a0a810a894a19491838173a0737081847187a3a893a093) = box12134_9_gram217_run0 :=
  box12134_9_gram217_run0_eq

def box12134_9_gram217 : Tree 12 := .close 13 0xa83181a0a810a894a19491838173a0737081847187a3a893a093
private theorem box12134_9_gram217_checked : box12134_9_gram217.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram216_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram217_run (by decide +kernel)

private def box12134_9_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram216_right.bind (run row12134Orientation.signs 15 0xa081a041a03140314398a19491838173a0737081847143bab3a787a3a893))).map Grid.toRows)
private def box12134_9_gram218_run0 : Option (Grid 12) := box12134_9_gram218_run0Rows.map Grid.ofRows
private theorem box12134_9_gram218_run0_eq : (box12134_9_gram216_right.bind (run row12134Orientation.signs 15 0xa081a041a03140314398a19491838173a0737081847143bab3a787a3a893)) = box12134_9_gram218_run0 := by decide +kernel

private theorem box12134_9_gram218_run : box12134_9_gram216_right.bind (run row12134Orientation.signs 15 0xa081a041a03140314398a19491838173a0737081847143bab3a787a3a893) = box12134_9_gram218_run0 :=
  box12134_9_gram218_run0_eq

def box12134_9_gram218 : Tree 12 := .close 15 0xa081a041a03140314398a19491838173a0737081847143bab3a787a3a893
private theorem box12134_9_gram218_checked : box12134_9_gram218.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram216_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram218_run (by decide +kernel)

def box12134_9_gram216 : Tree 12 := .split 5 0x817387a3a89381939031 3 10 (-92379220116637) box12134_9_gram217 box12134_9_gram218
private theorem box12134_9_gram216_checked : box12134_9_gram216.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram215_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram216_run box12134_9_gram216_left_eq box12134_9_gram216_right_eq box12134_9_gram217_checked box12134_9_gram218_checked

private def box12134_9_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram215_right.bind (run row12134Orientation.signs 32 0xa09490a3a0734031a3904390431090a44031431043987081847140314310439887a38173a073708184714031a8904310439887a3a093a07370818471873190314031a890439890a38193a09391838173a07370818471903187a3a89381939183))).map Grid.toRows)
private def box12134_9_gram219_run0 : Option (Grid 12) := box12134_9_gram219_run0Rows.map Grid.ofRows
private theorem box12134_9_gram219_run0_eq : (box12134_9_gram215_right.bind (run row12134Orientation.signs 32 0xa09490a3a0734031a3904390431090a44031431043987081847140314310439887a38173a073708184714031a8904310439887a3a093a07370818471873190314031a890439890a38193a09391838173a07370818471903187a3a89381939183)) = box12134_9_gram219_run0 := by decide +kernel

private def box12134_9_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram219_run0.bind (run row12134Orientation.signs 16 0xa09490a3a0734031a3904390431090a440314310439870818471403143104398))).map Grid.toRows)
private def box12134_9_gram219_run32 : Option (Grid 12) := box12134_9_gram219_run32Rows.map Grid.ofRows
private theorem box12134_9_gram219_run32_eq : (box12134_9_gram219_run0.bind (run row12134Orientation.signs 16 0xa09490a3a0734031a3904390431090a440314310439870818471403143104398)) = box12134_9_gram219_run32 := by decide +kernel

private theorem box12134_9_gram219_run : box12134_9_gram215_right.bind (run row12134Orientation.signs 48 0xa09490a3a0734031a3904390431090a44031431043987081847140314310439887a38173a073708184714031a8904310439887a3a093a07370818471873190314031a890439890a38193a09391838173a07370818471903187a3a89381939183) = box12134_9_gram219_run32 :=
  run_from_eq row12134Orientation.signs 32 16 0xa09490a3a0734031a3904390431090a44031431043987081847140314310439887a38173a073708184714031a8904310439887a3a093a07370818471873190314031a890439890a38193a09391838173a07370818471903187a3a89381939183 box12134_9_gram219_run0_eq (box12134_9_gram219_run32_eq)

def box12134_9_gram219 : Tree 12 := .close 48 0xa09490a3a0734031a3904390431090a44031431043987081847140314310439887a38173a073708184714031a8904310439887a3a093a07370818471873190314031a890439890a38193a09391838173a07370818471903187a3a89381939183
private theorem box12134_9_gram219_checked : box12134_9_gram219.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram215_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram219_run (by decide +kernel)

def box12134_9_gram215 : Tree 12 := .split 1 0xb4a9 3 9 (138420428953118) box12134_9_gram216 box12134_9_gram219
private theorem box12134_9_gram215_checked : box12134_9_gram215.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram214_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram215_run box12134_9_gram215_left_eq box12134_9_gram215_right_eq box12134_9_gram216_checked box12134_9_gram219_checked

private def box12134_9_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram214_right.bind (run row12134Orientation.signs 17 0x319881a7a895a194917487a3819391838173973195baa8b997a891a4a19487a3a893))).map Grid.toRows)
private def box12134_9_gram220_run0 : Option (Grid 12) := box12134_9_gram220_run0Rows.map Grid.ofRows
private theorem box12134_9_gram220_run0_eq : (box12134_9_gram214_right.bind (run row12134Orientation.signs 17 0x319881a7a895a194917487a3819391838173973195baa8b997a891a4a19487a3a893)) = box12134_9_gram220_run0 := by decide +kernel

private theorem box12134_9_gram220_run : box12134_9_gram214_right.bind (run row12134Orientation.signs 17 0x319881a7a895a194917487a3819391838173973195baa8b997a891a4a19487a3a893) = box12134_9_gram220_run0 :=
  box12134_9_gram220_run0_eq

def box12134_9_gram220 : Tree 12 := .close 17 0x319881a7a895a194917487a3819391838173973195baa8b997a891a4a19487a3a893
private theorem box12134_9_gram220_checked : box12134_9_gram220.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram214_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram220_run (by decide +kernel)

def box12134_9_gram214 : Tree 12 := .split 0 0x0 9 10 (161441033371359) box12134_9_gram215 box12134_9_gram220
private theorem box12134_9_gram214_checked : box12134_9_gram214.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram213_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram214_run box12134_9_gram214_left_eq box12134_9_gram214_right_eq box12134_9_gram215_checked box12134_9_gram220_checked

private theorem box12134_9_gram221_run : box12134_9_gram213_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram213_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram213_right

private def box12134_9_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram213_right 0 0 9 10 (161441033371359) false).map Grid.toRows)
private def box12134_9_gram221_left : Option (Grid 12) := box12134_9_gram221_leftRows.map Grid.ofRows
private theorem box12134_9_gram221_left_eq : splitChild? row12134Orientation.signs box12134_9_gram213_right 0 0 9 10 (161441033371359) false = box12134_9_gram221_left := by decide +kernel

private def box12134_9_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram213_right 0 0 9 10 (161441033371359) true).map Grid.toRows)
private def box12134_9_gram221_right : Option (Grid 12) := box12134_9_gram221_rightRows.map Grid.ofRows
private theorem box12134_9_gram221_right_eq : splitChild? row12134Orientation.signs box12134_9_gram213_right 0 0 9 10 (161441033371359) true = box12134_9_gram221_right := by decide +kernel

private theorem box12134_9_gram222_run : box12134_9_gram221_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram221_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram221_left

private def box12134_9_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram221_left 0 0 3 9 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram222_left : Option (Grid 12) := box12134_9_gram222_leftRows.map Grid.ofRows
private theorem box12134_9_gram222_left_eq : splitChild? row12134Orientation.signs box12134_9_gram221_left 0 0 3 9 (138420428953118) false = box12134_9_gram222_left := by decide +kernel

private def box12134_9_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram221_left 0 0 3 9 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram222_right : Option (Grid 12) := box12134_9_gram222_rightRows.map Grid.ofRows
private theorem box12134_9_gram222_right_eq : splitChild? row12134Orientation.signs box12134_9_gram221_left 0 0 3 9 (138420428953118) true = box12134_9_gram222_right := by decide +kernel

private def box12134_9_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram222_left.bind (run row12134Orientation.signs 32 0xa930a320321090a4a09490a3a073403121a04390a13090a4a394a094708487a390a3a093a0734031431090a4a394708487a3a8938493a093a07340314310a3944031431040314310403143a99083))).map Grid.toRows)
private def box12134_9_gram223_run0 : Option (Grid 12) := box12134_9_gram223_run0Rows.map Grid.ofRows
private theorem box12134_9_gram223_run0_eq : (box12134_9_gram222_left.bind (run row12134Orientation.signs 32 0xa930a320321090a4a09490a3a073403121a04390a13090a4a394a094708487a390a3a093a0734031431090a4a394708487a3a8938493a093a07340314310a3944031431040314310403143a99083)) = box12134_9_gram223_run0 := by decide +kernel

private def box12134_9_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram223_run0.bind (run row12134Orientation.signs 7 0xa930a320321090a4a09490a3a073))).map Grid.toRows)
private def box12134_9_gram223_run32 : Option (Grid 12) := box12134_9_gram223_run32Rows.map Grid.ofRows
private theorem box12134_9_gram223_run32_eq : (box12134_9_gram223_run0.bind (run row12134Orientation.signs 7 0xa930a320321090a4a09490a3a073)) = box12134_9_gram223_run32 := by decide +kernel

private theorem box12134_9_gram223_run : box12134_9_gram222_left.bind (run row12134Orientation.signs 39 0xa930a320321090a4a09490a3a073403121a04390a13090a4a394a094708487a390a3a093a0734031431090a4a394708487a3a8938493a093a07340314310a3944031431040314310403143a99083) = box12134_9_gram223_run32 :=
  run_from_eq row12134Orientation.signs 32 7 0xa930a320321090a4a09490a3a073403121a04390a13090a4a394a094708487a390a3a093a0734031431090a4a394708487a3a8938493a093a07340314310a3944031431040314310403143a99083 box12134_9_gram223_run0_eq (box12134_9_gram223_run32_eq)

def box12134_9_gram223 : Tree 12 := .close 39 0xa930a320321090a4a09490a3a073403121a04390a13090a4a394a094708487a390a3a093a0734031431090a4a394708487a3a8938493a093a07340314310a3944031431040314310403143a99083
private theorem box12134_9_gram223_checked : box12134_9_gram223.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram222_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram223_run (by decide +kernel)

private def box12134_9_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram222_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_9_gram224_run0 : Option (Grid 12) := box12134_9_gram224_run0Rows.map Grid.ofRows
private theorem box12134_9_gram224_run0_eq : (box12134_9_gram222_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_9_gram224_run0 := by decide +kernel

private theorem box12134_9_gram224_run : box12134_9_gram222_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_9_gram224_run0 :=
  box12134_9_gram224_run0_eq

private def box12134_9_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram224_run0 0 0 3 10 (-46338011280155) false).map Grid.toRows)
private def box12134_9_gram224_left : Option (Grid 12) := box12134_9_gram224_leftRows.map Grid.ofRows
private theorem box12134_9_gram224_left_eq : splitChild? row12134Orientation.signs box12134_9_gram224_run0 0 0 3 10 (-46338011280155) false = box12134_9_gram224_left := by decide +kernel

private def box12134_9_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram224_run0 0 0 3 10 (-46338011280155) true).map Grid.toRows)
private def box12134_9_gram224_right : Option (Grid 12) := box12134_9_gram224_rightRows.map Grid.ofRows
private theorem box12134_9_gram224_right_eq : splitChild? row12134Orientation.signs box12134_9_gram224_run0 0 0 3 10 (-46338011280155) true = box12134_9_gram224_right := by decide +kernel

private def box12134_9_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram224_left.bind (run row12134Orientation.signs 5 0xa0737081b3a787a3a893))).map Grid.toRows)
private def box12134_9_gram225_run0 : Option (Grid 12) := box12134_9_gram225_run0Rows.map Grid.ofRows
private theorem box12134_9_gram225_run0_eq : (box12134_9_gram224_left.bind (run row12134Orientation.signs 5 0xa0737081b3a787a3a893)) = box12134_9_gram225_run0 := by decide +kernel

private theorem box12134_9_gram225_run : box12134_9_gram224_left.bind (run row12134Orientation.signs 5 0xa0737081b3a787a3a893) = box12134_9_gram225_run0 :=
  box12134_9_gram225_run0_eq

private def box12134_9_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram225_run0 0 0 9 10 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram225_left : Option (Grid 12) := box12134_9_gram225_leftRows.map Grid.ofRows
private theorem box12134_9_gram225_left_eq : splitChild? row12134Orientation.signs box12134_9_gram225_run0 0 0 9 10 (138420428953118) false = box12134_9_gram225_left := by decide +kernel

private def box12134_9_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram225_run0 0 0 9 10 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram225_right : Option (Grid 12) := box12134_9_gram225_rightRows.map Grid.ofRows
private theorem box12134_9_gram225_right_eq : splitChild? row12134Orientation.signs box12134_9_gram225_run0 0 0 9 10 (138420428953118) true = box12134_9_gram225_right := by decide +kernel

private def box12134_9_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram225_left.bind (run row12134Orientation.signs 11 0x431040a990a4a094a0939031403143bab4a943a990a3))).map Grid.toRows)
private def box12134_9_gram226_run0 : Option (Grid 12) := box12134_9_gram226_run0Rows.map Grid.ofRows
private theorem box12134_9_gram226_run0_eq : (box12134_9_gram225_left.bind (run row12134Orientation.signs 11 0x431040a990a4a094a0939031403143bab4a943a990a3)) = box12134_9_gram226_run0 := by decide +kernel

private theorem box12134_9_gram226_run : box12134_9_gram225_left.bind (run row12134Orientation.signs 11 0x431040a990a4a094a0939031403143bab4a943a990a3) = box12134_9_gram226_run0 :=
  box12134_9_gram226_run0_eq

def box12134_9_gram226 : Tree 12 := .close 11 0x431040a990a4a094a0939031403143bab4a943a990a3
private theorem box12134_9_gram226_checked : box12134_9_gram226.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram225_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram226_run (by decide +kernel)

private def box12134_9_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram225_right.bind (run row12134Orientation.signs 8 0xa09490a3a0939031403143bab4a943a9))).map Grid.toRows)
private def box12134_9_gram227_run0 : Option (Grid 12) := box12134_9_gram227_run0Rows.map Grid.ofRows
private theorem box12134_9_gram227_run0_eq : (box12134_9_gram225_right.bind (run row12134Orientation.signs 8 0xa09490a3a0939031403143bab4a943a9)) = box12134_9_gram227_run0 := by decide +kernel

private theorem box12134_9_gram227_run : box12134_9_gram225_right.bind (run row12134Orientation.signs 8 0xa09490a3a0939031403143bab4a943a9) = box12134_9_gram227_run0 :=
  box12134_9_gram227_run0_eq

def box12134_9_gram227 : Tree 12 := .close 8 0xa09490a3a0939031403143bab4a943a9
private theorem box12134_9_gram227_checked : box12134_9_gram227.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram225_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram227_run (by decide +kernel)

def box12134_9_gram225 : Tree 12 := .split 5 0xa0737081b3a787a3a893 9 10 (138420428953118) box12134_9_gram226 box12134_9_gram227
private theorem box12134_9_gram225_checked : box12134_9_gram225.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram224_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram225_run box12134_9_gram225_left_eq box12134_9_gram225_right_eq box12134_9_gram226_checked box12134_9_gram227_checked

private def box12134_9_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram224_right.bind (run row12134Orientation.signs 18 0xa09490a3a073a943708140314310a39440314310403143a9a093439190319174978387a3))).map Grid.toRows)
private def box12134_9_gram228_run0 : Option (Grid 12) := box12134_9_gram228_run0Rows.map Grid.ofRows
private theorem box12134_9_gram228_run0_eq : (box12134_9_gram224_right.bind (run row12134Orientation.signs 18 0xa09490a3a073a943708140314310a39440314310403143a9a093439190319174978387a3)) = box12134_9_gram228_run0 := by decide +kernel

private theorem box12134_9_gram228_run : box12134_9_gram224_right.bind (run row12134Orientation.signs 18 0xa09490a3a073a943708140314310a39440314310403143a9a093439190319174978387a3) = box12134_9_gram228_run0 :=
  box12134_9_gram228_run0_eq

def box12134_9_gram228 : Tree 12 := .close 18 0xa09490a3a073a943708140314310a39440314310403143a9a093439190319174978387a3
private theorem box12134_9_gram228_checked : box12134_9_gram228.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram224_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram228_run (by decide +kernel)

def box12134_9_gram224 : Tree 12 := .split 1 0x8193 3 10 (-46338011280155) box12134_9_gram225 box12134_9_gram228
private theorem box12134_9_gram224_checked : box12134_9_gram224.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram222_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram224_run box12134_9_gram224_left_eq box12134_9_gram224_right_eq box12134_9_gram225_checked box12134_9_gram228_checked

def box12134_9_gram222 : Tree 12 := .split 0 0x0 3 9 (138420428953118) box12134_9_gram223 box12134_9_gram224
private theorem box12134_9_gram222_checked : box12134_9_gram222.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram221_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram222_run box12134_9_gram222_left_eq box12134_9_gram222_right_eq box12134_9_gram223_checked box12134_9_gram224_checked

private def box12134_9_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram221_right.bind (run row12134Orientation.signs 32 0x90a44031431040314310a08140314310b0a4a0939041403143104031431040314310819343914031a194917443919731a085917487a3973197a5a895b4959174973195ba97a491a4a194))).map Grid.toRows)
private def box12134_9_gram229_run0 : Option (Grid 12) := box12134_9_gram229_run0Rows.map Grid.ofRows
private theorem box12134_9_gram229_run0_eq : (box12134_9_gram221_right.bind (run row12134Orientation.signs 32 0x90a44031431040314310a08140314310b0a4a0939041403143104031431040314310819343914031a194917443919731a085917487a3973197a5a895b4959174973195ba97a491a4a194)) = box12134_9_gram229_run0 := by decide +kernel

private def box12134_9_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram229_run0.bind (run row12134Orientation.signs 5 0x90a44031431040314310))).map Grid.toRows)
private def box12134_9_gram229_run32 : Option (Grid 12) := box12134_9_gram229_run32Rows.map Grid.ofRows
private theorem box12134_9_gram229_run32_eq : (box12134_9_gram229_run0.bind (run row12134Orientation.signs 5 0x90a44031431040314310)) = box12134_9_gram229_run32 := by decide +kernel

private theorem box12134_9_gram229_run : box12134_9_gram221_right.bind (run row12134Orientation.signs 37 0x90a44031431040314310a08140314310b0a4a0939041403143104031431040314310819343914031a194917443919731a085917487a3973197a5a895b4959174973195ba97a491a4a194) = box12134_9_gram229_run32 :=
  run_from_eq row12134Orientation.signs 32 5 0x90a44031431040314310a08140314310b0a4a0939041403143104031431040314310819343914031a194917443919731a085917487a3973197a5a895b4959174973195ba97a491a4a194 box12134_9_gram229_run0_eq (box12134_9_gram229_run32_eq)

private def box12134_9_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram229_run32 0 0 3 9 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram229_left : Option (Grid 12) := box12134_9_gram229_leftRows.map Grid.ofRows
private theorem box12134_9_gram229_left_eq : splitChild? row12134Orientation.signs box12134_9_gram229_run32 0 0 3 9 (138420428953118) false = box12134_9_gram229_left := by decide +kernel

private def box12134_9_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram229_run32 0 0 3 9 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram229_right : Option (Grid 12) := box12134_9_gram229_rightRows.map Grid.ofRows
private theorem box12134_9_gram229_right_eq : splitChild? row12134Orientation.signs box12134_9_gram229_run32 0 0 3 9 (138420428953118) true = box12134_9_gram229_right := by decide +kernel

private def box12134_9_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram229_left.bind (run row12134Orientation.signs 15 0xa095958090a4a08140314391a085917497a5a895958090a4a08150988193))).map Grid.toRows)
private def box12134_9_gram230_run0 : Option (Grid 12) := box12134_9_gram230_run0Rows.map Grid.ofRows
private theorem box12134_9_gram230_run0_eq : (box12134_9_gram229_left.bind (run row12134Orientation.signs 15 0xa095958090a4a08140314391a085917497a5a895958090a4a08150988193)) = box12134_9_gram230_run0 := by decide +kernel

private theorem box12134_9_gram230_run : box12134_9_gram229_left.bind (run row12134Orientation.signs 15 0xa095958090a4a08140314391a085917497a5a895958090a4a08150988193) = box12134_9_gram230_run0 :=
  box12134_9_gram230_run0_eq

def box12134_9_gram230 : Tree 12 := .close 15 0xa095958090a4a08140314391a085917497a5a895958090a4a08150988193
private theorem box12134_9_gram230_checked : box12134_9_gram230.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram229_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram230_run (by decide +kernel)

private def box12134_9_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram229_right.bind (run row12134Orientation.signs 32 0x90baa0b9b07690a56095b76590a4a094b05450a3a9839083807387a1a0817081874140319580a8509650a13054ba54b975a9b4a953a950a890a4a194a094a08484938193a093a9839083914343919731))).map Grid.toRows)
private def box12134_9_gram231_run0 : Option (Grid 12) := box12134_9_gram231_run0Rows.map Grid.ofRows
private theorem box12134_9_gram231_run0_eq : (box12134_9_gram229_right.bind (run row12134Orientation.signs 32 0x90baa0b9b07690a56095b76590a4a094b05450a3a9839083807387a1a0817081874140319580a8509650a13054ba54b975a9b4a953a950a890a4a194a094a08484938193a093a9839083914343919731)) = box12134_9_gram231_run0 := by decide +kernel

private def box12134_9_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram231_run0.bind (run row12134Orientation.signs 8 0x90baa0b9b07690a56095b76590a4a094))).map Grid.toRows)
private def box12134_9_gram231_run32 : Option (Grid 12) := box12134_9_gram231_run32Rows.map Grid.ofRows
private theorem box12134_9_gram231_run32_eq : (box12134_9_gram231_run0.bind (run row12134Orientation.signs 8 0x90baa0b9b07690a56095b76590a4a094)) = box12134_9_gram231_run32 := by decide +kernel

private theorem box12134_9_gram231_run : box12134_9_gram229_right.bind (run row12134Orientation.signs 40 0x90baa0b9b07690a56095b76590a4a094b05450a3a9839083807387a1a0817081874140319580a8509650a13054ba54b975a9b4a953a950a890a4a194a094a08484938193a093a9839083914343919731) = box12134_9_gram231_run32 :=
  run_from_eq row12134Orientation.signs 32 8 0x90baa0b9b07690a56095b76590a4a094b05450a3a9839083807387a1a0817081874140319580a8509650a13054ba54b975a9b4a953a950a890a4a194a094a08484938193a093a9839083914343919731 box12134_9_gram231_run0_eq (box12134_9_gram231_run32_eq)

def box12134_9_gram231 : Tree 12 := .close 40 0x90baa0b9b07690a56095b76590a4a094b05450a3a9839083807387a1a0817081874140319580a8509650a13054ba54b975a9b4a953a950a890a4a194a094a08484938193a093a9839083914343919731
private theorem box12134_9_gram231_checked : box12134_9_gram231.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram229_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram231_run (by decide +kernel)

def box12134_9_gram229 : Tree 12 := .split 37 0x90a44031431040314310a08140314310b0a4a0939041403143104031431040314310819343914031a194917443919731a085917487a3973197a5a895b4959174973195ba97a491a4a194 3 9 (138420428953118) box12134_9_gram230 box12134_9_gram231
private theorem box12134_9_gram229_checked : box12134_9_gram229.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram221_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram229_run box12134_9_gram229_left_eq box12134_9_gram229_right_eq box12134_9_gram230_checked box12134_9_gram231_checked

def box12134_9_gram221 : Tree 12 := .split 0 0x0 9 10 (161441033371359) box12134_9_gram222 box12134_9_gram229
private theorem box12134_9_gram221_checked : box12134_9_gram221.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram213_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram221_run box12134_9_gram221_left_eq box12134_9_gram221_right_eq box12134_9_gram222_checked box12134_9_gram229_checked

def box12134_9_gram213 : Tree 12 := .split 0 0x0 3 10 (-69358615698396) box12134_9_gram214 box12134_9_gram221
private theorem box12134_9_gram213_checked : box12134_9_gram213.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram212_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram213_run box12134_9_gram213_left_eq box12134_9_gram213_right_eq box12134_9_gram214_checked box12134_9_gram221_checked

private def box12134_9_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram212_right.bind (run row12134Orientation.signs 4 0x9031539881939183))).map Grid.toRows)
private def box12134_9_gram232_run0 : Option (Grid 12) := box12134_9_gram232_run0Rows.map Grid.ofRows
private theorem box12134_9_gram232_run0_eq : (box12134_9_gram212_right.bind (run row12134Orientation.signs 4 0x9031539881939183)) = box12134_9_gram232_run0 := by decide +kernel

private theorem box12134_9_gram232_run : box12134_9_gram212_right.bind (run row12134Orientation.signs 4 0x9031539881939183) = box12134_9_gram232_run0 :=
  box12134_9_gram232_run0_eq

private def box12134_9_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram232_run0 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box12134_9_gram232_left : Option (Grid 12) := box12134_9_gram232_leftRows.map Grid.ofRows
private theorem box12134_9_gram232_left_eq : splitChild? row12134Orientation.signs box12134_9_gram232_run0 0 0 3 10 (-69358615698396) false = box12134_9_gram232_left := by decide +kernel

private def box12134_9_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram232_run0 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box12134_9_gram232_right : Option (Grid 12) := box12134_9_gram232_rightRows.map Grid.ofRows
private theorem box12134_9_gram232_right_eq : splitChild? row12134Orientation.signs box12134_9_gram232_run0 0 0 3 10 (-69358615698396) true = box12134_9_gram232_right := by decide +kernel

private def box12134_9_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram232_left.bind (run row12134Orientation.signs 5 0xa0737081b3a787a3a983))).map Grid.toRows)
private def box12134_9_gram233_run0 : Option (Grid 12) := box12134_9_gram233_run0Rows.map Grid.ofRows
private theorem box12134_9_gram233_run0_eq : (box12134_9_gram232_left.bind (run row12134Orientation.signs 5 0xa0737081b3a787a3a983)) = box12134_9_gram233_run0 := by decide +kernel

private theorem box12134_9_gram233_run : box12134_9_gram232_left.bind (run row12134Orientation.signs 5 0xa0737081b3a787a3a983) = box12134_9_gram233_run0 :=
  box12134_9_gram233_run0_eq

private def box12134_9_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram233_run0 0 0 9 10 (151669121079625) false).map Grid.toRows)
private def box12134_9_gram233_left : Option (Grid 12) := box12134_9_gram233_leftRows.map Grid.ofRows
private theorem box12134_9_gram233_left_eq : splitChild? row12134Orientation.signs box12134_9_gram233_run0 0 0 9 10 (151669121079625) false = box12134_9_gram233_left := by decide +kernel

private def box12134_9_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram233_run0 0 0 9 10 (151669121079625) true).map Grid.toRows)
private def box12134_9_gram233_right : Option (Grid 12) := box12134_9_gram233_rightRows.map Grid.ofRows
private theorem box12134_9_gram233_right_eq : splitChild? row12134Orientation.signs box12134_9_gram233_run0 0 0 9 10 (151669121079625) true = box12134_9_gram233_right := by decide +kernel

private def box12134_9_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram233_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_9_gram234_run0 : Option (Grid 12) := box12134_9_gram234_run0Rows.map Grid.ofRows
private theorem box12134_9_gram234_run0_eq : (box12134_9_gram233_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_9_gram234_run0 := by decide +kernel

private theorem box12134_9_gram234_run : box12134_9_gram233_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_9_gram234_run0 :=
  box12134_9_gram234_run0_eq

private def box12134_9_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram234_run0 0 0 3 9 (184461637789600) false).map Grid.toRows)
private def box12134_9_gram234_left : Option (Grid 12) := box12134_9_gram234_leftRows.map Grid.ofRows
private theorem box12134_9_gram234_left_eq : splitChild? row12134Orientation.signs box12134_9_gram234_run0 0 0 3 9 (184461637789600) false = box12134_9_gram234_left := by decide +kernel

private def box12134_9_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram234_run0 0 0 3 9 (184461637789600) true).map Grid.toRows)
private def box12134_9_gram234_right : Option (Grid 12) := box12134_9_gram234_rightRows.map Grid.ofRows
private theorem box12134_9_gram234_right_eq : splitChild? row12134Orientation.signs box12134_9_gram234_run0 0 0 3 9 (184461637789600) true = box12134_9_gram234_right := by decide +kernel

private def box12134_9_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram234_left.bind (run row12134Orientation.signs 14 0xa09490a3a0939031403143ba4398a07370818471873187a3a8938193))).map Grid.toRows)
private def box12134_9_gram235_run0 : Option (Grid 12) := box12134_9_gram235_run0Rows.map Grid.ofRows
private theorem box12134_9_gram235_run0_eq : (box12134_9_gram234_left.bind (run row12134Orientation.signs 14 0xa09490a3a0939031403143ba4398a07370818471873187a3a8938193)) = box12134_9_gram235_run0 := by decide +kernel

private theorem box12134_9_gram235_run : box12134_9_gram234_left.bind (run row12134Orientation.signs 14 0xa09490a3a0939031403143ba4398a07370818471873187a3a8938193) = box12134_9_gram235_run0 :=
  box12134_9_gram235_run0_eq

def box12134_9_gram235 : Tree 12 := .close 14 0xa09490a3a0939031403143ba4398a07370818471873187a3a8938193
private theorem box12134_9_gram235_checked : box12134_9_gram235.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram234_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram235_run (by decide +kernel)

private def box12134_9_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram234_right.bind (run row12134Orientation.signs 16 0x431040a9439890a490a3a07340a1a08170818471a19487a3a8938193a0939183))).map Grid.toRows)
private def box12134_9_gram236_run0 : Option (Grid 12) := box12134_9_gram236_run0Rows.map Grid.ofRows
private theorem box12134_9_gram236_run0_eq : (box12134_9_gram234_right.bind (run row12134Orientation.signs 16 0x431040a9439890a490a3a07340a1a08170818471a19487a3a8938193a0939183)) = box12134_9_gram236_run0 := by decide +kernel

private theorem box12134_9_gram236_run : box12134_9_gram234_right.bind (run row12134Orientation.signs 16 0x431040a9439890a490a3a07340a1a08170818471a19487a3a8938193a0939183) = box12134_9_gram236_run0 :=
  box12134_9_gram236_run0_eq

def box12134_9_gram236 : Tree 12 := .close 16 0x431040a9439890a490a3a07340a1a08170818471a19487a3a8938193a0939183
private theorem box12134_9_gram236_checked : box12134_9_gram236.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram234_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram236_run (by decide +kernel)

def box12134_9_gram234 : Tree 12 := .split 1 0xb4a9 3 9 (184461637789600) box12134_9_gram235 box12134_9_gram236
private theorem box12134_9_gram234_checked : box12134_9_gram234.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram233_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram234_run box12134_9_gram234_left_eq box12134_9_gram234_right_eq box12134_9_gram235_checked box12134_9_gram236_checked

private def box12134_9_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram233_right.bind (run row12134Orientation.signs 11 0x30a1a081a83181a7a895a19487a395a391a3a893a093))).map Grid.toRows)
private def box12134_9_gram237_run0 : Option (Grid 12) := box12134_9_gram237_run0Rows.map Grid.ofRows
private theorem box12134_9_gram237_run0_eq : (box12134_9_gram233_right.bind (run row12134Orientation.signs 11 0x30a1a081a83181a7a895a19487a395a391a3a893a093)) = box12134_9_gram237_run0 := by decide +kernel

private theorem box12134_9_gram237_run : box12134_9_gram233_right.bind (run row12134Orientation.signs 11 0x30a1a081a83181a7a895a19487a395a391a3a893a093) = box12134_9_gram237_run0 :=
  box12134_9_gram237_run0_eq

def box12134_9_gram237 : Tree 12 := .close 11 0x30a1a081a83181a7a895a19487a395a391a3a893a093
private theorem box12134_9_gram237_checked : box12134_9_gram237.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram233_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram237_run (by decide +kernel)

def box12134_9_gram233 : Tree 12 := .split 5 0xa0737081b3a787a3a983 9 10 (151669121079625) box12134_9_gram234 box12134_9_gram237
private theorem box12134_9_gram233_checked : box12134_9_gram233.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram232_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram233_run box12134_9_gram233_left_eq box12134_9_gram233_right_eq box12134_9_gram234_checked box12134_9_gram237_checked

private def box12134_9_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram232_right.bind (run row12134Orientation.signs 1 0xa983))).map Grid.toRows)
private def box12134_9_gram238_run0 : Option (Grid 12) := box12134_9_gram238_run0Rows.map Grid.ofRows
private theorem box12134_9_gram238_run0_eq : (box12134_9_gram232_right.bind (run row12134Orientation.signs 1 0xa983)) = box12134_9_gram238_run0 := by decide +kernel

private theorem box12134_9_gram238_run : box12134_9_gram232_right.bind (run row12134Orientation.signs 1 0xa983) = box12134_9_gram238_run0 :=
  box12134_9_gram238_run0_eq

private def box12134_9_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram238_run0 0 0 9 10 (155780114728831) false).map Grid.toRows)
private def box12134_9_gram238_left : Option (Grid 12) := box12134_9_gram238_leftRows.map Grid.ofRows
private theorem box12134_9_gram238_left_eq : splitChild? row12134Orientation.signs box12134_9_gram238_run0 0 0 9 10 (155780114728831) false = box12134_9_gram238_left := by decide +kernel

private def box12134_9_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram238_run0 0 0 9 10 (155780114728831) true).map Grid.toRows)
private def box12134_9_gram238_right : Option (Grid 12) := box12134_9_gram238_rightRows.map Grid.ofRows
private theorem box12134_9_gram238_right_eq : splitChild? row12134Orientation.signs box12134_9_gram238_run0 0 0 9 10 (155780114728831) true = box12134_9_gram238_right := by decide +kernel

private theorem box12134_9_gram239_run : box12134_9_gram238_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram238_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram238_left

private def box12134_9_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram238_left 0 0 3 9 (184461637789600) false).map Grid.toRows)
private def box12134_9_gram239_left : Option (Grid 12) := box12134_9_gram239_leftRows.map Grid.ofRows
private theorem box12134_9_gram239_left_eq : splitChild? row12134Orientation.signs box12134_9_gram238_left 0 0 3 9 (184461637789600) false = box12134_9_gram239_left := by decide +kernel

private def box12134_9_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram238_left 0 0 3 9 (184461637789600) true).map Grid.toRows)
private def box12134_9_gram239_right : Option (Grid 12) := box12134_9_gram239_rightRows.map Grid.ofRows
private theorem box12134_9_gram239_right_eq : splitChild? row12134Orientation.signs box12134_9_gram238_left 0 0 3 9 (184461637789600) true = box12134_9_gram239_right := by decide +kernel

private def box12134_9_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram239_left.bind (run row12134Orientation.signs 2 0xa1949183))).map Grid.toRows)
private def box12134_9_gram240_run0 : Option (Grid 12) := box12134_9_gram240_run0Rows.map Grid.ofRows
private theorem box12134_9_gram240_run0_eq : (box12134_9_gram239_left.bind (run row12134Orientation.signs 2 0xa1949183)) = box12134_9_gram240_run0 := by decide +kernel

private theorem box12134_9_gram240_run : box12134_9_gram239_left.bind (run row12134Orientation.signs 2 0xa1949183) = box12134_9_gram240_run0 :=
  box12134_9_gram240_run0_eq

private def box12134_9_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram240_run0 0 0 3 10 (-46338011280155) false).map Grid.toRows)
private def box12134_9_gram240_left : Option (Grid 12) := box12134_9_gram240_leftRows.map Grid.ofRows
private theorem box12134_9_gram240_left_eq : splitChild? row12134Orientation.signs box12134_9_gram240_run0 0 0 3 10 (-46338011280155) false = box12134_9_gram240_left := by decide +kernel

private def box12134_9_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram240_run0 0 0 3 10 (-46338011280155) true).map Grid.toRows)
private def box12134_9_gram240_right : Option (Grid 12) := box12134_9_gram240_rightRows.map Grid.ofRows
private theorem box12134_9_gram240_right_eq : splitChild? row12134Orientation.signs box12134_9_gram240_run0 0 0 3 10 (-46338011280155) true = box12134_9_gram240_right := by decide +kernel

private def box12134_9_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram240_left.bind (run row12134Orientation.signs 14 0x30a1a031a1808193a093903191749783a0737081873187a381a3a893))).map Grid.toRows)
private def box12134_9_gram241_run0 : Option (Grid 12) := box12134_9_gram241_run0Rows.map Grid.ofRows
private theorem box12134_9_gram241_run0_eq : (box12134_9_gram240_left.bind (run row12134Orientation.signs 14 0x30a1a031a1808193a093903191749783a0737081873187a381a3a893)) = box12134_9_gram241_run0 := by decide +kernel

private theorem box12134_9_gram241_run : box12134_9_gram240_left.bind (run row12134Orientation.signs 14 0x30a1a031a1808193a093903191749783a0737081873187a381a3a893) = box12134_9_gram241_run0 :=
  box12134_9_gram241_run0_eq

def box12134_9_gram241 : Tree 12 := .close 14 0x30a1a031a1808193a093903191749783a0737081873187a381a3a893
private theorem box12134_9_gram241_checked : box12134_9_gram241.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram240_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram241_run (by decide +kernel)

private def box12134_9_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram240_right.bind (run row12134Orientation.signs 11 0xa320a210a031a0944031a093439190319174978387a3))).map Grid.toRows)
private def box12134_9_gram242_run0 : Option (Grid 12) := box12134_9_gram242_run0Rows.map Grid.ofRows
private theorem box12134_9_gram242_run0_eq : (box12134_9_gram240_right.bind (run row12134Orientation.signs 11 0xa320a210a031a0944031a093439190319174978387a3)) = box12134_9_gram242_run0 := by decide +kernel

private theorem box12134_9_gram242_run : box12134_9_gram240_right.bind (run row12134Orientation.signs 11 0xa320a210a031a0944031a093439190319174978387a3) = box12134_9_gram242_run0 :=
  box12134_9_gram242_run0_eq

def box12134_9_gram242 : Tree 12 := .close 11 0xa320a210a031a0944031a093439190319174978387a3
private theorem box12134_9_gram242_checked : box12134_9_gram242.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram240_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram242_run (by decide +kernel)

def box12134_9_gram240 : Tree 12 := .split 2 0xa1949183 3 10 (-46338011280155) box12134_9_gram241 box12134_9_gram242
private theorem box12134_9_gram240_checked : box12134_9_gram240.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram239_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram240_run box12134_9_gram240_left_eq box12134_9_gram240_right_eq box12134_9_gram241_checked box12134_9_gram242_checked

private def box12134_9_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram239_right.bind (run row12134Orientation.signs 13 0xa320a210a031a04140314310439884a140314398a19481939183))).map Grid.toRows)
private def box12134_9_gram243_run0 : Option (Grid 12) := box12134_9_gram243_run0Rows.map Grid.ofRows
private theorem box12134_9_gram243_run0_eq : (box12134_9_gram239_right.bind (run row12134Orientation.signs 13 0xa320a210a031a04140314310439884a140314398a19481939183)) = box12134_9_gram243_run0 := by decide +kernel

private theorem box12134_9_gram243_run : box12134_9_gram239_right.bind (run row12134Orientation.signs 13 0xa320a210a031a04140314310439884a140314398a19481939183) = box12134_9_gram243_run0 :=
  box12134_9_gram243_run0_eq

def box12134_9_gram243 : Tree 12 := .close 13 0xa320a210a031a04140314310439884a140314398a19481939183
private theorem box12134_9_gram243_checked : box12134_9_gram243.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram239_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram243_run (by decide +kernel)

def box12134_9_gram239 : Tree 12 := .split 0 0x0 3 9 (184461637789600) box12134_9_gram240 box12134_9_gram243
private theorem box12134_9_gram239_checked : box12134_9_gram239.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram238_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram239_run box12134_9_gram239_left_eq box12134_9_gram239_right_eq box12134_9_gram240_checked box12134_9_gram243_checked

private def box12134_9_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram238_right.bind (run row12134Orientation.signs 22 0xa32032102197729591749783758387a1a081a041403197a5a895a19481a3439195baa8b953a991a4a19492a3))).map Grid.toRows)
private def box12134_9_gram244_run0 : Option (Grid 12) := box12134_9_gram244_run0Rows.map Grid.ofRows
private theorem box12134_9_gram244_run0_eq : (box12134_9_gram238_right.bind (run row12134Orientation.signs 22 0xa32032102197729591749783758387a1a081a041403197a5a895a19481a3439195baa8b953a991a4a19492a3)) = box12134_9_gram244_run0 := by decide +kernel

private theorem box12134_9_gram244_run : box12134_9_gram238_right.bind (run row12134Orientation.signs 22 0xa32032102197729591749783758387a1a081a041403197a5a895a19481a3439195baa8b953a991a4a19492a3) = box12134_9_gram244_run0 :=
  box12134_9_gram244_run0_eq

def box12134_9_gram244 : Tree 12 := .close 22 0xa32032102197729591749783758387a1a081a041403197a5a895a19481a3439195baa8b953a991a4a19492a3
private theorem box12134_9_gram244_checked : box12134_9_gram244.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram238_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram244_run (by decide +kernel)

def box12134_9_gram238 : Tree 12 := .split 1 0xa983 9 10 (155780114728831) box12134_9_gram239 box12134_9_gram244
private theorem box12134_9_gram238_checked : box12134_9_gram238.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram232_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram238_run box12134_9_gram238_left_eq box12134_9_gram238_right_eq box12134_9_gram239_checked box12134_9_gram244_checked

def box12134_9_gram232 : Tree 12 := .split 4 0x9031539881939183 3 10 (-69358615698396) box12134_9_gram233 box12134_9_gram238
private theorem box12134_9_gram232_checked : box12134_9_gram232.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram212_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram232_run box12134_9_gram232_left_eq box12134_9_gram232_right_eq box12134_9_gram233_checked box12134_9_gram238_checked

def box12134_9_gram212 : Tree 12 := .split 2 0x91a4a894 3 9 (161441033371359) box12134_9_gram213 box12134_9_gram232
theorem box12134_9_gram212_checked : box12134_9_gram212.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram142_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram212_run box12134_9_gram212_left_eq box12134_9_gram212_right_eq box12134_9_gram213_checked box12134_9_gram232_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

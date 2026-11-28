module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.Bounds

/-! # Gram checks for row 12134 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_8_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram144_right.bind (run row12134Orientation.signs 2 0x95ba91a4))).map Grid.toRows)
private def box12134_8_gram212_run0 : Option (Grid 12) := box12134_8_gram212_run0Rows.map Grid.ofRows
private theorem box12134_8_gram212_run0_eq : (box12134_8_gram144_right.bind (run row12134Orientation.signs 2 0x95ba91a4)) = box12134_8_gram212_run0 := by decide +kernel

private theorem box12134_8_gram212_run : box12134_8_gram144_right.bind (run row12134Orientation.signs 2 0x95ba91a4) = box12134_8_gram212_run0 :=
  box12134_8_gram212_run0_eq

private def box12134_8_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram212_run0 0 0 3 9 (160892363325204) false).map Grid.toRows)
private def box12134_8_gram212_left : Option (Grid 12) := box12134_8_gram212_leftRows.map Grid.ofRows
private theorem box12134_8_gram212_left_eq : splitChild? row12134Orientation.signs box12134_8_gram212_run0 0 0 3 9 (160892363325204) false = box12134_8_gram212_left := by decide +kernel

private def box12134_8_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram212_run0 0 0 3 9 (160892363325204) true).map Grid.toRows)
private def box12134_8_gram212_right : Option (Grid 12) := box12134_8_gram212_rightRows.map Grid.ofRows
private theorem box12134_8_gram212_right_eq : splitChild? row12134Orientation.signs box12134_8_gram212_run0 0 0 3 9 (160892363325204) true = box12134_8_gram212_right := by decide +kernel

private def box12134_8_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram212_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_8_gram213_run0 : Option (Grid 12) := box12134_8_gram213_run0Rows.map Grid.ofRows
private theorem box12134_8_gram213_run0_eq : (box12134_8_gram212_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_8_gram213_run0 := by decide +kernel

private theorem box12134_8_gram213_run : box12134_8_gram212_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_8_gram213_run0 :=
  box12134_8_gram213_run0_eq

private def box12134_8_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram213_run0 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box12134_8_gram213_left : Option (Grid 12) := box12134_8_gram213_leftRows.map Grid.ofRows
private theorem box12134_8_gram213_left_eq : splitChild? row12134Orientation.signs box12134_8_gram213_run0 0 0 3 10 (-68451477373796) false = box12134_8_gram213_left := by decide +kernel

private def box12134_8_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram213_run0 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box12134_8_gram213_right : Option (Grid 12) := box12134_8_gram213_rightRows.map Grid.ofRows
private theorem box12134_8_gram213_right_eq : splitChild? row12134Orientation.signs box12134_8_gram213_run0 0 0 3 10 (-68451477373796) true = box12134_8_gram213_right := by decide +kernel

private def box12134_8_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram213_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_8_gram214_run0 : Option (Grid 12) := box12134_8_gram214_run0Rows.map Grid.ofRows
private theorem box12134_8_gram214_run0_eq : (box12134_8_gram213_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_8_gram214_run0 := by decide +kernel

private theorem box12134_8_gram214_run : box12134_8_gram213_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_8_gram214_run0 :=
  box12134_8_gram214_run0_eq

private def box12134_8_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram214_run0 0 0 9 10 (160892363325204) false).map Grid.toRows)
private def box12134_8_gram214_left : Option (Grid 12) := box12134_8_gram214_leftRows.map Grid.ofRows
private theorem box12134_8_gram214_left_eq : splitChild? row12134Orientation.signs box12134_8_gram214_run0 0 0 9 10 (160892363325204) false = box12134_8_gram214_left := by decide +kernel

private def box12134_8_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram214_run0 0 0 9 10 (160892363325204) true).map Grid.toRows)
private def box12134_8_gram214_right : Option (Grid 12) := box12134_8_gram214_rightRows.map Grid.ofRows
private theorem box12134_8_gram214_right_eq : splitChild? row12134Orientation.signs box12134_8_gram214_run0 0 0 9 10 (160892363325204) true = box12134_8_gram214_right := by decide +kernel

private def box12134_8_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram214_left.bind (run row12134Orientation.signs 2 0x43bab4a9))).map Grid.toRows)
private def box12134_8_gram215_run0 : Option (Grid 12) := box12134_8_gram215_run0Rows.map Grid.ofRows
private theorem box12134_8_gram215_run0_eq : (box12134_8_gram214_left.bind (run row12134Orientation.signs 2 0x43bab4a9)) = box12134_8_gram215_run0 := by decide +kernel

private theorem box12134_8_gram215_run : box12134_8_gram214_left.bind (run row12134Orientation.signs 2 0x43bab4a9) = box12134_8_gram215_run0 :=
  box12134_8_gram215_run0_eq

private def box12134_8_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram215_run0 0 0 3 9 (137782141837352) false).map Grid.toRows)
private def box12134_8_gram215_left : Option (Grid 12) := box12134_8_gram215_leftRows.map Grid.ofRows
private theorem box12134_8_gram215_left_eq : splitChild? row12134Orientation.signs box12134_8_gram215_run0 0 0 3 9 (137782141837352) false = box12134_8_gram215_left := by decide +kernel

private def box12134_8_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram215_run0 0 0 3 9 (137782141837352) true).map Grid.toRows)
private def box12134_8_gram215_right : Option (Grid 12) := box12134_8_gram215_rightRows.map Grid.ofRows
private theorem box12134_8_gram215_right_eq : splitChild? row12134Orientation.signs box12134_8_gram215_run0 0 0 3 9 (137782141837352) true = box12134_8_gram215_right := by decide +kernel

private def box12134_8_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram215_left.bind (run row12134Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box12134_8_gram216_run0 : Option (Grid 12) := box12134_8_gram216_run0Rows.map Grid.ofRows
private theorem box12134_8_gram216_run0_eq : (box12134_8_gram215_left.bind (run row12134Orientation.signs 2 0x81939031)) = box12134_8_gram216_run0 := by decide +kernel

private theorem box12134_8_gram216_run : box12134_8_gram215_left.bind (run row12134Orientation.signs 2 0x81939031) = box12134_8_gram216_run0 :=
  box12134_8_gram216_run0_eq

private def box12134_8_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram216_run0 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box12134_8_gram216_left : Option (Grid 12) := box12134_8_gram216_leftRows.map Grid.ofRows
private theorem box12134_8_gram216_left_eq : splitChild? row12134Orientation.signs box12134_8_gram216_run0 0 0 3 10 (-91561698861648) false = box12134_8_gram216_left := by decide +kernel

private def box12134_8_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram216_run0 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box12134_8_gram216_right : Option (Grid 12) := box12134_8_gram216_rightRows.map Grid.ofRows
private theorem box12134_8_gram216_right_eq : splitChild? row12134Orientation.signs box12134_8_gram216_run0 0 0 3 10 (-91561698861648) true = box12134_8_gram216_right := by decide +kernel

private def box12134_8_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram216_left.bind (run row12134Orientation.signs 13 0xa83181a0a810a894a19491838173a0737081847187a3a893a093))).map Grid.toRows)
private def box12134_8_gram217_run0 : Option (Grid 12) := box12134_8_gram217_run0Rows.map Grid.ofRows
private theorem box12134_8_gram217_run0_eq : (box12134_8_gram216_left.bind (run row12134Orientation.signs 13 0xa83181a0a810a894a19491838173a0737081847187a3a893a093)) = box12134_8_gram217_run0 := by decide +kernel

private theorem box12134_8_gram217_run : box12134_8_gram216_left.bind (run row12134Orientation.signs 13 0xa83181a0a810a894a19491838173a0737081847187a3a893a093) = box12134_8_gram217_run0 :=
  box12134_8_gram217_run0_eq

def box12134_8_gram217 : Tree 12 := .close 13 0xa83181a0a810a894a19491838173a0737081847187a3a893a093
private theorem box12134_8_gram217_checked : box12134_8_gram217.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram216_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram217_run (by decide +kernel)

private def box12134_8_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram216_right.bind (run row12134Orientation.signs 16 0xa081a041a031403143104398a19491838173a07370818471403143a987a3a893))).map Grid.toRows)
private def box12134_8_gram218_run0 : Option (Grid 12) := box12134_8_gram218_run0Rows.map Grid.ofRows
private theorem box12134_8_gram218_run0_eq : (box12134_8_gram216_right.bind (run row12134Orientation.signs 16 0xa081a041a031403143104398a19491838173a07370818471403143a987a3a893)) = box12134_8_gram218_run0 := by decide +kernel

private theorem box12134_8_gram218_run : box12134_8_gram216_right.bind (run row12134Orientation.signs 16 0xa081a041a031403143104398a19491838173a07370818471403143a987a3a893) = box12134_8_gram218_run0 :=
  box12134_8_gram218_run0_eq

def box12134_8_gram218 : Tree 12 := .close 16 0xa081a041a031403143104398a19491838173a07370818471403143a987a3a893
private theorem box12134_8_gram218_checked : box12134_8_gram218.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram216_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram218_run (by decide +kernel)

def box12134_8_gram216 : Tree 12 := .split 2 0x81939031 3 10 (-91561698861648) box12134_8_gram217 box12134_8_gram218
private theorem box12134_8_gram216_checked : box12134_8_gram216.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram215_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram216_run box12134_8_gram216_left_eq box12134_8_gram216_right_eq box12134_8_gram217_checked box12134_8_gram218_checked

private def box12134_8_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram215_right.bind (run row12134Orientation.signs 32 0x30a1a390a13090a4a194a09490a391838173a073708140314310439887a384714031a890431090a487a34031a890439890a3a093a073708184718731903187a3a89381939183))).map Grid.toRows)
private def box12134_8_gram219_run0 : Option (Grid 12) := box12134_8_gram219_run0Rows.map Grid.ofRows
private theorem box12134_8_gram219_run0_eq : (box12134_8_gram215_right.bind (run row12134Orientation.signs 32 0x30a1a390a13090a4a194a09490a391838173a073708140314310439887a384714031a890431090a487a34031a890439890a3a093a073708184718731903187a3a89381939183)) = box12134_8_gram219_run0 := by decide +kernel

private def box12134_8_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram219_run0.bind (run row12134Orientation.signs 3 0x30a1a390a130))).map Grid.toRows)
private def box12134_8_gram219_run32 : Option (Grid 12) := box12134_8_gram219_run32Rows.map Grid.ofRows
private theorem box12134_8_gram219_run32_eq : (box12134_8_gram219_run0.bind (run row12134Orientation.signs 3 0x30a1a390a130)) = box12134_8_gram219_run32 := by decide +kernel

private theorem box12134_8_gram219_run : box12134_8_gram215_right.bind (run row12134Orientation.signs 35 0x30a1a390a13090a4a194a09490a391838173a073708140314310439887a384714031a890431090a487a34031a890439890a3a093a073708184718731903187a3a89381939183) = box12134_8_gram219_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0x30a1a390a13090a4a194a09490a391838173a073708140314310439887a384714031a890431090a487a34031a890439890a3a093a073708184718731903187a3a89381939183 box12134_8_gram219_run0_eq (box12134_8_gram219_run32_eq)

def box12134_8_gram219 : Tree 12 := .close 35 0x30a1a390a13090a4a194a09490a391838173a073708140314310439887a384714031a890431090a487a34031a890439890a3a093a073708184718731903187a3a89381939183
private theorem box12134_8_gram219_checked : box12134_8_gram219.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram215_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram219_run (by decide +kernel)

def box12134_8_gram215 : Tree 12 := .split 2 0x43bab4a9 3 9 (137782141837352) box12134_8_gram216 box12134_8_gram219
private theorem box12134_8_gram215_checked : box12134_8_gram215.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram214_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram215_run box12134_8_gram215_left_eq box12134_8_gram215_right_eq box12134_8_gram216_checked box12134_8_gram219_checked

private def box12134_8_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram214_right.bind (run row12134Orientation.signs 17 0x319881a7a895a194917487a3819391838173973195baa8b997a891a4a19487a3a893))).map Grid.toRows)
private def box12134_8_gram220_run0 : Option (Grid 12) := box12134_8_gram220_run0Rows.map Grid.ofRows
private theorem box12134_8_gram220_run0_eq : (box12134_8_gram214_right.bind (run row12134Orientation.signs 17 0x319881a7a895a194917487a3819391838173973195baa8b997a891a4a19487a3a893)) = box12134_8_gram220_run0 := by decide +kernel

private theorem box12134_8_gram220_run : box12134_8_gram214_right.bind (run row12134Orientation.signs 17 0x319881a7a895a194917487a3819391838173973195baa8b997a891a4a19487a3a893) = box12134_8_gram220_run0 :=
  box12134_8_gram220_run0_eq

def box12134_8_gram220 : Tree 12 := .close 17 0x319881a7a895a194917487a3819391838173973195baa8b997a891a4a19487a3a893
private theorem box12134_8_gram220_checked : box12134_8_gram220.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram214_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram220_run (by decide +kernel)

def box12134_8_gram214 : Tree 12 := .split 1 0xb3a7 9 10 (160892363325204) box12134_8_gram215 box12134_8_gram220
private theorem box12134_8_gram214_checked : box12134_8_gram214.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram213_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram214_run box12134_8_gram214_left_eq box12134_8_gram214_right_eq box12134_8_gram215_checked box12134_8_gram220_checked

private theorem box12134_8_gram221_run : box12134_8_gram213_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram213_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram213_right

private def box12134_8_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram213_right 0 0 9 10 (160892363325204) false).map Grid.toRows)
private def box12134_8_gram221_left : Option (Grid 12) := box12134_8_gram221_leftRows.map Grid.ofRows
private theorem box12134_8_gram221_left_eq : splitChild? row12134Orientation.signs box12134_8_gram213_right 0 0 9 10 (160892363325204) false = box12134_8_gram221_left := by decide +kernel

private def box12134_8_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram213_right 0 0 9 10 (160892363325204) true).map Grid.toRows)
private def box12134_8_gram221_right : Option (Grid 12) := box12134_8_gram221_rightRows.map Grid.ofRows
private theorem box12134_8_gram221_right_eq : splitChild? row12134Orientation.signs box12134_8_gram213_right 0 0 9 10 (160892363325204) true = box12134_8_gram221_right := by decide +kernel

private theorem box12134_8_gram222_run : box12134_8_gram221_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram221_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram221_left

private def box12134_8_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram221_left 0 0 3 9 (137782141837352) false).map Grid.toRows)
private def box12134_8_gram222_left : Option (Grid 12) := box12134_8_gram222_leftRows.map Grid.ofRows
private theorem box12134_8_gram222_left_eq : splitChild? row12134Orientation.signs box12134_8_gram221_left 0 0 3 9 (137782141837352) false = box12134_8_gram222_left := by decide +kernel

private def box12134_8_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram221_left 0 0 3 9 (137782141837352) true).map Grid.toRows)
private def box12134_8_gram222_right : Option (Grid 12) := box12134_8_gram222_rightRows.map Grid.ofRows
private theorem box12134_8_gram222_right_eq : splitChild? row12134Orientation.signs box12134_8_gram221_left 0 0 3 9 (137782141837352) true = box12134_8_gram222_right := by decide +kernel

private def box12134_8_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram222_left.bind (run row12134Orientation.signs 22 0xa93090a4a09490a3a07390a4a394708487a3a8938493a093a073431090a4a3944031431040314310403143a9))).map Grid.toRows)
private def box12134_8_gram223_run0 : Option (Grid 12) := box12134_8_gram223_run0Rows.map Grid.ofRows
private theorem box12134_8_gram223_run0_eq : (box12134_8_gram222_left.bind (run row12134Orientation.signs 22 0xa93090a4a09490a3a07390a4a394708487a3a8938493a093a073431090a4a3944031431040314310403143a9)) = box12134_8_gram223_run0 := by decide +kernel

private theorem box12134_8_gram223_run : box12134_8_gram222_left.bind (run row12134Orientation.signs 22 0xa93090a4a09490a3a07390a4a394708487a3a8938493a093a073431090a4a3944031431040314310403143a9) = box12134_8_gram223_run0 :=
  box12134_8_gram223_run0_eq

def box12134_8_gram223 : Tree 12 := .close 22 0xa93090a4a09490a3a07390a4a394708487a3a8938493a093a073431090a4a3944031431040314310403143a9
private theorem box12134_8_gram223_checked : box12134_8_gram223.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram222_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram223_run (by decide +kernel)

private def box12134_8_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram222_right.bind (run row12134Orientation.signs 2 0x81939083))).map Grid.toRows)
private def box12134_8_gram224_run0 : Option (Grid 12) := box12134_8_gram224_run0Rows.map Grid.ofRows
private theorem box12134_8_gram224_run0_eq : (box12134_8_gram222_right.bind (run row12134Orientation.signs 2 0x81939083)) = box12134_8_gram224_run0 := by decide +kernel

private theorem box12134_8_gram224_run : box12134_8_gram222_right.bind (run row12134Orientation.signs 2 0x81939083) = box12134_8_gram224_run0 :=
  box12134_8_gram224_run0_eq

private def box12134_8_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram224_run0 0 0 3 10 (-45341255885944) false).map Grid.toRows)
private def box12134_8_gram224_left : Option (Grid 12) := box12134_8_gram224_leftRows.map Grid.ofRows
private theorem box12134_8_gram224_left_eq : splitChild? row12134Orientation.signs box12134_8_gram224_run0 0 0 3 10 (-45341255885944) false = box12134_8_gram224_left := by decide +kernel

private def box12134_8_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram224_run0 0 0 3 10 (-45341255885944) true).map Grid.toRows)
private def box12134_8_gram224_right : Option (Grid 12) := box12134_8_gram224_rightRows.map Grid.ofRows
private theorem box12134_8_gram224_right_eq : splitChild? row12134Orientation.signs box12134_8_gram224_run0 0 0 3 10 (-45341255885944) true = box12134_8_gram224_right := by decide +kernel

private def box12134_8_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram224_left.bind (run row12134Orientation.signs 5 0x9783a073708187a3a893))).map Grid.toRows)
private def box12134_8_gram225_run0 : Option (Grid 12) := box12134_8_gram225_run0Rows.map Grid.ofRows
private theorem box12134_8_gram225_run0_eq : (box12134_8_gram224_left.bind (run row12134Orientation.signs 5 0x9783a073708187a3a893)) = box12134_8_gram225_run0 := by decide +kernel

private theorem box12134_8_gram225_run : box12134_8_gram224_left.bind (run row12134Orientation.signs 5 0x9783a073708187a3a893) = box12134_8_gram225_run0 :=
  box12134_8_gram225_run0_eq

private def box12134_8_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram225_run0 0 0 9 10 (137782141837352) false).map Grid.toRows)
private def box12134_8_gram225_left : Option (Grid 12) := box12134_8_gram225_leftRows.map Grid.ofRows
private theorem box12134_8_gram225_left_eq : splitChild? row12134Orientation.signs box12134_8_gram225_run0 0 0 9 10 (137782141837352) false = box12134_8_gram225_left := by decide +kernel

private def box12134_8_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram225_run0 0 0 9 10 (137782141837352) true).map Grid.toRows)
private def box12134_8_gram225_right : Option (Grid 12) := box12134_8_gram225_rightRows.map Grid.ofRows
private theorem box12134_8_gram225_right_eq : splitChild? row12134Orientation.signs box12134_8_gram225_run0 0 0 9 10 (137782141837352) true = box12134_8_gram225_right := by decide +kernel

private def box12134_8_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram225_left.bind (run row12134Orientation.signs 11 0x431040a990a4a094a0939031403143a9917497a390a3))).map Grid.toRows)
private def box12134_8_gram226_run0 : Option (Grid 12) := box12134_8_gram226_run0Rows.map Grid.ofRows
private theorem box12134_8_gram226_run0_eq : (box12134_8_gram225_left.bind (run row12134Orientation.signs 11 0x431040a990a4a094a0939031403143a9917497a390a3)) = box12134_8_gram226_run0 := by decide +kernel

private theorem box12134_8_gram226_run : box12134_8_gram225_left.bind (run row12134Orientation.signs 11 0x431040a990a4a094a0939031403143a9917497a390a3) = box12134_8_gram226_run0 :=
  box12134_8_gram226_run0_eq

def box12134_8_gram226 : Tree 12 := .close 11 0x431040a990a4a094a0939031403143a9917497a390a3
private theorem box12134_8_gram226_checked : box12134_8_gram226.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram225_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram226_run (by decide +kernel)

private def box12134_8_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram225_right.bind (run row12134Orientation.signs 10 0xa09490a3a093a07370819031403143a987a3a893))).map Grid.toRows)
private def box12134_8_gram227_run0 : Option (Grid 12) := box12134_8_gram227_run0Rows.map Grid.ofRows
private theorem box12134_8_gram227_run0_eq : (box12134_8_gram225_right.bind (run row12134Orientation.signs 10 0xa09490a3a093a07370819031403143a987a3a893)) = box12134_8_gram227_run0 := by decide +kernel

private theorem box12134_8_gram227_run : box12134_8_gram225_right.bind (run row12134Orientation.signs 10 0xa09490a3a093a07370819031403143a987a3a893) = box12134_8_gram227_run0 :=
  box12134_8_gram227_run0_eq

def box12134_8_gram227 : Tree 12 := .close 10 0xa09490a3a093a07370819031403143a987a3a893
private theorem box12134_8_gram227_checked : box12134_8_gram227.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram225_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram227_run (by decide +kernel)

def box12134_8_gram225 : Tree 12 := .split 5 0x9783a073708187a3a893 9 10 (137782141837352) box12134_8_gram226 box12134_8_gram227
private theorem box12134_8_gram225_checked : box12134_8_gram225.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram224_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram225_run box12134_8_gram225_left_eq box12134_8_gram225_right_eq box12134_8_gram226_checked box12134_8_gram227_checked

private def box12134_8_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram224_right.bind (run row12134Orientation.signs 16 0xa073a04370814310a394a09440314310a0939041403143a943919174978387a3))).map Grid.toRows)
private def box12134_8_gram228_run0 : Option (Grid 12) := box12134_8_gram228_run0Rows.map Grid.ofRows
private theorem box12134_8_gram228_run0_eq : (box12134_8_gram224_right.bind (run row12134Orientation.signs 16 0xa073a04370814310a394a09440314310a0939041403143a943919174978387a3)) = box12134_8_gram228_run0 := by decide +kernel

private theorem box12134_8_gram228_run : box12134_8_gram224_right.bind (run row12134Orientation.signs 16 0xa073a04370814310a394a09440314310a0939041403143a943919174978387a3) = box12134_8_gram228_run0 :=
  box12134_8_gram228_run0_eq

def box12134_8_gram228 : Tree 12 := .close 16 0xa073a04370814310a394a09440314310a0939041403143a943919174978387a3
private theorem box12134_8_gram228_checked : box12134_8_gram228.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram224_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram228_run (by decide +kernel)

def box12134_8_gram224 : Tree 12 := .split 2 0x81939083 3 10 (-45341255885944) box12134_8_gram225 box12134_8_gram228
private theorem box12134_8_gram224_checked : box12134_8_gram224.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram222_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram224_run box12134_8_gram224_left_eq box12134_8_gram224_right_eq box12134_8_gram225_checked box12134_8_gram228_checked

def box12134_8_gram222 : Tree 12 := .split 0 0x0 3 9 (137782141837352) box12134_8_gram223 box12134_8_gram224
private theorem box12134_8_gram222_checked : box12134_8_gram222.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram221_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram222_run box12134_8_gram222_left_eq box12134_8_gram222_right_eq box12134_8_gram223_checked box12134_8_gram224_checked

private def box12134_8_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram221_right.bind (run row12134Orientation.signs 20 0x40314310403143104031431043914031917443919731a085917487a397a5a895973195ba91a4a194))).map Grid.toRows)
private def box12134_8_gram229_run0 : Option (Grid 12) := box12134_8_gram229_run0Rows.map Grid.ofRows
private theorem box12134_8_gram229_run0_eq : (box12134_8_gram221_right.bind (run row12134Orientation.signs 20 0x40314310403143104031431043914031917443919731a085917487a397a5a895973195ba91a4a194)) = box12134_8_gram229_run0 := by decide +kernel

private theorem box12134_8_gram229_run : box12134_8_gram221_right.bind (run row12134Orientation.signs 20 0x40314310403143104031431043914031917443919731a085917487a397a5a895973195ba91a4a194) = box12134_8_gram229_run0 :=
  box12134_8_gram229_run0_eq

private def box12134_8_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram229_run0 0 0 3 9 (137782141837352) false).map Grid.toRows)
private def box12134_8_gram229_left : Option (Grid 12) := box12134_8_gram229_leftRows.map Grid.ofRows
private theorem box12134_8_gram229_left_eq : splitChild? row12134Orientation.signs box12134_8_gram229_run0 0 0 3 9 (137782141837352) false = box12134_8_gram229_left := by decide +kernel

private def box12134_8_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram229_run0 0 0 3 9 (137782141837352) true).map Grid.toRows)
private def box12134_8_gram229_right : Option (Grid 12) := box12134_8_gram229_rightRows.map Grid.ofRows
private theorem box12134_8_gram229_right_eq : splitChild? row12134Orientation.signs box12134_8_gram229_run0 0 0 3 9 (137782141837352) true = box12134_8_gram229_right := by decide +kernel

private def box12134_8_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram229_left.bind (run row12134Orientation.signs 19 0x403143108193439191744031431097a54031958043919031917497a5958043105098a0939031))).map Grid.toRows)
private def box12134_8_gram230_run0 : Option (Grid 12) := box12134_8_gram230_run0Rows.map Grid.ofRows
private theorem box12134_8_gram230_run0_eq : (box12134_8_gram229_left.bind (run row12134Orientation.signs 19 0x403143108193439191744031431097a54031958043919031917497a5958043105098a0939031)) = box12134_8_gram230_run0 := by decide +kernel

private theorem box12134_8_gram230_run : box12134_8_gram229_left.bind (run row12134Orientation.signs 19 0x403143108193439191744031431097a54031958043919031917497a5958043105098a0939031) = box12134_8_gram230_run0 :=
  box12134_8_gram230_run0_eq

private def box12134_8_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram230_run0 0 0 3 10 (-45341255885944) false).map Grid.toRows)
private def box12134_8_gram230_left : Option (Grid 12) := box12134_8_gram230_leftRows.map Grid.ofRows
private theorem box12134_8_gram230_left_eq : splitChild? row12134Orientation.signs box12134_8_gram230_run0 0 0 3 10 (-45341255885944) false = box12134_8_gram230_left := by decide +kernel

private def box12134_8_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram230_run0 0 0 3 10 (-45341255885944) true).map Grid.toRows)
private def box12134_8_gram230_right : Option (Grid 12) := box12134_8_gram230_rightRows.map Grid.ofRows
private theorem box12134_8_gram230_right_eq : splitChild? row12134Orientation.signs box12134_8_gram230_run0 0 0 3 10 (-45341255885944) true = box12134_8_gram230_right := by decide +kernel

private def box12134_8_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram230_left.bind (run row12134Orientation.signs 5 0xa09490a3a983a0737081))).map Grid.toRows)
private def box12134_8_gram231_run0 : Option (Grid 12) := box12134_8_gram231_run0Rows.map Grid.ofRows
private theorem box12134_8_gram231_run0_eq : (box12134_8_gram230_left.bind (run row12134Orientation.signs 5 0xa09490a3a983a0737081)) = box12134_8_gram231_run0 := by decide +kernel

private theorem box12134_8_gram231_run : box12134_8_gram230_left.bind (run row12134Orientation.signs 5 0xa09490a3a983a0737081) = box12134_8_gram231_run0 :=
  box12134_8_gram231_run0_eq

def box12134_8_gram231 : Tree 12 := .close 5 0xa09490a3a983a0737081
private theorem box12134_8_gram231_checked : box12134_8_gram231.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram230_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram231_run (by decide +kernel)

private def box12134_8_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram230_right.bind (run row12134Orientation.signs 16 0x90baa0b9b0a9b0a490a4a09490a390414031431043a9a085a893a98340314310))).map Grid.toRows)
private def box12134_8_gram232_run0 : Option (Grid 12) := box12134_8_gram232_run0Rows.map Grid.ofRows
private theorem box12134_8_gram232_run0_eq : (box12134_8_gram230_right.bind (run row12134Orientation.signs 16 0x90baa0b9b0a9b0a490a4a09490a390414031431043a9a085a893a98340314310)) = box12134_8_gram232_run0 := by decide +kernel

private theorem box12134_8_gram232_run : box12134_8_gram230_right.bind (run row12134Orientation.signs 16 0x90baa0b9b0a9b0a490a4a09490a390414031431043a9a085a893a98340314310) = box12134_8_gram232_run0 :=
  box12134_8_gram232_run0_eq

def box12134_8_gram232 : Tree 12 := .close 16 0x90baa0b9b0a9b0a490a4a09490a390414031431043a9a085a893a98340314310
private theorem box12134_8_gram232_checked : box12134_8_gram232.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram230_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram232_run (by decide +kernel)

def box12134_8_gram230 : Tree 12 := .split 19 0x403143108193439191744031431097a54031958043919031917497a5958043105098a0939031 3 10 (-45341255885944) box12134_8_gram231 box12134_8_gram232
private theorem box12134_8_gram230_checked : box12134_8_gram230.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram229_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram230_run box12134_8_gram230_left_eq box12134_8_gram230_right_eq box12134_8_gram231_checked box12134_8_gram232_checked

private def box12134_8_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram229_right.bind (run row12134Orientation.signs 26 0xa09490a3a983a07370814031a850a3204310a21090a4a0944391a0819041403143108193a093a983918390834391904140314310))).map Grid.toRows)
private def box12134_8_gram233_run0 : Option (Grid 12) := box12134_8_gram233_run0Rows.map Grid.ofRows
private theorem box12134_8_gram233_run0_eq : (box12134_8_gram229_right.bind (run row12134Orientation.signs 26 0xa09490a3a983a07370814031a850a3204310a21090a4a0944391a0819041403143108193a093a983918390834391904140314310)) = box12134_8_gram233_run0 := by decide +kernel

private theorem box12134_8_gram233_run : box12134_8_gram229_right.bind (run row12134Orientation.signs 26 0xa09490a3a983a07370814031a850a3204310a21090a4a0944391a0819041403143108193a093a983918390834391904140314310) = box12134_8_gram233_run0 :=
  box12134_8_gram233_run0_eq

def box12134_8_gram233 : Tree 12 := .close 26 0xa09490a3a983a07370814031a850a3204310a21090a4a0944391a0819041403143108193a093a983918390834391904140314310
private theorem box12134_8_gram233_checked : box12134_8_gram233.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram229_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram233_run (by decide +kernel)

def box12134_8_gram229 : Tree 12 := .split 20 0x40314310403143104031431043914031917443919731a085917487a397a5a895973195ba91a4a194 3 9 (137782141837352) box12134_8_gram230 box12134_8_gram233
private theorem box12134_8_gram229_checked : box12134_8_gram229.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram221_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram229_run box12134_8_gram229_left_eq box12134_8_gram229_right_eq box12134_8_gram230_checked box12134_8_gram233_checked

def box12134_8_gram221 : Tree 12 := .split 0 0x0 9 10 (160892363325204) box12134_8_gram222 box12134_8_gram229
private theorem box12134_8_gram221_checked : box12134_8_gram221.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram213_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram221_run box12134_8_gram221_left_eq box12134_8_gram221_right_eq box12134_8_gram222_checked box12134_8_gram229_checked

def box12134_8_gram213 : Tree 12 := .split 1 0xb398 3 10 (-68451477373796) box12134_8_gram214 box12134_8_gram221
private theorem box12134_8_gram213_checked : box12134_8_gram213.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram212_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram213_run box12134_8_gram213_left_eq box12134_8_gram213_right_eq box12134_8_gram214_checked box12134_8_gram221_checked

private def box12134_8_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram212_right.bind (run row12134Orientation.signs 4 0x9031539881939183))).map Grid.toRows)
private def box12134_8_gram234_run0 : Option (Grid 12) := box12134_8_gram234_run0Rows.map Grid.ofRows
private theorem box12134_8_gram234_run0_eq : (box12134_8_gram212_right.bind (run row12134Orientation.signs 4 0x9031539881939183)) = box12134_8_gram234_run0 := by decide +kernel

private theorem box12134_8_gram234_run : box12134_8_gram212_right.bind (run row12134Orientation.signs 4 0x9031539881939183) = box12134_8_gram234_run0 :=
  box12134_8_gram234_run0_eq

private def box12134_8_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram234_run0 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box12134_8_gram234_left : Option (Grid 12) := box12134_8_gram234_leftRows.map Grid.ofRows
private theorem box12134_8_gram234_left_eq : splitChild? row12134Orientation.signs box12134_8_gram234_run0 0 0 3 10 (-68451477373796) false = box12134_8_gram234_left := by decide +kernel

private def box12134_8_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram234_run0 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box12134_8_gram234_right : Option (Grid 12) := box12134_8_gram234_rightRows.map Grid.ofRows
private theorem box12134_8_gram234_right_eq : splitChild? row12134Orientation.signs box12134_8_gram234_run0 0 0 3 10 (-68451477373796) true = box12134_8_gram234_right := by decide +kernel

private def box12134_8_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram234_left.bind (run row12134Orientation.signs 4 0x75a353a9b3a7a983))).map Grid.toRows)
private def box12134_8_gram235_run0 : Option (Grid 12) := box12134_8_gram235_run0Rows.map Grid.ofRows
private theorem box12134_8_gram235_run0_eq : (box12134_8_gram234_left.bind (run row12134Orientation.signs 4 0x75a353a9b3a7a983)) = box12134_8_gram235_run0 := by decide +kernel

private theorem box12134_8_gram235_run : box12134_8_gram234_left.bind (run row12134Orientation.signs 4 0x75a353a9b3a7a983) = box12134_8_gram235_run0 :=
  box12134_8_gram235_run0_eq

private def box12134_8_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram235_run0 0 0 9 10 (152010469892018) false).map Grid.toRows)
private def box12134_8_gram235_left : Option (Grid 12) := box12134_8_gram235_leftRows.map Grid.ofRows
private theorem box12134_8_gram235_left_eq : splitChild? row12134Orientation.signs box12134_8_gram235_run0 0 0 9 10 (152010469892018) false = box12134_8_gram235_left := by decide +kernel

private def box12134_8_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram235_run0 0 0 9 10 (152010469892018) true).map Grid.toRows)
private def box12134_8_gram235_right : Option (Grid 12) := box12134_8_gram235_rightRows.map Grid.ofRows
private theorem box12134_8_gram235_right_eq : splitChild? row12134Orientation.signs box12134_8_gram235_run0 0 0 9 10 (152010469892018) true = box12134_8_gram235_right := by decide +kernel

private def box12134_8_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram235_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_8_gram236_run0 : Option (Grid 12) := box12134_8_gram236_run0Rows.map Grid.ofRows
private theorem box12134_8_gram236_run0_eq : (box12134_8_gram235_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_8_gram236_run0 := by decide +kernel

private theorem box12134_8_gram236_run : box12134_8_gram235_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_8_gram236_run0 :=
  box12134_8_gram236_run0_eq

private def box12134_8_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram236_run0 0 0 3 9 (184002584813056) false).map Grid.toRows)
private def box12134_8_gram236_left : Option (Grid 12) := box12134_8_gram236_leftRows.map Grid.ofRows
private theorem box12134_8_gram236_left_eq : splitChild? row12134Orientation.signs box12134_8_gram236_run0 0 0 3 9 (184002584813056) false = box12134_8_gram236_left := by decide +kernel

private def box12134_8_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram236_run0 0 0 3 9 (184002584813056) true).map Grid.toRows)
private def box12134_8_gram236_right : Option (Grid 12) := box12134_8_gram236_rightRows.map Grid.ofRows
private theorem box12134_8_gram236_right_eq : splitChild? row12134Orientation.signs box12134_8_gram236_run0 0 0 3 9 (184002584813056) true = box12134_8_gram236_right := by decide +kernel

private def box12134_8_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram236_left.bind (run row12134Orientation.signs 13 0xa09490a3a093a0739031403143ba43987081847187a3a8938193))).map Grid.toRows)
private def box12134_8_gram237_run0 : Option (Grid 12) := box12134_8_gram237_run0Rows.map Grid.ofRows
private theorem box12134_8_gram237_run0_eq : (box12134_8_gram236_left.bind (run row12134Orientation.signs 13 0xa09490a3a093a0739031403143ba43987081847187a3a8938193)) = box12134_8_gram237_run0 := by decide +kernel

private theorem box12134_8_gram237_run : box12134_8_gram236_left.bind (run row12134Orientation.signs 13 0xa09490a3a093a0739031403143ba43987081847187a3a8938193) = box12134_8_gram237_run0 :=
  box12134_8_gram237_run0_eq

def box12134_8_gram237 : Tree 12 := .close 13 0xa09490a3a093a0739031403143ba43987081847187a3a8938193
private theorem box12134_8_gram237_checked : box12134_8_gram237.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram236_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram237_run (by decide +kernel)

private def box12134_8_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram236_right.bind (run row12134Orientation.signs 16 0x431040a9439890a490a3a07340a1a08170818471a19487a3a8938193a0939183))).map Grid.toRows)
private def box12134_8_gram238_run0 : Option (Grid 12) := box12134_8_gram238_run0Rows.map Grid.ofRows
private theorem box12134_8_gram238_run0_eq : (box12134_8_gram236_right.bind (run row12134Orientation.signs 16 0x431040a9439890a490a3a07340a1a08170818471a19487a3a8938193a0939183)) = box12134_8_gram238_run0 := by decide +kernel

private theorem box12134_8_gram238_run : box12134_8_gram236_right.bind (run row12134Orientation.signs 16 0x431040a9439890a490a3a07340a1a08170818471a19487a3a8938193a0939183) = box12134_8_gram238_run0 :=
  box12134_8_gram238_run0_eq

def box12134_8_gram238 : Tree 12 := .close 16 0x431040a9439890a490a3a07340a1a08170818471a19487a3a8938193a0939183
private theorem box12134_8_gram238_checked : box12134_8_gram238.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram236_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram238_run (by decide +kernel)

def box12134_8_gram236 : Tree 12 := .split 1 0xb4a9 3 9 (184002584813056) box12134_8_gram237 box12134_8_gram238
private theorem box12134_8_gram236_checked : box12134_8_gram236.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram235_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram236_run box12134_8_gram236_left_eq box12134_8_gram236_right_eq box12134_8_gram237_checked box12134_8_gram238_checked

private def box12134_8_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram235_right.bind (run row12134Orientation.signs 12 0x875387a1a83153a9539881a7a895a19487a395a391a3a893))).map Grid.toRows)
private def box12134_8_gram239_run0 : Option (Grid 12) := box12134_8_gram239_run0Rows.map Grid.ofRows
private theorem box12134_8_gram239_run0_eq : (box12134_8_gram235_right.bind (run row12134Orientation.signs 12 0x875387a1a83153a9539881a7a895a19487a395a391a3a893)) = box12134_8_gram239_run0 := by decide +kernel

private theorem box12134_8_gram239_run : box12134_8_gram235_right.bind (run row12134Orientation.signs 12 0x875387a1a83153a9539881a7a895a19487a395a391a3a893) = box12134_8_gram239_run0 :=
  box12134_8_gram239_run0_eq

def box12134_8_gram239 : Tree 12 := .close 12 0x875387a1a83153a9539881a7a895a19487a395a391a3a893
private theorem box12134_8_gram239_checked : box12134_8_gram239.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram235_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram239_run (by decide +kernel)

def box12134_8_gram235 : Tree 12 := .split 4 0x75a353a9b3a7a983 9 10 (152010469892018) box12134_8_gram236 box12134_8_gram239
private theorem box12134_8_gram235_checked : box12134_8_gram235.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram234_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram235_run box12134_8_gram235_left_eq box12134_8_gram235_right_eq box12134_8_gram236_checked box12134_8_gram239_checked

private def box12134_8_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram234_right.bind (run row12134Orientation.signs 1 0xa983))).map Grid.toRows)
private def box12134_8_gram240_run0 : Option (Grid 12) := box12134_8_gram240_run0Rows.map Grid.ofRows
private theorem box12134_8_gram240_run0_eq : (box12134_8_gram234_right.bind (run row12134Orientation.signs 1 0xa983)) = box12134_8_gram240_run0 := by decide +kernel

private theorem box12134_8_gram240_run : box12134_8_gram234_right.bind (run row12134Orientation.signs 1 0xa983) = box12134_8_gram240_run0 :=
  box12134_8_gram240_run0_eq

private def box12134_8_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram240_run0 0 0 9 10 (156077891794405) false).map Grid.toRows)
private def box12134_8_gram240_left : Option (Grid 12) := box12134_8_gram240_leftRows.map Grid.ofRows
private theorem box12134_8_gram240_left_eq : splitChild? row12134Orientation.signs box12134_8_gram240_run0 0 0 9 10 (156077891794405) false = box12134_8_gram240_left := by decide +kernel

private def box12134_8_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram240_run0 0 0 9 10 (156077891794405) true).map Grid.toRows)
private def box12134_8_gram240_right : Option (Grid 12) := box12134_8_gram240_rightRows.map Grid.ofRows
private theorem box12134_8_gram240_right_eq : splitChild? row12134Orientation.signs box12134_8_gram240_run0 0 0 9 10 (156077891794405) true = box12134_8_gram240_right := by decide +kernel

private def box12134_8_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram240_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_8_gram241_run0 : Option (Grid 12) := box12134_8_gram241_run0Rows.map Grid.ofRows
private theorem box12134_8_gram241_run0_eq : (box12134_8_gram240_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_8_gram241_run0 := by decide +kernel

private theorem box12134_8_gram241_run : box12134_8_gram240_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_8_gram241_run0 :=
  box12134_8_gram241_run0_eq

private def box12134_8_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram241_run0 0 0 3 9 (184002584813056) false).map Grid.toRows)
private def box12134_8_gram241_left : Option (Grid 12) := box12134_8_gram241_leftRows.map Grid.ofRows
private theorem box12134_8_gram241_left_eq : splitChild? row12134Orientation.signs box12134_8_gram241_run0 0 0 3 9 (184002584813056) false = box12134_8_gram241_left := by decide +kernel

private def box12134_8_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram241_run0 0 0 3 9 (184002584813056) true).map Grid.toRows)
private def box12134_8_gram241_right : Option (Grid 12) := box12134_8_gram241_rightRows.map Grid.ofRows
private theorem box12134_8_gram241_right_eq : splitChild? row12134Orientation.signs box12134_8_gram241_run0 0 0 3 9 (184002584813056) true = box12134_8_gram241_right := by decide +kernel

private def box12134_8_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram241_left.bind (run row12134Orientation.signs 3 0xb1a4a1949183))).map Grid.toRows)
private def box12134_8_gram242_run0 : Option (Grid 12) := box12134_8_gram242_run0Rows.map Grid.ofRows
private theorem box12134_8_gram242_run0_eq : (box12134_8_gram241_left.bind (run row12134Orientation.signs 3 0xb1a4a1949183)) = box12134_8_gram242_run0 := by decide +kernel

private theorem box12134_8_gram242_run : box12134_8_gram241_left.bind (run row12134Orientation.signs 3 0xb1a4a1949183) = box12134_8_gram242_run0 :=
  box12134_8_gram242_run0_eq

private def box12134_8_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram242_run0 0 0 3 10 (-45341255885944) false).map Grid.toRows)
private def box12134_8_gram242_left : Option (Grid 12) := box12134_8_gram242_leftRows.map Grid.ofRows
private theorem box12134_8_gram242_left_eq : splitChild? row12134Orientation.signs box12134_8_gram242_run0 0 0 3 10 (-45341255885944) false = box12134_8_gram242_left := by decide +kernel

private def box12134_8_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram242_run0 0 0 3 10 (-45341255885944) true).map Grid.toRows)
private def box12134_8_gram242_right : Option (Grid 12) := box12134_8_gram242_rightRows.map Grid.ofRows
private theorem box12134_8_gram242_right_eq : splitChild? row12134Orientation.signs box12134_8_gram242_run0 0 0 3 10 (-45341255885944) true = box12134_8_gram242_right := by decide +kernel

private def box12134_8_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram242_left.bind (run row12134Orientation.signs 18 0xa310a094a09390314031439890a38493a07370818471873143bab3a787a381a3a893b3a1))).map Grid.toRows)
private def box12134_8_gram243_run0 : Option (Grid 12) := box12134_8_gram243_run0Rows.map Grid.ofRows
private theorem box12134_8_gram243_run0_eq : (box12134_8_gram242_left.bind (run row12134Orientation.signs 18 0xa310a094a09390314031439890a38493a07370818471873143bab3a787a381a3a893b3a1)) = box12134_8_gram243_run0 := by decide +kernel

private theorem box12134_8_gram243_run : box12134_8_gram242_left.bind (run row12134Orientation.signs 18 0xa310a094a09390314031439890a38493a07370818471873143bab3a787a381a3a893b3a1) = box12134_8_gram243_run0 :=
  box12134_8_gram243_run0_eq

def box12134_8_gram243 : Tree 12 := .close 18 0xa310a094a09390314031439890a38493a07370818471873143bab3a787a381a3a893b3a1
private theorem box12134_8_gram243_checked : box12134_8_gram243.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram242_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram243_run (by decide +kernel)

private def box12134_8_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram242_right.bind (run row12134Orientation.signs 10 0xa320a031a093908190319174978387a381a3a893))).map Grid.toRows)
private def box12134_8_gram244_run0 : Option (Grid 12) := box12134_8_gram244_run0Rows.map Grid.ofRows
private theorem box12134_8_gram244_run0_eq : (box12134_8_gram242_right.bind (run row12134Orientation.signs 10 0xa320a031a093908190319174978387a381a3a893)) = box12134_8_gram244_run0 := by decide +kernel

private theorem box12134_8_gram244_run : box12134_8_gram242_right.bind (run row12134Orientation.signs 10 0xa320a031a093908190319174978387a381a3a893) = box12134_8_gram244_run0 :=
  box12134_8_gram244_run0_eq

def box12134_8_gram244 : Tree 12 := .close 10 0xa320a031a093908190319174978387a381a3a893
private theorem box12134_8_gram244_checked : box12134_8_gram244.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram242_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram244_run (by decide +kernel)

def box12134_8_gram242 : Tree 12 := .split 3 0xb1a4a1949183 3 10 (-45341255885944) box12134_8_gram243 box12134_8_gram244
private theorem box12134_8_gram242_checked : box12134_8_gram242.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram241_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram242_run box12134_8_gram242_left_eq box12134_8_gram242_right_eq box12134_8_gram243_checked box12134_8_gram244_checked

private def box12134_8_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram241_right.bind (run row12134Orientation.signs 10 0xa320a031a0414031439884a143a1a19481939183))).map Grid.toRows)
private def box12134_8_gram245_run0 : Option (Grid 12) := box12134_8_gram245_run0Rows.map Grid.ofRows
private theorem box12134_8_gram245_run0_eq : (box12134_8_gram241_right.bind (run row12134Orientation.signs 10 0xa320a031a0414031439884a143a1a19481939183)) = box12134_8_gram245_run0 := by decide +kernel

private theorem box12134_8_gram245_run : box12134_8_gram241_right.bind (run row12134Orientation.signs 10 0xa320a031a0414031439884a143a1a19481939183) = box12134_8_gram245_run0 :=
  box12134_8_gram245_run0_eq

def box12134_8_gram245 : Tree 12 := .close 10 0xa320a031a0414031439884a143a1a19481939183
private theorem box12134_8_gram245_checked : box12134_8_gram245.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram241_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram245_run (by decide +kernel)

def box12134_8_gram241 : Tree 12 := .split 1 0xb4a9 3 9 (184002584813056) box12134_8_gram242 box12134_8_gram245
private theorem box12134_8_gram241_checked : box12134_8_gram241.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram240_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram241_run box12134_8_gram241_left_eq box12134_8_gram241_right_eq box12134_8_gram242_checked box12134_8_gram245_checked

private def box12134_8_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram240_right.bind (run row12134Orientation.signs 23 0xa320321021977295978387a1a081a871a0418731403175a997a5a895a19481a34391973195baa8b991a4a19492a3))).map Grid.toRows)
private def box12134_8_gram246_run0 : Option (Grid 12) := box12134_8_gram246_run0Rows.map Grid.ofRows
private theorem box12134_8_gram246_run0_eq : (box12134_8_gram240_right.bind (run row12134Orientation.signs 23 0xa320321021977295978387a1a081a871a0418731403175a997a5a895a19481a34391973195baa8b991a4a19492a3)) = box12134_8_gram246_run0 := by decide +kernel

private theorem box12134_8_gram246_run : box12134_8_gram240_right.bind (run row12134Orientation.signs 23 0xa320321021977295978387a1a081a871a0418731403175a997a5a895a19481a34391973195baa8b991a4a19492a3) = box12134_8_gram246_run0 :=
  box12134_8_gram246_run0_eq

def box12134_8_gram246 : Tree 12 := .close 23 0xa320321021977295978387a1a081a871a0418731403175a997a5a895a19481a34391973195baa8b991a4a19492a3
private theorem box12134_8_gram246_checked : box12134_8_gram246.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram240_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram246_run (by decide +kernel)

def box12134_8_gram240 : Tree 12 := .split 1 0xa983 9 10 (156077891794405) box12134_8_gram241 box12134_8_gram246
private theorem box12134_8_gram240_checked : box12134_8_gram240.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram234_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram240_run box12134_8_gram240_left_eq box12134_8_gram240_right_eq box12134_8_gram241_checked box12134_8_gram246_checked

def box12134_8_gram234 : Tree 12 := .split 4 0x9031539881939183 3 10 (-68451477373796) box12134_8_gram235 box12134_8_gram240
private theorem box12134_8_gram234_checked : box12134_8_gram234.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram212_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram234_run box12134_8_gram234_left_eq box12134_8_gram234_right_eq box12134_8_gram235_checked box12134_8_gram240_checked

def box12134_8_gram212 : Tree 12 := .split 2 0x95ba91a4 3 9 (160892363325204) box12134_8_gram213 box12134_8_gram234
theorem box12134_8_gram212_checked : box12134_8_gram212.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram144_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram212_run box12134_8_gram212_left_eq box12134_8_gram212_right_eq box12134_8_gram213_checked box12134_8_gram234_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

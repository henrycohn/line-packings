module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram198_right.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_12_gram214_run0 : Option (Grid 11) := box17503_12_gram214_run0Rows.map Grid.ofRows
private theorem box17503_12_gram214_run0_eq : (box17503_12_gram198_right.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_12_gram214_run0 := by decide +kernel

private theorem box17503_12_gram214_run : box17503_12_gram198_right.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_12_gram214_run0 :=
  box17503_12_gram214_run0_eq

private def box17503_12_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram214_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram214_left : Option (Grid 11) := box17503_12_gram214_leftRows.map Grid.ofRows
private theorem box17503_12_gram214_left_eq : splitChild? row17503Orientation.signs box17503_12_gram214_run0 0 0 1 8 (127412003606019) false = box17503_12_gram214_left := by decide +kernel

private def box17503_12_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram214_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram214_right : Option (Grid 11) := box17503_12_gram214_rightRows.map Grid.ofRows
private theorem box17503_12_gram214_right_eq : splitChild? row17503Orientation.signs box17503_12_gram214_run0 0 0 1 8 (127412003606019) true = box17503_12_gram214_right := by decide +kernel

private def box17503_12_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram214_left.bind (run row17503Orientation.signs 6 0xa081a041904175a840818031))).map Grid.toRows)
private def box17503_12_gram215_run0 : Option (Grid 11) := box17503_12_gram215_run0Rows.map Grid.ofRows
private theorem box17503_12_gram215_run0_eq : (box17503_12_gram214_left.bind (run row17503Orientation.signs 6 0xa081a041904175a840818031)) = box17503_12_gram215_run0 := by decide +kernel

private theorem box17503_12_gram215_run : box17503_12_gram214_left.bind (run row17503Orientation.signs 6 0xa081a041904175a840818031) = box17503_12_gram215_run0 :=
  box17503_12_gram215_run0_eq

private def box17503_12_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram215_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram215_left : Option (Grid 11) := box17503_12_gram215_leftRows.map Grid.ofRows
private theorem box17503_12_gram215_left_eq : splitChild? row17503Orientation.signs box17503_12_gram215_run0 0 0 1 10 (87961694398547) false = box17503_12_gram215_left := by decide +kernel

private def box17503_12_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram215_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram215_right : Option (Grid 11) := box17503_12_gram215_rightRows.map Grid.ofRows
private theorem box17503_12_gram215_right_eq : splitChild? row17503Orientation.signs box17503_12_gram215_run0 0 0 1 10 (87961694398547) true = box17503_12_gram215_right := by decide +kernel

private def box17503_12_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram215_left.bind (run row17503Orientation.signs 8 0x91849084518353a884a1a381a081a310))).map Grid.toRows)
private def box17503_12_gram216_run0 : Option (Grid 11) := box17503_12_gram216_run0Rows.map Grid.ofRows
private theorem box17503_12_gram216_run0_eq : (box17503_12_gram215_left.bind (run row17503Orientation.signs 8 0x91849084518353a884a1a381a081a310)) = box17503_12_gram216_run0 := by decide +kernel

private theorem box17503_12_gram216_run : box17503_12_gram215_left.bind (run row17503Orientation.signs 8 0x91849084518353a884a1a381a081a310) = box17503_12_gram216_run0 :=
  box17503_12_gram216_run0_eq

private def box17503_12_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram216_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram216_left : Option (Grid 11) := box17503_12_gram216_leftRows.map Grid.ofRows
private theorem box17503_12_gram216_left_eq : splitChild? row17503Orientation.signs box17503_12_gram216_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram216_left := by decide +kernel

private def box17503_12_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram216_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram216_right : Option (Grid 11) := box17503_12_gram216_rightRows.map Grid.ofRows
private theorem box17503_12_gram216_right_eq : splitChild? row17503Orientation.signs box17503_12_gram216_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram216_right := by decide +kernel

private def box17503_12_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram216_left.bind (run row17503Orientation.signs 7 0x97a1a251a98051a890a1a081a980))).map Grid.toRows)
private def box17503_12_gram217_run0 : Option (Grid 11) := box17503_12_gram217_run0Rows.map Grid.ofRows
private theorem box17503_12_gram217_run0_eq : (box17503_12_gram216_left.bind (run row17503Orientation.signs 7 0x97a1a251a98051a890a1a081a980)) = box17503_12_gram217_run0 := by decide +kernel

private theorem box17503_12_gram217_run : box17503_12_gram216_left.bind (run row17503Orientation.signs 7 0x97a1a251a98051a890a1a081a980) = box17503_12_gram217_run0 :=
  box17503_12_gram217_run0_eq

private def box17503_12_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram217_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram217_left : Option (Grid 11) := box17503_12_gram217_leftRows.map Grid.ofRows
private theorem box17503_12_gram217_left_eq : splitChild? row17503Orientation.signs box17503_12_gram217_run0 0 0 1 8 (115346340908974) false = box17503_12_gram217_left := by decide +kernel

private def box17503_12_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram217_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram217_right : Option (Grid 11) := box17503_12_gram217_rightRows.map Grid.ofRows
private theorem box17503_12_gram217_right_eq : splitChild? row17503Orientation.signs box17503_12_gram217_run0 0 0 1 8 (115346340908974) true = box17503_12_gram217_right := by decide +kernel

private def box17503_12_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram217_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28587a192a182a1a2512180))).map Grid.toRows)
private def box17503_12_gram218_run0 : Option (Grid 11) := box17503_12_gram218_run0Rows.map Grid.ofRows
private theorem box17503_12_gram218_run0_eq : (box17503_12_gram217_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28587a192a182a1a2512180)) = box17503_12_gram218_run0 := by decide +kernel

private def box17503_12_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram218_run0.bind (run row17503Orientation.signs 2 0x21a72187))).map Grid.toRows)
private def box17503_12_gram218_run8 : Option (Grid 11) := box17503_12_gram218_run8Rows.map Grid.ofRows
private theorem box17503_12_gram218_run8_eq : (box17503_12_gram218_run0.bind (run row17503Orientation.signs 2 0x21a72187)) = box17503_12_gram218_run8 := by decide +kernel

private theorem box17503_12_gram218_run : box17503_12_gram217_left.bind (run row17503Orientation.signs 10 0x21a72187729682a5a28587a192a182a1a2512180) = box17503_12_gram218_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x21a72187729682a5a28587a192a182a1a2512180 box17503_12_gram218_run0_eq (box17503_12_gram218_run8_eq)

def box17503_12_gram218 : Tree 11 := .close 10 0x21a72187729682a5a28587a192a182a1a2512180
private theorem box17503_12_gram218_checked : box17503_12_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram217_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram218_run (by decide +kernel)

private def box17503_12_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram217_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a25182a0a9802180215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram219_run0 : Option (Grid 11) := box17503_12_gram219_run0Rows.map Grid.ofRows
private theorem box17503_12_gram219_run0_eq : (box17503_12_gram217_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a25182a0a9802180215051a850a8918484a1a0818031)) = box17503_12_gram219_run0 := by decide +kernel

private def box17503_12_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram219_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a25182a0a980))).map Grid.toRows)
private def box17503_12_gram219_run8 : Option (Grid 11) := box17503_12_gram219_run8Rows.map Grid.ofRows
private theorem box17503_12_gram219_run8_eq : (box17503_12_gram219_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a25182a0a980)) = box17503_12_gram219_run8 := by decide +kernel

private def box17503_12_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram219_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_12_gram219_run16 : Option (Grid 11) := box17503_12_gram219_run16Rows.map Grid.ofRows
private theorem box17503_12_gram219_run16_eq : (box17503_12_gram219_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_12_gram219_run16 := by decide +kernel

private theorem box17503_12_gram219_run : box17503_12_gram217_right.bind (run row17503Orientation.signs 17 0x21a772969276a28592a172a1a25182a0a9802180215051a850a8918484a1a0818031) = box17503_12_gram219_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a772969276a28592a172a1a25182a0a9802180215051a850a8918484a1a0818031 box17503_12_gram219_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a772969276a28592a172a1a25182a0a980 box17503_12_gram219_run8_eq (box17503_12_gram219_run16_eq))

def box17503_12_gram219 : Tree 11 := .close 17 0x21a772969276a28592a172a1a25182a0a9802180215051a850a8918484a1a0818031
private theorem box17503_12_gram219_checked : box17503_12_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram217_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram219_run (by decide +kernel)

def box17503_12_gram217 : Tree 11 := .split 7 0x97a1a251a98051a890a1a081a980 1 8 (115346340908974) box17503_12_gram218 box17503_12_gram219
private theorem box17503_12_gram217_checked : box17503_12_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram216_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram217_run box17503_12_gram217_left_eq box17503_12_gram217_right_eq box17503_12_gram218_checked box17503_12_gram219_checked

private def box17503_12_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram216_right.bind (run row17503Orientation.signs 4 0x97a1a251a98051a8))).map Grid.toRows)
private def box17503_12_gram220_run0 : Option (Grid 11) := box17503_12_gram220_run0Rows.map Grid.ofRows
private theorem box17503_12_gram220_run0_eq : (box17503_12_gram216_right.bind (run row17503Orientation.signs 4 0x97a1a251a98051a8)) = box17503_12_gram220_run0 := by decide +kernel

private theorem box17503_12_gram220_run : box17503_12_gram216_right.bind (run row17503Orientation.signs 4 0x97a1a251a98051a8) = box17503_12_gram220_run0 :=
  box17503_12_gram220_run0_eq

private def box17503_12_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram220_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram220_left : Option (Grid 11) := box17503_12_gram220_leftRows.map Grid.ofRows
private theorem box17503_12_gram220_left_eq : splitChild? row17503Orientation.signs box17503_12_gram220_run0 0 0 1 8 (115346340908974) false = box17503_12_gram220_left := by decide +kernel

private def box17503_12_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram220_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram220_right : Option (Grid 11) := box17503_12_gram220_rightRows.map Grid.ofRows
private theorem box17503_12_gram220_right_eq : splitChild? row17503Orientation.signs box17503_12_gram220_run0 0 0 1 8 (115346340908974) true = box17503_12_gram220_right := by decide +kernel

private def box17503_12_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram220_left.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28587a192a182a172a1a281a2512180))).map Grid.toRows)
private def box17503_12_gram221_run0 : Option (Grid 11) := box17503_12_gram221_run0Rows.map Grid.ofRows
private theorem box17503_12_gram221_run0_eq : (box17503_12_gram220_left.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28587a192a182a172a1a281a2512180)) = box17503_12_gram221_run0 := by decide +kernel

private def box17503_12_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram221_run0.bind (run row17503Orientation.signs 5 0x21a721877296927682a5))).map Grid.toRows)
private def box17503_12_gram221_run8 : Option (Grid 11) := box17503_12_gram221_run8Rows.map Grid.ofRows
private theorem box17503_12_gram221_run8_eq : (box17503_12_gram221_run0.bind (run row17503Orientation.signs 5 0x21a721877296927682a5)) = box17503_12_gram221_run8 := by decide +kernel

private theorem box17503_12_gram221_run : box17503_12_gram220_left.bind (run row17503Orientation.signs 13 0x21a721877296927682a5a28587a192a182a172a1a281a2512180) = box17503_12_gram221_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21a721877296927682a5a28587a192a182a172a1a281a2512180 box17503_12_gram221_run0_eq (box17503_12_gram221_run8_eq)

def box17503_12_gram221 : Tree 11 := .close 13 0x21a721877296927682a5a28587a192a182a172a1a281a2512180
private theorem box17503_12_gram221_checked : box17503_12_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram220_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram221_run (by decide +kernel)

private def box17503_12_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram220_right.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a8918484a190a1a0818031))).map Grid.toRows)
private def box17503_12_gram222_run0 : Option (Grid 11) := box17503_12_gram222_run0Rows.map Grid.ofRows
private theorem box17503_12_gram222_run0_eq : (box17503_12_gram220_right.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a8918484a190a1a0818031)) = box17503_12_gram222_run0 := by decide +kernel

private def box17503_12_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram222_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180))).map Grid.toRows)
private def box17503_12_gram222_run8 : Option (Grid 11) := box17503_12_gram222_run8Rows.map Grid.ofRows
private theorem box17503_12_gram222_run8_eq : (box17503_12_gram222_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180)) = box17503_12_gram222_run8 := by decide +kernel

private def box17503_12_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram222_run8.bind (run row17503Orientation.signs 2 0x927672a5))).map Grid.toRows)
private def box17503_12_gram222_run16 : Option (Grid 11) := box17503_12_gram222_run16Rows.map Grid.ofRows
private theorem box17503_12_gram222_run16_eq : (box17503_12_gram222_run8.bind (run row17503Orientation.signs 2 0x927672a5)) = box17503_12_gram222_run16 := by decide +kernel

private theorem box17503_12_gram222_run : box17503_12_gram220_right.bind (run row17503Orientation.signs 18 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a8918484a190a1a0818031) = box17503_12_gram222_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a8918484a190a1a0818031 box17503_12_gram222_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927672a5a28597a175a192a1a25182a0a9802180 box17503_12_gram222_run8_eq (box17503_12_gram222_run16_eq))

def box17503_12_gram222 : Tree 11 := .close 18 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a8918484a190a1a0818031
private theorem box17503_12_gram222_checked : box17503_12_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram220_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram222_run (by decide +kernel)

def box17503_12_gram220 : Tree 11 := .split 4 0x97a1a251a98051a8 1 8 (115346340908974) box17503_12_gram221 box17503_12_gram222
private theorem box17503_12_gram220_checked : box17503_12_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram216_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram220_run box17503_12_gram220_left_eq box17503_12_gram220_right_eq box17503_12_gram221_checked box17503_12_gram222_checked

def box17503_12_gram216 : Tree 11 := .split 8 0x91849084518353a884a1a381a081a310 8 10 (-162524551325044) box17503_12_gram217 box17503_12_gram220
private theorem box17503_12_gram216_checked : box17503_12_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram215_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram216_run box17503_12_gram216_left_eq box17503_12_gram216_right_eq box17503_12_gram217_checked box17503_12_gram220_checked

private def box17503_12_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram215_right.bind (run row17503Orientation.signs 8 0x518353a8904175a891a4918487a184a1))).map Grid.toRows)
private def box17503_12_gram223_run0 : Option (Grid 11) := box17503_12_gram223_run0Rows.map Grid.ofRows
private theorem box17503_12_gram223_run0_eq : (box17503_12_gram215_right.bind (run row17503Orientation.signs 8 0x518353a8904175a891a4918487a184a1)) = box17503_12_gram223_run0 := by decide +kernel

private theorem box17503_12_gram223_run : box17503_12_gram215_right.bind (run row17503Orientation.signs 8 0x518353a8904175a891a4918487a184a1) = box17503_12_gram223_run0 :=
  box17503_12_gram223_run0_eq

private def box17503_12_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram223_run0 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram223_left : Option (Grid 11) := box17503_12_gram223_leftRows.map Grid.ofRows
private theorem box17503_12_gram223_left_eq : splitChild? row17503Orientation.signs box17503_12_gram223_run0 0 0 8 10 (-162524551325044) false = box17503_12_gram223_left := by decide +kernel

private def box17503_12_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram223_run0 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram223_right : Option (Grid 11) := box17503_12_gram223_rightRows.map Grid.ofRows
private theorem box17503_12_gram223_right_eq : splitChild? row17503Orientation.signs box17503_12_gram223_run0 0 0 8 10 (-162524551325044) true = box17503_12_gram223_right := by decide +kernel

private def box17503_12_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram223_left.bind (run row17503Orientation.signs 8 0x54a151a85183a98053a897a19081a980a31091a890a17481a381a08184a0a980))).map Grid.toRows)
private def box17503_12_gram224_run0 : Option (Grid 11) := box17503_12_gram224_run0Rows.map Grid.ofRows
private theorem box17503_12_gram224_run0_eq : (box17503_12_gram223_left.bind (run row17503Orientation.signs 8 0x54a151a85183a98053a897a19081a980a31091a890a17481a381a08184a0a980)) = box17503_12_gram224_run0 := by decide +kernel

private def box17503_12_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram224_run0.bind (run row17503Orientation.signs 8 0x54a151a85183a98053a897a19081a980))).map Grid.toRows)
private def box17503_12_gram224_run8 : Option (Grid 11) := box17503_12_gram224_run8Rows.map Grid.ofRows
private theorem box17503_12_gram224_run8_eq : (box17503_12_gram224_run0.bind (run row17503Orientation.signs 8 0x54a151a85183a98053a897a19081a980)) = box17503_12_gram224_run8 := by decide +kernel

private theorem box17503_12_gram224_run : box17503_12_gram223_left.bind (run row17503Orientation.signs 16 0x54a151a85183a98053a897a19081a980a31091a890a17481a381a08184a0a980) = box17503_12_gram224_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x54a151a85183a98053a897a19081a980a31091a890a17481a381a08184a0a980 box17503_12_gram224_run0_eq (box17503_12_gram224_run8_eq)

private def box17503_12_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram224_run8 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram224_left : Option (Grid 11) := box17503_12_gram224_leftRows.map Grid.ofRows
private theorem box17503_12_gram224_left_eq : splitChild? row17503Orientation.signs box17503_12_gram224_run8 0 0 1 8 (115346340908974) false = box17503_12_gram224_left := by decide +kernel

private def box17503_12_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram224_run8 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram224_right : Option (Grid 11) := box17503_12_gram224_rightRows.map Grid.ofRows
private theorem box17503_12_gram224_right_eq : splitChild? row17503Orientation.signs box17503_12_gram224_run8 0 0 1 8 (115346340908974) true = box17503_12_gram224_right := by decide +kernel

private def box17503_12_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram224_left.bind (run row17503Orientation.signs 8 0x42969276645354a265929582637292a172a142a14381328182a021a0a980a2804280321053a8729682a5a2859184a08284a192a182a1a381a08190814081a251425180312180))).map Grid.toRows)
private def box17503_12_gram225_run0 : Option (Grid 11) := box17503_12_gram225_run0Rows.map Grid.ofRows
private theorem box17503_12_gram225_run0_eq : (box17503_12_gram224_left.bind (run row17503Orientation.signs 8 0x42969276645354a265929582637292a172a142a14381328182a021a0a980a2804280321053a8729682a5a2859184a08284a192a182a1a381a08190814081a251425180312180)) = box17503_12_gram225_run0 := by decide +kernel

private def box17503_12_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram225_run0.bind (run row17503Orientation.signs 8 0x42969276645354a265929582637292a172a142a14381328182a021a0a980a2804280321053a8729682a5a2859184a08284a192a182a1))).map Grid.toRows)
private def box17503_12_gram225_run8 : Option (Grid 11) := box17503_12_gram225_run8Rows.map Grid.ofRows
private theorem box17503_12_gram225_run8_eq : (box17503_12_gram225_run0.bind (run row17503Orientation.signs 8 0x42969276645354a265929582637292a172a142a14381328182a021a0a980a2804280321053a8729682a5a2859184a08284a192a182a1)) = box17503_12_gram225_run8 := by decide +kernel

private def box17503_12_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram225_run8.bind (run row17503Orientation.signs 8 0x42969276645354a265929582637292a172a142a14381328182a021a0a980a2804280321053a8))).map Grid.toRows)
private def box17503_12_gram225_run16 : Option (Grid 11) := box17503_12_gram225_run16Rows.map Grid.ofRows
private theorem box17503_12_gram225_run16_eq : (box17503_12_gram225_run8.bind (run row17503Orientation.signs 8 0x42969276645354a265929582637292a172a142a14381328182a021a0a980a2804280321053a8)) = box17503_12_gram225_run16 := by decide +kernel

private def box17503_12_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram225_run16.bind (run row17503Orientation.signs 8 0x42969276645354a265929582637292a172a142a14381))).map Grid.toRows)
private def box17503_12_gram225_run24 : Option (Grid 11) := box17503_12_gram225_run24Rows.map Grid.ofRows
private theorem box17503_12_gram225_run24_eq : (box17503_12_gram225_run16.bind (run row17503Orientation.signs 8 0x42969276645354a265929582637292a172a142a14381)) = box17503_12_gram225_run24 := by decide +kernel

private def box17503_12_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram225_run24.bind (run row17503Orientation.signs 3 0x429692766453))).map Grid.toRows)
private def box17503_12_gram225_run32 : Option (Grid 11) := box17503_12_gram225_run32Rows.map Grid.ofRows
private theorem box17503_12_gram225_run32_eq : (box17503_12_gram225_run24.bind (run row17503Orientation.signs 3 0x429692766453)) = box17503_12_gram225_run32 := by decide +kernel

private theorem box17503_12_gram225_run : box17503_12_gram224_left.bind (run row17503Orientation.signs 35 0x42969276645354a265929582637292a172a142a14381328182a021a0a980a2804280321053a8729682a5a2859184a08284a192a182a1a381a08190814081a251425180312180) = box17503_12_gram225_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x42969276645354a265929582637292a172a142a14381328182a021a0a980a2804280321053a8729682a5a2859184a08284a192a182a1a381a08190814081a251425180312180 box17503_12_gram225_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x42969276645354a265929582637292a172a142a14381328182a021a0a980a2804280321053a8729682a5a2859184a08284a192a182a1 box17503_12_gram225_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x42969276645354a265929582637292a172a142a14381328182a021a0a980a2804280321053a8 box17503_12_gram225_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x42969276645354a265929582637292a172a142a14381 box17503_12_gram225_run24_eq (box17503_12_gram225_run32_eq))))

def box17503_12_gram225 : Tree 11 := .close 35 0x42969276645354a265929582637292a172a142a14381328182a021a0a980a2804280321053a8729682a5a2859184a08284a192a182a1a381a08190814081a251425180312180
private theorem box17503_12_gram225_checked : box17503_12_gram225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram224_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram225_run (by decide +kernel)

private def box17503_12_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram224_right.bind (run row17503Orientation.signs 8 0xa421218082408420427682a5a285725182a064807296605297a175a174a192a14081a2514251a9802180215091a851a850a8718387a184a1a08190818031))).map Grid.toRows)
private def box17503_12_gram226_run0 : Option (Grid 11) := box17503_12_gram226_run0Rows.map Grid.ofRows
private theorem box17503_12_gram226_run0_eq : (box17503_12_gram224_right.bind (run row17503Orientation.signs 8 0xa421218082408420427682a5a285725182a064807296605297a175a174a192a14081a2514251a9802180215091a851a850a8718387a184a1a08190818031)) = box17503_12_gram226_run0 := by decide +kernel

private def box17503_12_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram226_run0.bind (run row17503Orientation.signs 8 0xa421218082408420427682a5a285725182a064807296605297a175a174a192a14081a2514251a9802180215091a8))).map Grid.toRows)
private def box17503_12_gram226_run8 : Option (Grid 11) := box17503_12_gram226_run8Rows.map Grid.ofRows
private theorem box17503_12_gram226_run8_eq : (box17503_12_gram226_run0.bind (run row17503Orientation.signs 8 0xa421218082408420427682a5a285725182a064807296605297a175a174a192a14081a2514251a9802180215091a8)) = box17503_12_gram226_run8 := by decide +kernel

private def box17503_12_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram226_run8.bind (run row17503Orientation.signs 8 0xa421218082408420427682a5a285725182a064807296605297a175a174a1))).map Grid.toRows)
private def box17503_12_gram226_run16 : Option (Grid 11) := box17503_12_gram226_run16Rows.map Grid.ofRows
private theorem box17503_12_gram226_run16_eq : (box17503_12_gram226_run8.bind (run row17503Orientation.signs 8 0xa421218082408420427682a5a285725182a064807296605297a175a174a1)) = box17503_12_gram226_run16 := by decide +kernel

private def box17503_12_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram226_run16.bind (run row17503Orientation.signs 7 0xa421218082408420427682a5a285))).map Grid.toRows)
private def box17503_12_gram226_run24 : Option (Grid 11) := box17503_12_gram226_run24Rows.map Grid.ofRows
private theorem box17503_12_gram226_run24_eq : (box17503_12_gram226_run16.bind (run row17503Orientation.signs 7 0xa421218082408420427682a5a285)) = box17503_12_gram226_run24 := by decide +kernel

private theorem box17503_12_gram226_run : box17503_12_gram224_right.bind (run row17503Orientation.signs 31 0xa421218082408420427682a5a285725182a064807296605297a175a174a192a14081a2514251a9802180215091a851a850a8718387a184a1a08190818031) = box17503_12_gram226_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa421218082408420427682a5a285725182a064807296605297a175a174a192a14081a2514251a9802180215091a851a850a8718387a184a1a08190818031 box17503_12_gram226_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa421218082408420427682a5a285725182a064807296605297a175a174a192a14081a2514251a9802180215091a8 box17503_12_gram226_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa421218082408420427682a5a285725182a064807296605297a175a174a1 box17503_12_gram226_run16_eq (box17503_12_gram226_run24_eq)))

def box17503_12_gram226 : Tree 11 := .close 31 0xa421218082408420427682a5a285725182a064807296605297a175a174a192a14081a2514251a9802180215091a851a850a8718387a184a1a08190818031
private theorem box17503_12_gram226_checked : box17503_12_gram226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram224_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram226_run (by decide +kernel)

def box17503_12_gram224 : Tree 11 := .split 16 0x54a151a85183a98053a897a19081a980a31091a890a17481a381a08184a0a980 1 8 (115346340908974) box17503_12_gram225 box17503_12_gram226
private theorem box17503_12_gram224_checked : box17503_12_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram223_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram224_run box17503_12_gram224_left_eq box17503_12_gram224_right_eq box17503_12_gram225_checked box17503_12_gram226_checked

private def box17503_12_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram223_right.bind (run row17503Orientation.signs 8 0x97a1a98090a1a98091849084904184a0408151a8518787a184a1a081))).map Grid.toRows)
private def box17503_12_gram227_run0 : Option (Grid 11) := box17503_12_gram227_run0Rows.map Grid.ofRows
private theorem box17503_12_gram227_run0_eq : (box17503_12_gram223_right.bind (run row17503Orientation.signs 8 0x97a1a98090a1a98091849084904184a0408151a8518787a184a1a081)) = box17503_12_gram227_run0 := by decide +kernel

private def box17503_12_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram227_run0.bind (run row17503Orientation.signs 6 0x97a1a98090a1a98091849084))).map Grid.toRows)
private def box17503_12_gram227_run8 : Option (Grid 11) := box17503_12_gram227_run8Rows.map Grid.ofRows
private theorem box17503_12_gram227_run8_eq : (box17503_12_gram227_run0.bind (run row17503Orientation.signs 6 0x97a1a98090a1a98091849084)) = box17503_12_gram227_run8 := by decide +kernel

private theorem box17503_12_gram227_run : box17503_12_gram223_right.bind (run row17503Orientation.signs 14 0x97a1a98090a1a98091849084904184a0408151a8518787a184a1a081) = box17503_12_gram227_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x97a1a98090a1a98091849084904184a0408151a8518787a184a1a081 box17503_12_gram227_run0_eq (box17503_12_gram227_run8_eq)

private def box17503_12_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram227_run8 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram227_left : Option (Grid 11) := box17503_12_gram227_leftRows.map Grid.ofRows
private theorem box17503_12_gram227_left_eq : splitChild? row17503Orientation.signs box17503_12_gram227_run8 0 0 1 8 (115346340908974) false = box17503_12_gram227_left := by decide +kernel

private def box17503_12_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram227_run8 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram227_right : Option (Grid 11) := box17503_12_gram227_rightRows.map Grid.ofRows
private theorem box17503_12_gram227_right_eq : splitChild? row17503Orientation.signs box17503_12_gram227_run8 0 0 1 8 (115346340908974) true = box17503_12_gram227_right := by decide +kernel

private def box17503_12_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram227_left.bind (run row17503Orientation.signs 8 0x806486926082605292a082a0a98090a850a882a5a285908450a2a08284a182a1a08190814081a25180312180))).map Grid.toRows)
private def box17503_12_gram228_run0 : Option (Grid 11) := box17503_12_gram228_run0Rows.map Grid.ofRows
private theorem box17503_12_gram228_run0_eq : (box17503_12_gram227_left.bind (run row17503Orientation.signs 8 0x806486926082605292a082a0a98090a850a882a5a285908450a2a08284a182a1a08190814081a25180312180)) = box17503_12_gram228_run0 := by decide +kernel

private def box17503_12_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram228_run0.bind (run row17503Orientation.signs 8 0x806486926082605292a082a0a98090a850a882a5a285908450a2a082))).map Grid.toRows)
private def box17503_12_gram228_run8 : Option (Grid 11) := box17503_12_gram228_run8Rows.map Grid.ofRows
private theorem box17503_12_gram228_run8_eq : (box17503_12_gram228_run0.bind (run row17503Orientation.signs 8 0x806486926082605292a082a0a98090a850a882a5a285908450a2a082)) = box17503_12_gram228_run8 := by decide +kernel

private def box17503_12_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram228_run8.bind (run row17503Orientation.signs 6 0x806486926082605292a082a0))).map Grid.toRows)
private def box17503_12_gram228_run16 : Option (Grid 11) := box17503_12_gram228_run16Rows.map Grid.ofRows
private theorem box17503_12_gram228_run16_eq : (box17503_12_gram228_run8.bind (run row17503Orientation.signs 6 0x806486926082605292a082a0)) = box17503_12_gram228_run16 := by decide +kernel

private theorem box17503_12_gram228_run : box17503_12_gram227_left.bind (run row17503Orientation.signs 22 0x806486926082605292a082a0a98090a850a882a5a285908450a2a08284a182a1a08190814081a25180312180) = box17503_12_gram228_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x806486926082605292a082a0a98090a850a882a5a285908450a2a08284a182a1a08190814081a25180312180 box17503_12_gram228_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x806486926082605292a082a0a98090a850a882a5a285908450a2a082 box17503_12_gram228_run8_eq (box17503_12_gram228_run16_eq))

def box17503_12_gram228 : Tree 11 := .close 22 0x806486926082605292a082a0a98090a850a882a5a285908450a2a08284a182a1a08190814081a25180312180
private theorem box17503_12_gram228_checked : box17503_12_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram227_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram228_run (by decide +kernel)

private def box17503_12_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram227_right.bind (run row17503Orientation.signs 8 0x4296927672a1928182a021a06480428082a5a285a082605292a14081a25182a042a02180215050a884a1a0818031))).map Grid.toRows)
private def box17503_12_gram229_run0 : Option (Grid 11) := box17503_12_gram229_run0Rows.map Grid.ofRows
private theorem box17503_12_gram229_run0_eq : (box17503_12_gram227_right.bind (run row17503Orientation.signs 8 0x4296927672a1928182a021a06480428082a5a285a082605292a14081a25182a042a02180215050a884a1a0818031)) = box17503_12_gram229_run0 := by decide +kernel

private def box17503_12_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram229_run0.bind (run row17503Orientation.signs 8 0x4296927672a1928182a021a06480428082a5a285a082605292a14081a251))).map Grid.toRows)
private def box17503_12_gram229_run8 : Option (Grid 11) := box17503_12_gram229_run8Rows.map Grid.ofRows
private theorem box17503_12_gram229_run8_eq : (box17503_12_gram229_run0.bind (run row17503Orientation.signs 8 0x4296927672a1928182a021a06480428082a5a285a082605292a14081a251)) = box17503_12_gram229_run8 := by decide +kernel

private def box17503_12_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram229_run8.bind (run row17503Orientation.signs 7 0x4296927672a1928182a021a06480))).map Grid.toRows)
private def box17503_12_gram229_run16 : Option (Grid 11) := box17503_12_gram229_run16Rows.map Grid.ofRows
private theorem box17503_12_gram229_run16_eq : (box17503_12_gram229_run8.bind (run row17503Orientation.signs 7 0x4296927672a1928182a021a06480)) = box17503_12_gram229_run16 := by decide +kernel

private theorem box17503_12_gram229_run : box17503_12_gram227_right.bind (run row17503Orientation.signs 23 0x4296927672a1928182a021a06480428082a5a285a082605292a14081a25182a042a02180215050a884a1a0818031) = box17503_12_gram229_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4296927672a1928182a021a06480428082a5a285a082605292a14081a25182a042a02180215050a884a1a0818031 box17503_12_gram229_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4296927672a1928182a021a06480428082a5a285a082605292a14081a251 box17503_12_gram229_run8_eq (box17503_12_gram229_run16_eq))

def box17503_12_gram229 : Tree 11 := .close 23 0x4296927672a1928182a021a06480428082a5a285a082605292a14081a25182a042a02180215050a884a1a0818031
private theorem box17503_12_gram229_checked : box17503_12_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram227_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram229_run (by decide +kernel)

def box17503_12_gram227 : Tree 11 := .split 14 0x97a1a98090a1a98091849084904184a0408151a8518787a184a1a081 1 8 (115346340908974) box17503_12_gram228 box17503_12_gram229
private theorem box17503_12_gram227_checked : box17503_12_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram223_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram227_run box17503_12_gram227_left_eq box17503_12_gram227_right_eq box17503_12_gram228_checked box17503_12_gram229_checked

def box17503_12_gram223 : Tree 11 := .split 8 0x518353a8904175a891a4918487a184a1 8 10 (-162524551325044) box17503_12_gram224 box17503_12_gram227
private theorem box17503_12_gram223_checked : box17503_12_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram215_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram223_run box17503_12_gram223_left_eq box17503_12_gram223_right_eq box17503_12_gram224_checked box17503_12_gram227_checked

def box17503_12_gram215 : Tree 11 := .split 6 0xa081a041904175a840818031 1 10 (87961694398547) box17503_12_gram216 box17503_12_gram223
private theorem box17503_12_gram215_checked : box17503_12_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram214_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram215_run box17503_12_gram215_left_eq box17503_12_gram215_right_eq box17503_12_gram216_checked box17503_12_gram223_checked

private def box17503_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram214_right.bind (run row17503Orientation.signs 4 0x9083938191a88031))).map Grid.toRows)
private def box17503_12_gram230_run0 : Option (Grid 11) := box17503_12_gram230_run0Rows.map Grid.ofRows
private theorem box17503_12_gram230_run0_eq : (box17503_12_gram214_right.bind (run row17503Orientation.signs 4 0x9083938191a88031)) = box17503_12_gram230_run0 := by decide +kernel

private theorem box17503_12_gram230_run : box17503_12_gram214_right.bind (run row17503Orientation.signs 4 0x9083938191a88031) = box17503_12_gram230_run0 :=
  box17503_12_gram230_run0_eq

private def box17503_12_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram230_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram230_left : Option (Grid 11) := box17503_12_gram230_leftRows.map Grid.ofRows
private theorem box17503_12_gram230_left_eq : splitChild? row17503Orientation.signs box17503_12_gram230_run0 0 0 1 10 (87961694398547) false = box17503_12_gram230_left := by decide +kernel

private def box17503_12_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram230_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram230_right : Option (Grid 11) := box17503_12_gram230_rightRows.map Grid.ofRows
private theorem box17503_12_gram230_right_eq : splitChild? row17503Orientation.signs box17503_12_gram230_run0 0 0 1 10 (87961694398547) true = box17503_12_gram230_right := by decide +kernel

private theorem box17503_12_gram231_run : box17503_12_gram230_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram230_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram230_left

private def box17503_12_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram230_left 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram231_left : Option (Grid 11) := box17503_12_gram231_leftRows.map Grid.ofRows
private theorem box17503_12_gram231_left_eq : splitChild? row17503Orientation.signs box17503_12_gram230_left 0 0 8 10 (-162524551325044) false = box17503_12_gram231_left := by decide +kernel

private def box17503_12_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram230_left 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram231_right : Option (Grid 11) := box17503_12_gram231_rightRows.map Grid.ofRows
private theorem box17503_12_gram231_right_eq : splitChild? row17503Orientation.signs box17503_12_gram230_left 0 0 8 10 (-162524551325044) true = box17503_12_gram231_right := by decide +kernel

private def box17503_12_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram231_left.bind (run row17503Orientation.signs 8 0x90a1a041403153a8a38597a14381a371a94153a891a8718387a184a1a081))).map Grid.toRows)
private def box17503_12_gram232_run0 : Option (Grid 11) := box17503_12_gram232_run0Rows.map Grid.ofRows
private theorem box17503_12_gram232_run0_eq : (box17503_12_gram231_left.bind (run row17503Orientation.signs 8 0x90a1a041403153a8a38597a14381a371a94153a891a8718387a184a1a081)) = box17503_12_gram232_run0 := by decide +kernel

private def box17503_12_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram232_run0.bind (run row17503Orientation.signs 7 0x90a1a041403153a8a38597a14381))).map Grid.toRows)
private def box17503_12_gram232_run8 : Option (Grid 11) := box17503_12_gram232_run8Rows.map Grid.ofRows
private theorem box17503_12_gram232_run8_eq : (box17503_12_gram232_run0.bind (run row17503Orientation.signs 7 0x90a1a041403153a8a38597a14381)) = box17503_12_gram232_run8 := by decide +kernel

private theorem box17503_12_gram232_run : box17503_12_gram231_left.bind (run row17503Orientation.signs 15 0x90a1a041403153a8a38597a14381a371a94153a891a8718387a184a1a081) = box17503_12_gram232_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a1a041403153a8a38597a14381a371a94153a891a8718387a184a1a081 box17503_12_gram232_run0_eq (box17503_12_gram232_run8_eq)

private def box17503_12_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram232_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram232_left : Option (Grid 11) := box17503_12_gram232_leftRows.map Grid.ofRows
private theorem box17503_12_gram232_left_eq : splitChild? row17503Orientation.signs box17503_12_gram232_run8 0 0 1 8 (139477666303064) false = box17503_12_gram232_left := by decide +kernel

private def box17503_12_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram232_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram232_right : Option (Grid 11) := box17503_12_gram232_rightRows.map Grid.ofRows
private theorem box17503_12_gram232_right_eq : splitChild? row17503Orientation.signs box17503_12_gram232_run8 0 0 1 8 (139477666303064) true = box17503_12_gram232_right := by decide +kernel

private def box17503_12_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram232_left.bind (run row17503Orientation.signs 8 0xa152a27121305120321021a932a87296927682a592a172a1a25121a0a98051a850a85183a381a08190818031))).map Grid.toRows)
private def box17503_12_gram233_run0 : Option (Grid 11) := box17503_12_gram233_run0Rows.map Grid.ofRows
private theorem box17503_12_gram233_run0_eq : (box17503_12_gram232_left.bind (run row17503Orientation.signs 8 0xa152a27121305120321021a932a87296927682a592a172a1a25121a0a98051a850a85183a381a08190818031)) = box17503_12_gram233_run0 := by decide +kernel

private def box17503_12_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram233_run0.bind (run row17503Orientation.signs 8 0xa152a27121305120321021a932a87296927682a592a172a1a25121a0))).map Grid.toRows)
private def box17503_12_gram233_run8 : Option (Grid 11) := box17503_12_gram233_run8Rows.map Grid.ofRows
private theorem box17503_12_gram233_run8_eq : (box17503_12_gram233_run0.bind (run row17503Orientation.signs 8 0xa152a27121305120321021a932a87296927682a592a172a1a25121a0)) = box17503_12_gram233_run8 := by decide +kernel

private def box17503_12_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram233_run8.bind (run row17503Orientation.signs 6 0xa152a27121305120321021a9))).map Grid.toRows)
private def box17503_12_gram233_run16 : Option (Grid 11) := box17503_12_gram233_run16Rows.map Grid.ofRows
private theorem box17503_12_gram233_run16_eq : (box17503_12_gram233_run8.bind (run row17503Orientation.signs 6 0xa152a27121305120321021a9)) = box17503_12_gram233_run16 := by decide +kernel

private theorem box17503_12_gram233_run : box17503_12_gram232_left.bind (run row17503Orientation.signs 22 0xa152a27121305120321021a932a87296927682a592a172a1a25121a0a98051a850a85183a381a08190818031) = box17503_12_gram233_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa152a27121305120321021a932a87296927682a592a172a1a25121a0a98051a850a85183a381a08190818031 box17503_12_gram233_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa152a27121305120321021a932a87296927682a592a172a1a25121a0 box17503_12_gram233_run8_eq (box17503_12_gram233_run16_eq))

def box17503_12_gram233 : Tree 11 := .close 22 0xa152a27121305120321021a932a87296927682a592a172a1a25121a0a98051a850a85183a381a08190818031
private theorem box17503_12_gram233_checked : box17503_12_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram232_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram233_run (by decide +kernel)

private def box17503_12_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram232_right.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a28592a1a271823121803210729697a192a121a0a980718387a1a08190818031))).map Grid.toRows)
private def box17503_12_gram234_run0 : Option (Grid 11) := box17503_12_gram234_run0Rows.map Grid.ofRows
private theorem box17503_12_gram234_run0_eq : (box17503_12_gram232_right.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a28592a1a271823121803210729697a192a121a0a980718387a1a08190818031)) = box17503_12_gram234_run0 := by decide +kernel

private def box17503_12_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram234_run0.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a28592a1a271823121803210729697a1))).map Grid.toRows)
private def box17503_12_gram234_run8 : Option (Grid 11) := box17503_12_gram234_run8Rows.map Grid.ofRows
private theorem box17503_12_gram234_run8_eq : (box17503_12_gram234_run0.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a28592a1a271823121803210729697a1)) = box17503_12_gram234_run8 := by decide +kernel

private def box17503_12_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram234_run8.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5))).map Grid.toRows)
private def box17503_12_gram234_run16 : Option (Grid 11) := box17503_12_gram234_run16Rows.map Grid.ofRows
private theorem box17503_12_gram234_run16_eq : (box17503_12_gram234_run8.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5)) = box17503_12_gram234_run16 := by decide +kernel

private theorem box17503_12_gram234_run : box17503_12_gram232_right.bind (run row17503Orientation.signs 24 0x832132802130321032a821a7729682a5a28592a1a271823121803210729697a192a121a0a980718387a1a08190818031) = box17503_12_gram234_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x832132802130321032a821a7729682a5a28592a1a271823121803210729697a192a121a0a980718387a1a08190818031 box17503_12_gram234_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x832132802130321032a821a7729682a5a28592a1a271823121803210729697a1 box17503_12_gram234_run8_eq (box17503_12_gram234_run16_eq))

def box17503_12_gram234 : Tree 11 := .close 24 0x832132802130321032a821a7729682a5a28592a1a271823121803210729697a192a121a0a980718387a1a08190818031
private theorem box17503_12_gram234_checked : box17503_12_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram232_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram234_run (by decide +kernel)

def box17503_12_gram232 : Tree 11 := .split 15 0x90a1a041403153a8a38597a14381a371a94153a891a8718387a184a1a081 1 8 (139477666303064) box17503_12_gram233 box17503_12_gram234
private theorem box17503_12_gram232_checked : box17503_12_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram231_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram232_run box17503_12_gram232_left_eq box17503_12_gram232_right_eq box17503_12_gram233_checked box17503_12_gram234_checked

private def box17503_12_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram231_right.bind (run row17503Orientation.signs 4 0xa041403153a84381))).map Grid.toRows)
private def box17503_12_gram235_run0 : Option (Grid 11) := box17503_12_gram235_run0Rows.map Grid.ofRows
private theorem box17503_12_gram235_run0_eq : (box17503_12_gram231_right.bind (run row17503Orientation.signs 4 0xa041403153a84381)) = box17503_12_gram235_run0 := by decide +kernel

private theorem box17503_12_gram235_run : box17503_12_gram231_right.bind (run row17503Orientation.signs 4 0xa041403153a84381) = box17503_12_gram235_run0 :=
  box17503_12_gram235_run0_eq

private def box17503_12_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram235_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram235_left : Option (Grid 11) := box17503_12_gram235_leftRows.map Grid.ofRows
private theorem box17503_12_gram235_left_eq : splitChild? row17503Orientation.signs box17503_12_gram235_run0 0 0 1 8 (139477666303064) false = box17503_12_gram235_left := by decide +kernel

private def box17503_12_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram235_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram235_right : Option (Grid 11) := box17503_12_gram235_rightRows.map Grid.ofRows
private theorem box17503_12_gram235_right_eq : splitChild? row17503Orientation.signs box17503_12_gram235_run0 0 0 1 8 (139477666303064) true = box17503_12_gram235_right := by decide +kernel

private def box17503_12_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram235_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28597a192a182a172a1a251a9802180215051a850a8518387a190a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram236_run0 : Option (Grid 11) := box17503_12_gram236_run0Rows.map Grid.ofRows
private theorem box17503_12_gram236_run0_eq : (box17503_12_gram235_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28597a192a182a172a1a251a9802180215051a850a8518387a190a1a981a0818031)) = box17503_12_gram236_run0 := by decide +kernel

private def box17503_12_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram236_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28597a192a182a172a1a251a98021802150))).map Grid.toRows)
private def box17503_12_gram236_run8 : Option (Grid 11) := box17503_12_gram236_run8Rows.map Grid.ofRows
private theorem box17503_12_gram236_run8_eq : (box17503_12_gram236_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28597a192a182a172a1a251a98021802150)) = box17503_12_gram236_run8 := by decide +kernel

private def box17503_12_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram236_run8.bind (run row17503Orientation.signs 7 0x219882a721a77296927682a5a285))).map Grid.toRows)
private def box17503_12_gram236_run16 : Option (Grid 11) := box17503_12_gram236_run16Rows.map Grid.ofRows
private theorem box17503_12_gram236_run16_eq : (box17503_12_gram236_run8.bind (run row17503Orientation.signs 7 0x219882a721a77296927682a5a285)) = box17503_12_gram236_run16 := by decide +kernel

private theorem box17503_12_gram236_run : box17503_12_gram235_left.bind (run row17503Orientation.signs 23 0x219882a721a77296927682a5a28597a192a182a172a1a251a9802180215051a850a8518387a190a1a981a0818031) = box17503_12_gram236_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x219882a721a77296927682a5a28597a192a182a172a1a251a9802180215051a850a8518387a190a1a981a0818031 box17503_12_gram236_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x219882a721a77296927682a5a28597a192a182a172a1a251a98021802150 box17503_12_gram236_run8_eq (box17503_12_gram236_run16_eq))

def box17503_12_gram236 : Tree 11 := .close 23 0x219882a721a77296927682a5a28597a192a182a172a1a251a9802180215051a850a8518387a190a1a981a0818031
private theorem box17503_12_gram236_checked : box17503_12_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram235_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram236_run (by decide +kernel)

private def box17503_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram235_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a285718387a190a182a0512050a8918487a384a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram237_run0 : Option (Grid 11) := box17503_12_gram237_run0Rows.map Grid.ofRows
private theorem box17503_12_gram237_run0_eq : (box17503_12_gram235_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a285718387a190a182a0512050a8918487a384a1a981a381a0818031)) = box17503_12_gram237_run0 := by decide +kernel

private def box17503_12_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram237_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a285718387a190a182a05120))).map Grid.toRows)
private def box17503_12_gram237_run8 : Option (Grid 11) := box17503_12_gram237_run8Rows.map Grid.ofRows
private theorem box17503_12_gram237_run8_eq : (box17503_12_gram237_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a285718387a190a182a05120)) = box17503_12_gram237_run8 := by decide +kernel

private def box17503_12_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram237_run8.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_12_gram237_run16 : Option (Grid 11) := box17503_12_gram237_run16Rows.map Grid.ofRows
private theorem box17503_12_gram237_run16_eq : (box17503_12_gram237_run8.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0)) = box17503_12_gram237_run16 := by decide +kernel

private theorem box17503_12_gram237_run : box17503_12_gram235_right.bind (run row17503Orientation.signs 22 0x927697a192a172a1a25121a0a98051a8a285718387a190a182a0512050a8918487a384a1a981a381a0818031) = box17503_12_gram237_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x927697a192a172a1a25121a0a98051a8a285718387a190a182a0512050a8918487a384a1a981a381a0818031 box17503_12_gram237_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a25121a0a98051a8a285718387a190a182a05120 box17503_12_gram237_run8_eq (box17503_12_gram237_run16_eq))

def box17503_12_gram237 : Tree 11 := .close 22 0x927697a192a172a1a25121a0a98051a8a285718387a190a182a0512050a8918487a384a1a981a381a0818031
private theorem box17503_12_gram237_checked : box17503_12_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram235_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram237_run (by decide +kernel)

def box17503_12_gram235 : Tree 11 := .split 4 0xa041403153a84381 1 8 (139477666303064) box17503_12_gram236 box17503_12_gram237
private theorem box17503_12_gram235_checked : box17503_12_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram231_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram235_run box17503_12_gram235_left_eq box17503_12_gram235_right_eq box17503_12_gram236_checked box17503_12_gram237_checked

def box17503_12_gram231 : Tree 11 := .split 0 0x0 8 10 (-162524551325044) box17503_12_gram232 box17503_12_gram235
private theorem box17503_12_gram231_checked : box17503_12_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram230_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram231_run box17503_12_gram231_left_eq box17503_12_gram231_right_eq box17503_12_gram232_checked box17503_12_gram235_checked

private def box17503_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram230_right.bind (run row17503Orientation.signs 8 0xa0414031438191a891a4718387a184a1a081))).map Grid.toRows)
private def box17503_12_gram238_run0 : Option (Grid 11) := box17503_12_gram238_run0Rows.map Grid.ofRows
private theorem box17503_12_gram238_run0_eq : (box17503_12_gram230_right.bind (run row17503Orientation.signs 8 0xa0414031438191a891a4718387a184a1a081)) = box17503_12_gram238_run0 := by decide +kernel

private def box17503_12_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram238_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram238_run8 : Option (Grid 11) := box17503_12_gram238_run8Rows.map Grid.ofRows
private theorem box17503_12_gram238_run8_eq : (box17503_12_gram238_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram238_run8 := by decide +kernel

private theorem box17503_12_gram238_run : box17503_12_gram230_right.bind (run row17503Orientation.signs 9 0xa0414031438191a891a4718387a184a1a081) = box17503_12_gram238_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa0414031438191a891a4718387a184a1a081 box17503_12_gram238_run0_eq (box17503_12_gram238_run8_eq)

private def box17503_12_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram238_run8 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram238_left : Option (Grid 11) := box17503_12_gram238_leftRows.map Grid.ofRows
private theorem box17503_12_gram238_left_eq : splitChild? row17503Orientation.signs box17503_12_gram238_run8 0 0 8 10 (-162524551325044) false = box17503_12_gram238_left := by decide +kernel

private def box17503_12_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram238_run8 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram238_right : Option (Grid 11) := box17503_12_gram238_rightRows.map Grid.ofRows
private theorem box17503_12_gram238_right_eq : splitChild? row17503Orientation.signs box17503_12_gram238_run8 0 0 8 10 (-162524551325044) true = box17503_12_gram238_right := by decide +kernel

private def box17503_12_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram238_left.bind (run row17503Orientation.signs 8 0x5183a041403153a8a38597a14381a37195a853a891a8a385718387a184a190a1a981))).map Grid.toRows)
private def box17503_12_gram239_run0 : Option (Grid 11) := box17503_12_gram239_run0Rows.map Grid.ofRows
private theorem box17503_12_gram239_run0_eq : (box17503_12_gram238_left.bind (run row17503Orientation.signs 8 0x5183a041403153a8a38597a14381a37195a853a891a8a385718387a184a190a1a981)) = box17503_12_gram239_run0 := by decide +kernel

private def box17503_12_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram239_run0.bind (run row17503Orientation.signs 8 0x5183a041403153a8a38597a14381a37195a8))).map Grid.toRows)
private def box17503_12_gram239_run8 : Option (Grid 11) := box17503_12_gram239_run8Rows.map Grid.ofRows
private theorem box17503_12_gram239_run8_eq : (box17503_12_gram239_run0.bind (run row17503Orientation.signs 8 0x5183a041403153a8a38597a14381a37195a8)) = box17503_12_gram239_run8 := by decide +kernel

private def box17503_12_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram239_run8.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_12_gram239_run16 : Option (Grid 11) := box17503_12_gram239_run16Rows.map Grid.ofRows
private theorem box17503_12_gram239_run16_eq : (box17503_12_gram239_run8.bind (run row17503Orientation.signs 1 0x5183)) = box17503_12_gram239_run16 := by decide +kernel

private theorem box17503_12_gram239_run : box17503_12_gram238_left.bind (run row17503Orientation.signs 17 0x5183a041403153a8a38597a14381a37195a853a891a8a385718387a184a190a1a981) = box17503_12_gram239_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x5183a041403153a8a38597a14381a37195a853a891a8a385718387a184a190a1a981 box17503_12_gram239_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x5183a041403153a8a38597a14381a37195a8 box17503_12_gram239_run8_eq (box17503_12_gram239_run16_eq))

private def box17503_12_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram239_run16 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram239_left : Option (Grid 11) := box17503_12_gram239_leftRows.map Grid.ofRows
private theorem box17503_12_gram239_left_eq : splitChild? row17503Orientation.signs box17503_12_gram239_run16 0 0 1 8 (139477666303064) false = box17503_12_gram239_left := by decide +kernel

private def box17503_12_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram239_run16 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram239_right : Option (Grid 11) := box17503_12_gram239_rightRows.map Grid.ofRows
private theorem box17503_12_gram239_right_eq : splitChild? row17503Orientation.signs box17503_12_gram239_run16 0 0 1 8 (139477666303064) true = box17503_12_gram239_right := by decide +kernel

private def box17503_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram239_left.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271321072964296927692a1725142a0a980218064a975a14381a04121a0a98051a8518384a1a081908140818031))).map Grid.toRows)
private def box17503_12_gram240_run0 : Option (Grid 11) := box17503_12_gram240_run0Rows.map Grid.ofRows
private theorem box17503_12_gram240_run0_eq : (box17503_12_gram239_left.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271321072964296927692a1725142a0a980218064a975a14381a04121a0a98051a8518384a1a081908140818031)) = box17503_12_gram240_run0 := by decide +kernel

private def box17503_12_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram240_run0.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271321072964296927692a1725142a0a980218064a975a14381a04121a0))).map Grid.toRows)
private def box17503_12_gram240_run8 : Option (Grid 11) := box17503_12_gram240_run8Rows.map Grid.ofRows
private theorem box17503_12_gram240_run8_eq : (box17503_12_gram240_run0.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271321072964296927692a1725142a0a980218064a975a14381a04121a0)) = box17503_12_gram240_run8 := by decide +kernel

private def box17503_12_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram240_run8.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271321072964296927692a17251))).map Grid.toRows)
private def box17503_12_gram240_run16 : Option (Grid 11) := box17503_12_gram240_run16Rows.map Grid.ofRows
private theorem box17503_12_gram240_run16_eq : (box17503_12_gram240_run8.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a271321072964296927692a17251)) = box17503_12_gram240_run16 := by decide +kernel

private def box17503_12_gram240_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram240_run16.bind (run row17503Orientation.signs 3 0x82a5a2858243))).map Grid.toRows)
private def box17503_12_gram240_run24 : Option (Grid 11) := box17503_12_gram240_run24Rows.map Grid.ofRows
private theorem box17503_12_gram240_run24_eq : (box17503_12_gram240_run16.bind (run row17503Orientation.signs 3 0x82a5a2858243)) = box17503_12_gram240_run24 := by decide +kernel

private theorem box17503_12_gram240_run : box17503_12_gram239_left.bind (run row17503Orientation.signs 27 0x82a5a285824342a1a271321072964296927692a1725142a0a980218064a975a14381a04121a0a98051a8518384a1a081908140818031) = box17503_12_gram240_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x82a5a285824342a1a271321072964296927692a1725142a0a980218064a975a14381a04121a0a98051a8518384a1a081908140818031 box17503_12_gram240_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x82a5a285824342a1a271321072964296927692a1725142a0a980218064a975a14381a04121a0 box17503_12_gram240_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x82a5a285824342a1a271321072964296927692a17251 box17503_12_gram240_run16_eq (box17503_12_gram240_run24_eq)))

def box17503_12_gram240 : Tree 11 := .close 27 0x82a5a285824342a1a271321072964296927692a1725142a0a980218064a975a14381a04121a0a98051a8518384a1a081908140818031
private theorem box17503_12_gram240_checked : box17503_12_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram239_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram240_run (by decide +kernel)

private def box17503_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram239_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a2717251823121803210a39851987296954397a175a154a192a193814381a94121a053a891a851a8718387a184a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram241_run0 : Option (Grid 11) := box17503_12_gram241_run0Rows.map Grid.ofRows
private theorem box17503_12_gram241_run0_eq : (box17503_12_gram239_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a2717251823121803210a39851987296954397a175a154a192a193814381a94121a053a891a851a8718387a184a1a381a0818031)) = box17503_12_gram241_run0 := by decide +kernel

private def box17503_12_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram241_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a2717251823121803210a39851987296954397a175a154a192a193814381a94121a053a8))).map Grid.toRows)
private def box17503_12_gram241_run8 : Option (Grid 11) := box17503_12_gram241_run8Rows.map Grid.ofRows
private theorem box17503_12_gram241_run8_eq : (box17503_12_gram241_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a2717251823121803210a39851987296954397a175a154a192a193814381a94121a053a8)) = box17503_12_gram241_run8 := by decide +kernel

private def box17503_12_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram241_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a2717251823121803210a39851987296954397a1))).map Grid.toRows)
private def box17503_12_gram241_run16 : Option (Grid 11) := box17503_12_gram241_run16Rows.map Grid.ofRows
private theorem box17503_12_gram241_run16_eq : (box17503_12_gram241_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a2717251823121803210a39851987296954397a1)) = box17503_12_gram241_run16 := by decide +kernel

private def box17503_12_gram241_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram241_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a2717251))).map Grid.toRows)
private def box17503_12_gram241_run24 : Option (Grid 11) := box17503_12_gram241_run24Rows.map Grid.ofRows
private theorem box17503_12_gram241_run24_eq : (box17503_12_gram241_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a2717251)) = box17503_12_gram241_run24 := by decide +kernel

private def box17503_12_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram241_run24.bind (run row17503Orientation.signs 3 0x321021a932a8))).map Grid.toRows)
private def box17503_12_gram241_run32 : Option (Grid 11) := box17503_12_gram241_run32Rows.map Grid.ofRows
private theorem box17503_12_gram241_run32_eq : (box17503_12_gram241_run24.bind (run row17503Orientation.signs 3 0x321021a932a8)) = box17503_12_gram241_run32 := by decide +kernel

private theorem box17503_12_gram241_run : box17503_12_gram239_right.bind (run row17503Orientation.signs 35 0x321021a932a821a77296927682a5a28592a1a2717251823121803210a39851987296954397a175a154a192a193814381a94121a053a891a851a8718387a184a1a381a0818031) = box17503_12_gram241_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321021a932a821a77296927682a5a28592a1a2717251823121803210a39851987296954397a175a154a192a193814381a94121a053a891a851a8718387a184a1a381a0818031 box17503_12_gram241_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321021a932a821a77296927682a5a28592a1a2717251823121803210a39851987296954397a175a154a192a193814381a94121a053a8 box17503_12_gram241_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a932a821a77296927682a5a28592a1a2717251823121803210a39851987296954397a1 box17503_12_gram241_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a932a821a77296927682a5a28592a1a2717251 box17503_12_gram241_run24_eq (box17503_12_gram241_run32_eq))))

def box17503_12_gram241 : Tree 11 := .close 35 0x321021a932a821a77296927682a5a28592a1a2717251823121803210a39851987296954397a175a154a192a193814381a94121a053a891a851a8718387a184a1a381a0818031
private theorem box17503_12_gram241_checked : box17503_12_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram239_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram241_run (by decide +kernel)

def box17503_12_gram239 : Tree 11 := .split 17 0x5183a041403153a8a38597a14381a37195a853a891a8a385718387a184a190a1a981 1 8 (139477666303064) box17503_12_gram240 box17503_12_gram241
private theorem box17503_12_gram239_checked : box17503_12_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram238_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram239_run box17503_12_gram239_left_eq box17503_12_gram239_right_eq box17503_12_gram240_checked box17503_12_gram241_checked

private def box17503_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram238_right.bind (run row17503Orientation.signs 3 0x90a1a94195a8))).map Grid.toRows)
private def box17503_12_gram242_run0 : Option (Grid 11) := box17503_12_gram242_run0Rows.map Grid.ofRows
private theorem box17503_12_gram242_run0_eq : (box17503_12_gram238_right.bind (run row17503Orientation.signs 3 0x90a1a94195a8)) = box17503_12_gram242_run0 := by decide +kernel

private theorem box17503_12_gram242_run : box17503_12_gram238_right.bind (run row17503Orientation.signs 3 0x90a1a94195a8) = box17503_12_gram242_run0 :=
  box17503_12_gram242_run0_eq

private def box17503_12_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram242_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram242_left : Option (Grid 11) := box17503_12_gram242_leftRows.map Grid.ofRows
private theorem box17503_12_gram242_left_eq : splitChild? row17503Orientation.signs box17503_12_gram242_run0 0 0 1 8 (139477666303064) false = box17503_12_gram242_left := by decide +kernel

private def box17503_12_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram242_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram242_right : Option (Grid 11) := box17503_12_gram242_rightRows.map Grid.ofRows
private theorem box17503_12_gram242_right_eq : splitChild? row17503Orientation.signs box17503_12_gram242_run0 0 0 1 8 (139477666303064) true = box17503_12_gram242_right := by decide +kernel

private def box17503_12_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram242_left.bind (run row17503Orientation.signs 8 0x6372634272a142a14381328132a721a772964296927682a5a28592a172a182a021a06480a285605282a042a0a98050a897a1a0814081a031a98084a1a38190818031))).map Grid.toRows)
private def box17503_12_gram243_run0 : Option (Grid 11) := box17503_12_gram243_run0Rows.map Grid.ofRows
private theorem box17503_12_gram243_run0_eq : (box17503_12_gram242_left.bind (run row17503Orientation.signs 8 0x6372634272a142a14381328132a721a772964296927682a5a28592a172a182a021a06480a285605282a042a0a98050a897a1a0814081a031a98084a1a38190818031)) = box17503_12_gram243_run0 := by decide +kernel

private def box17503_12_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram243_run0.bind (run row17503Orientation.signs 8 0x6372634272a142a14381328132a721a772964296927682a5a28592a172a182a021a06480a285605282a042a0a98050a897a1))).map Grid.toRows)
private def box17503_12_gram243_run8 : Option (Grid 11) := box17503_12_gram243_run8Rows.map Grid.ofRows
private theorem box17503_12_gram243_run8_eq : (box17503_12_gram243_run0.bind (run row17503Orientation.signs 8 0x6372634272a142a14381328132a721a772964296927682a5a28592a172a182a021a06480a285605282a042a0a98050a897a1)) = box17503_12_gram243_run8 := by decide +kernel

private def box17503_12_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram243_run8.bind (run row17503Orientation.signs 8 0x6372634272a142a14381328132a721a772964296927682a5a28592a172a182a021a0))).map Grid.toRows)
private def box17503_12_gram243_run16 : Option (Grid 11) := box17503_12_gram243_run16Rows.map Grid.ofRows
private theorem box17503_12_gram243_run16_eq : (box17503_12_gram243_run8.bind (run row17503Orientation.signs 8 0x6372634272a142a14381328132a721a772964296927682a5a28592a172a182a021a0)) = box17503_12_gram243_run16 := by decide +kernel

private def box17503_12_gram243_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram243_run16.bind (run row17503Orientation.signs 8 0x6372634272a142a14381328132a721a77296))).map Grid.toRows)
private def box17503_12_gram243_run24 : Option (Grid 11) := box17503_12_gram243_run24Rows.map Grid.ofRows
private theorem box17503_12_gram243_run24_eq : (box17503_12_gram243_run16.bind (run row17503Orientation.signs 8 0x6372634272a142a14381328132a721a77296)) = box17503_12_gram243_run24 := by decide +kernel

private def box17503_12_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram243_run24.bind (run row17503Orientation.signs 1 0x6372))).map Grid.toRows)
private def box17503_12_gram243_run32 : Option (Grid 11) := box17503_12_gram243_run32Rows.map Grid.ofRows
private theorem box17503_12_gram243_run32_eq : (box17503_12_gram243_run24.bind (run row17503Orientation.signs 1 0x6372)) = box17503_12_gram243_run32 := by decide +kernel

private theorem box17503_12_gram243_run : box17503_12_gram242_left.bind (run row17503Orientation.signs 33 0x6372634272a142a14381328132a721a772964296927682a5a28592a172a182a021a06480a285605282a042a0a98050a897a1a0814081a031a98084a1a38190818031) = box17503_12_gram243_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x6372634272a142a14381328132a721a772964296927682a5a28592a172a182a021a06480a285605282a042a0a98050a897a1a0814081a031a98084a1a38190818031 box17503_12_gram243_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x6372634272a142a14381328132a721a772964296927682a5a28592a172a182a021a06480a285605282a042a0a98050a897a1 box17503_12_gram243_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x6372634272a142a14381328132a721a772964296927682a5a28592a172a182a021a0 box17503_12_gram243_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x6372634272a142a14381328132a721a77296 box17503_12_gram243_run24_eq (box17503_12_gram243_run32_eq))))

def box17503_12_gram243 : Tree 11 := .close 33 0x6372634272a142a14381328132a721a772964296927682a5a28592a172a182a021a06480a285605282a042a0a98050a897a1a0814081a031a98084a1a38190818031
private theorem box17503_12_gram243_checked : box17503_12_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram242_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram243_run (by decide +kernel)

private def box17503_12_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram242_right.bind (run row17503Orientation.signs 8 0xa04140314381908191a87483718387a184a18031))).map Grid.toRows)
private def box17503_12_gram244_run0 : Option (Grid 11) := box17503_12_gram244_run0Rows.map Grid.ofRows
private theorem box17503_12_gram244_run0_eq : (box17503_12_gram242_right.bind (run row17503Orientation.signs 8 0xa04140314381908191a87483718387a184a18031)) = box17503_12_gram244_run0 := by decide +kernel

private def box17503_12_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram244_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_12_gram244_run8 : Option (Grid 11) := box17503_12_gram244_run8Rows.map Grid.ofRows
private theorem box17503_12_gram244_run8_eq : (box17503_12_gram244_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_12_gram244_run8 := by decide +kernel

private theorem box17503_12_gram244_run : box17503_12_gram242_right.bind (run row17503Orientation.signs 10 0xa04140314381908191a87483718387a184a18031) = box17503_12_gram244_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa04140314381908191a87483718387a184a18031 box17503_12_gram244_run0_eq (box17503_12_gram244_run8_eq)

private def box17503_12_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram244_run8 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram244_left : Option (Grid 11) := box17503_12_gram244_leftRows.map Grid.ofRows
private theorem box17503_12_gram244_left_eq : splitChild? row17503Orientation.signs box17503_12_gram244_run8 0 0 1 10 (94175265809088) false = box17503_12_gram244_left := by decide +kernel

private def box17503_12_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram244_run8 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram244_right : Option (Grid 11) := box17503_12_gram244_rightRows.map Grid.ofRows
private theorem box17503_12_gram244_right_eq : splitChild? row17503Orientation.signs box17503_12_gram244_run8 0 0 1 10 (94175265809088) true = box17503_12_gram244_right := by decide +kernel

private def box17503_12_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram244_left.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a872964296927682a5718387a192a172a142a1a25142a021a0a980512051a850a864a787a397a174a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram245_run0 : Option (Grid 11) := box17503_12_gram245_run0Rows.map Grid.ofRows
private theorem box17503_12_gram245_run0_eq : (box17503_12_gram244_left.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a872964296927682a5718387a192a172a142a1a25142a021a0a980512051a850a864a787a397a174a140a1a381a081)) = box17503_12_gram245_run0 := by decide +kernel

private def box17503_12_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram245_run0.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a872964296927682a5718387a192a172a142a1a25142a021a0a980512051a8))).map Grid.toRows)
private def box17503_12_gram245_run8 : Option (Grid 11) := box17503_12_gram245_run8Rows.map Grid.ofRows
private theorem box17503_12_gram245_run8_eq : (box17503_12_gram245_run0.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a872964296927682a5718387a192a172a142a1a25142a021a0a980512051a8)) = box17503_12_gram245_run8 := by decide +kernel

private def box17503_12_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram245_run8.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a872964296927682a5718387a192a1))).map Grid.toRows)
private def box17503_12_gram245_run16 : Option (Grid 11) := box17503_12_gram245_run16Rows.map Grid.ofRows
private theorem box17503_12_gram245_run16_eq : (box17503_12_gram245_run8.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a872964296927682a5718387a192a1)) = box17503_12_gram245_run16 := by decide +kernel

private def box17503_12_gram245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram245_run16.bind (run row17503Orientation.signs 5 0x52a1a271a25121808240))).map Grid.toRows)
private def box17503_12_gram245_run24 : Option (Grid 11) := box17503_12_gram245_run24Rows.map Grid.ofRows
private theorem box17503_12_gram245_run24_eq : (box17503_12_gram245_run16.bind (run row17503Orientation.signs 5 0x52a1a271a25121808240)) = box17503_12_gram245_run24 := by decide +kernel

private theorem box17503_12_gram245_run : box17503_12_gram244_left.bind (run row17503Orientation.signs 29 0x52a1a271a2512180824051a872964296927682a5718387a192a172a142a1a25142a021a0a980512051a850a864a787a397a174a140a1a381a081) = box17503_12_gram245_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x52a1a271a2512180824051a872964296927682a5718387a192a172a142a1a25142a021a0a980512051a850a864a787a397a174a140a1a381a081 box17503_12_gram245_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x52a1a271a2512180824051a872964296927682a5718387a192a172a142a1a25142a021a0a980512051a8 box17503_12_gram245_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x52a1a271a2512180824051a872964296927682a5718387a192a1 box17503_12_gram245_run16_eq (box17503_12_gram245_run24_eq)))

def box17503_12_gram245 : Tree 11 := .close 29 0x52a1a271a2512180824051a872964296927682a5718387a192a172a142a1a25142a021a0a980512051a850a864a787a397a174a140a1a381a081
private theorem box17503_12_gram245_checked : box17503_12_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram244_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram245_run (by decide +kernel)

private def box17503_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram244_right.bind (run row17503Orientation.signs 8 0x219882a721a77296927687a582a5a28592a1a271a2517251823175212180321051987296954397a175a154a192a193814381a94121a0512053a891a851a850a891a4718387a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram246_run0 : Option (Grid 11) := box17503_12_gram246_run0Rows.map Grid.ofRows
private theorem box17503_12_gram246_run0_eq : (box17503_12_gram244_right.bind (run row17503Orientation.signs 8 0x219882a721a77296927687a582a5a28592a1a271a2517251823175212180321051987296954397a175a154a192a193814381a94121a0512053a891a851a850a891a4718387a184a1a381a081)) = box17503_12_gram246_run0 := by decide +kernel

private def box17503_12_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram246_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927687a582a5a28592a1a271a2517251823175212180321051987296954397a175a154a192a193814381a94121a0512053a891a8))).map Grid.toRows)
private def box17503_12_gram246_run8 : Option (Grid 11) := box17503_12_gram246_run8Rows.map Grid.ofRows
private theorem box17503_12_gram246_run8_eq : (box17503_12_gram246_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927687a582a5a28592a1a271a2517251823175212180321051987296954397a175a154a192a193814381a94121a0512053a891a8)) = box17503_12_gram246_run8 := by decide +kernel

private def box17503_12_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram246_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927687a582a5a28592a1a271a2517251823175212180321051987296954397a175a154a1))).map Grid.toRows)
private def box17503_12_gram246_run16 : Option (Grid 11) := box17503_12_gram246_run16Rows.map Grid.ofRows
private theorem box17503_12_gram246_run16_eq : (box17503_12_gram246_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927687a582a5a28592a1a271a2517251823175212180321051987296954397a175a154a1)) = box17503_12_gram246_run16 := by decide +kernel

private def box17503_12_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram246_run16.bind (run row17503Orientation.signs 8 0x219882a721a77296927687a582a5a28592a1a271a251725182317521))).map Grid.toRows)
private def box17503_12_gram246_run24 : Option (Grid 11) := box17503_12_gram246_run24Rows.map Grid.ofRows
private theorem box17503_12_gram246_run24_eq : (box17503_12_gram246_run16.bind (run row17503Orientation.signs 8 0x219882a721a77296927687a582a5a28592a1a271a251725182317521)) = box17503_12_gram246_run24 := by decide +kernel

private def box17503_12_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram246_run24.bind (run row17503Orientation.signs 6 0x219882a721a77296927687a5))).map Grid.toRows)
private def box17503_12_gram246_run32 : Option (Grid 11) := box17503_12_gram246_run32Rows.map Grid.ofRows
private theorem box17503_12_gram246_run32_eq : (box17503_12_gram246_run24.bind (run row17503Orientation.signs 6 0x219882a721a77296927687a5)) = box17503_12_gram246_run32 := by decide +kernel

private theorem box17503_12_gram246_run : box17503_12_gram244_right.bind (run row17503Orientation.signs 38 0x219882a721a77296927687a582a5a28592a1a271a2517251823175212180321051987296954397a175a154a192a193814381a94121a0512053a891a851a850a891a4718387a184a1a381a081) = box17503_12_gram246_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x219882a721a77296927687a582a5a28592a1a271a2517251823175212180321051987296954397a175a154a192a193814381a94121a0512053a891a851a850a891a4718387a184a1a381a081 box17503_12_gram246_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x219882a721a77296927687a582a5a28592a1a271a2517251823175212180321051987296954397a175a154a192a193814381a94121a0512053a891a8 box17503_12_gram246_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x219882a721a77296927687a582a5a28592a1a271a2517251823175212180321051987296954397a175a154a1 box17503_12_gram246_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x219882a721a77296927687a582a5a28592a1a271a251725182317521 box17503_12_gram246_run24_eq (box17503_12_gram246_run32_eq))))

def box17503_12_gram246 : Tree 11 := .close 38 0x219882a721a77296927687a582a5a28592a1a271a2517251823175212180321051987296954397a175a154a192a193814381a94121a0512053a891a851a850a891a4718387a184a1a381a081
private theorem box17503_12_gram246_checked : box17503_12_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram244_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram246_run (by decide +kernel)

def box17503_12_gram244 : Tree 11 := .split 10 0xa04140314381908191a87483718387a184a18031 1 10 (94175265809088) box17503_12_gram245 box17503_12_gram246
private theorem box17503_12_gram244_checked : box17503_12_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram242_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram244_run box17503_12_gram244_left_eq box17503_12_gram244_right_eq box17503_12_gram245_checked box17503_12_gram246_checked

def box17503_12_gram242 : Tree 11 := .split 3 0x90a1a94195a8 1 8 (139477666303064) box17503_12_gram243 box17503_12_gram244
private theorem box17503_12_gram242_checked : box17503_12_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram238_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram242_run box17503_12_gram242_left_eq box17503_12_gram242_right_eq box17503_12_gram243_checked box17503_12_gram244_checked

def box17503_12_gram238 : Tree 11 := .split 9 0xa0414031438191a891a4718387a184a1a081 8 10 (-162524551325044) box17503_12_gram239 box17503_12_gram242
private theorem box17503_12_gram238_checked : box17503_12_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram230_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram238_run box17503_12_gram238_left_eq box17503_12_gram238_right_eq box17503_12_gram239_checked box17503_12_gram242_checked

def box17503_12_gram230 : Tree 11 := .split 4 0x9083938191a88031 1 10 (87961694398547) box17503_12_gram231 box17503_12_gram238
private theorem box17503_12_gram230_checked : box17503_12_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram214_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram230_run box17503_12_gram230_left_eq box17503_12_gram230_right_eq box17503_12_gram231_checked box17503_12_gram238_checked

def box17503_12_gram214 : Tree 11 := .split 2 0x82a5a285 1 8 (127412003606019) box17503_12_gram215 box17503_12_gram230
theorem box17503_12_gram214_checked : box17503_12_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram198_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram214_run box17503_12_gram214_left_eq box17503_12_gram214_right_eq box17503_12_gram215_checked box17503_12_gram230_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

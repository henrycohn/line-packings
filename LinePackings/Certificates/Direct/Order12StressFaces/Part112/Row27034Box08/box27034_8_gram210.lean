module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

/-! # Gram checks for row 27034 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_8_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram209_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_8_gram210_run0 : Option (Grid 12) := box27034_8_gram210_run0Rows.map Grid.ofRows
private theorem box27034_8_gram210_run0_eq : (box27034_8_gram209_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_8_gram210_run0 := by decide +kernel

private theorem box27034_8_gram210_run : box27034_8_gram209_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_8_gram210_run0 :=
  box27034_8_gram210_run0_eq

private def box27034_8_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram210_run0 0 0 0 11 (65818790487638) false).map Grid.toRows)
private def box27034_8_gram210_left : Option (Grid 12) := box27034_8_gram210_leftRows.map Grid.ofRows
private theorem box27034_8_gram210_left_eq : splitChild? row27034Orientation.signs box27034_8_gram210_run0 0 0 0 11 (65818790487638) false = box27034_8_gram210_left := by decide +kernel

private def box27034_8_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram210_run0 0 0 0 11 (65818790487638) true).map Grid.toRows)
private def box27034_8_gram210_right : Option (Grid 12) := box27034_8_gram210_rightRows.map Grid.ofRows
private theorem box27034_8_gram210_right_eq : splitChild? row27034Orientation.signs box27034_8_gram210_run0 0 0 0 11 (65818790487638) true = box27034_8_gram210_right := by decide +kernel

private theorem box27034_8_gram211_run : box27034_8_gram210_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram210_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram210_left

private def box27034_8_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram210_left 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box27034_8_gram211_left : Option (Grid 12) := box27034_8_gram211_leftRows.map Grid.ofRows
private theorem box27034_8_gram211_left_eq : splitChild? row27034Orientation.signs box27034_8_gram210_left 0 0 0 6 (160892363325204) false = box27034_8_gram211_left := by decide +kernel

private def box27034_8_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram210_left 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box27034_8_gram211_right : Option (Grid 12) := box27034_8_gram211_rightRows.map Grid.ofRows
private theorem box27034_8_gram211_right_eq : splitChild? row27034Orientation.signs box27034_8_gram210_left 0 0 0 6 (160892363325204) true = box27034_8_gram211_right := by decide +kernel

private def box27034_8_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram211_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_8_gram212_run0 : Option (Grid 12) := box27034_8_gram212_run0Rows.map Grid.ofRows
private theorem box27034_8_gram212_run0_eq : (box27034_8_gram211_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_8_gram212_run0 := by decide +kernel

private theorem box27034_8_gram212_run : box27034_8_gram211_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_8_gram212_run0 :=
  box27034_8_gram212_run0_eq

private def box27034_8_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram212_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram212_left : Option (Grid 12) := box27034_8_gram212_leftRows.map Grid.ofRows
private theorem box27034_8_gram212_left_eq : splitChild? row27034Orientation.signs box27034_8_gram212_run0 0 0 4 6 (-160892363325204) false = box27034_8_gram212_left := by decide +kernel

private def box27034_8_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram212_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram212_right : Option (Grid 12) := box27034_8_gram212_rightRows.map Grid.ofRows
private theorem box27034_8_gram212_right_eq : splitChild? row27034Orientation.signs box27034_8_gram212_run0 0 0 4 6 (-160892363325204) true = box27034_8_gram212_right := by decide +kernel

private def box27034_8_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram212_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_8_gram213_run0 : Option (Grid 12) := box27034_8_gram213_run0Rows.map Grid.ofRows
private theorem box27034_8_gram213_run0_eq : (box27034_8_gram212_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_8_gram213_run0 := by decide +kernel

private theorem box27034_8_gram213_run : box27034_8_gram212_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_8_gram213_run0 :=
  box27034_8_gram213_run0_eq

private def box27034_8_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram213_run0 0 0 0 11 (42269787852093) false).map Grid.toRows)
private def box27034_8_gram213_left : Option (Grid 12) := box27034_8_gram213_leftRows.map Grid.ofRows
private theorem box27034_8_gram213_left_eq : splitChild? row27034Orientation.signs box27034_8_gram213_run0 0 0 0 11 (42269787852093) false = box27034_8_gram213_left := by decide +kernel

private def box27034_8_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram213_run0 0 0 0 11 (42269787852093) true).map Grid.toRows)
private def box27034_8_gram213_right : Option (Grid 12) := box27034_8_gram213_rightRows.map Grid.ofRows
private theorem box27034_8_gram213_right_eq : splitChild? row27034Orientation.signs box27034_8_gram213_run0 0 0 0 11 (42269787852093) true = box27034_8_gram213_right := by decide +kernel

private def box27034_8_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram213_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_8_gram214_run0 : Option (Grid 12) := box27034_8_gram214_run0Rows.map Grid.ofRows
private theorem box27034_8_gram214_run0_eq : (box27034_8_gram213_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_8_gram214_run0 := by decide +kernel

private theorem box27034_8_gram214_run : box27034_8_gram213_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_8_gram214_run0 :=
  box27034_8_gram214_run0_eq

private def box27034_8_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram214_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram214_left : Option (Grid 12) := box27034_8_gram214_leftRows.map Grid.ofRows
private theorem box27034_8_gram214_left_eq : splitChild? row27034Orientation.signs box27034_8_gram214_run0 0 0 0 6 (137782141837352) false = box27034_8_gram214_left := by decide +kernel

private def box27034_8_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram214_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram214_right : Option (Grid 12) := box27034_8_gram214_rightRows.map Grid.ofRows
private theorem box27034_8_gram214_right_eq : splitChild? row27034Orientation.signs box27034_8_gram214_run0 0 0 0 6 (137782141837352) true = box27034_8_gram214_right := by decide +kernel

private def box27034_8_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram214_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_8_gram215_run0 : Option (Grid 12) := box27034_8_gram215_run0Rows.map Grid.ofRows
private theorem box27034_8_gram215_run0_eq : (box27034_8_gram214_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_8_gram215_run0 := by decide +kernel

private theorem box27034_8_gram215_run : box27034_8_gram214_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_8_gram215_run0 :=
  box27034_8_gram215_run0_eq

private def box27034_8_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram215_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram215_left : Option (Grid 12) := box27034_8_gram215_leftRows.map Grid.ofRows
private theorem box27034_8_gram215_left_eq : splitChild? row27034Orientation.signs box27034_8_gram215_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram215_left := by decide +kernel

private def box27034_8_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram215_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram215_right : Option (Grid 12) := box27034_8_gram215_rightRows.map Grid.ofRows
private theorem box27034_8_gram215_right_eq : splitChild? row27034Orientation.signs box27034_8_gram215_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram215_right := by decide +kernel

private def box27034_8_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram215_left.bind (run row27034Orientation.signs 8 0xb094906292b0b96090b4b9649063b460))).map Grid.toRows)
private def box27034_8_gram216_run0 : Option (Grid 12) := box27034_8_gram216_run0Rows.map Grid.ofRows
private theorem box27034_8_gram216_run0_eq : (box27034_8_gram215_left.bind (run row27034Orientation.signs 8 0xb094906292b0b96090b4b9649063b460)) = box27034_8_gram216_run0 := by decide +kernel

private theorem box27034_8_gram216_run : box27034_8_gram215_left.bind (run row27034Orientation.signs 8 0xb094906292b0b96090b4b9649063b460) = box27034_8_gram216_run0 :=
  box27034_8_gram216_run0_eq

def box27034_8_gram216 : Tree 12 := .close 8 0xb094906292b0b96090b4b9649063b460
private theorem box27034_8_gram216_checked : box27034_8_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram215_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram216_run (by decide +kernel)

private def box27034_8_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram215_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340))).map Grid.toRows)
private def box27034_8_gram217_run0 : Option (Grid 12) := box27034_8_gram217_run0Rows.map Grid.ofRows
private theorem box27034_8_gram217_run0_eq : (box27034_8_gram215_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340)) = box27034_8_gram217_run0 := by decide +kernel

private theorem box27034_8_gram217_run : box27034_8_gram215_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340) = box27034_8_gram217_run0 :=
  box27034_8_gram217_run0_eq

def box27034_8_gram217 : Tree 12 := .close 9 0x9064906292b0b96090b4b9649063b4606340
private theorem box27034_8_gram217_checked : box27034_8_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram215_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram217_run (by decide +kernel)

def box27034_8_gram215 : Tree 12 := .split 1 0xb260 4 6 (-184002584813056) box27034_8_gram216 box27034_8_gram217
private theorem box27034_8_gram215_checked : box27034_8_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram214_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram215_run box27034_8_gram215_left_eq box27034_8_gram215_right_eq box27034_8_gram216_checked box27034_8_gram217_checked

private def box27034_8_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram214_right.bind (run row27034Orientation.signs 11 0xb420429692b0906292b690b4b9649063b460b2606340))).map Grid.toRows)
private def box27034_8_gram218_run0 : Option (Grid 12) := box27034_8_gram218_run0Rows.map Grid.ofRows
private theorem box27034_8_gram218_run0_eq : (box27034_8_gram214_right.bind (run row27034Orientation.signs 11 0xb420429692b0906292b690b4b9649063b460b2606340)) = box27034_8_gram218_run0 := by decide +kernel

private theorem box27034_8_gram218_run : box27034_8_gram214_right.bind (run row27034Orientation.signs 11 0xb420429692b0906292b690b4b9649063b460b2606340) = box27034_8_gram218_run0 :=
  box27034_8_gram218_run0_eq

def box27034_8_gram218 : Tree 12 := .close 11 0xb420429692b0906292b690b4b9649063b460b2606340
private theorem box27034_8_gram218_checked : box27034_8_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram214_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram218_run (by decide +kernel)

def box27034_8_gram214 : Tree 12 := .split 1 0xb410 0 6 (137782141837352) box27034_8_gram215 box27034_8_gram218
private theorem box27034_8_gram214_checked : box27034_8_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram213_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram214_run box27034_8_gram214_left_eq box27034_8_gram214_right_eq box27034_8_gram215_checked box27034_8_gram218_checked

private def box27034_8_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram213_right.bind (run row27034Orientation.signs 2 0xb410b310))).map Grid.toRows)
private def box27034_8_gram219_run0 : Option (Grid 12) := box27034_8_gram219_run0Rows.map Grid.ofRows
private theorem box27034_8_gram219_run0_eq : (box27034_8_gram213_right.bind (run row27034Orientation.signs 2 0xb410b310)) = box27034_8_gram219_run0 := by decide +kernel

private theorem box27034_8_gram219_run : box27034_8_gram213_right.bind (run row27034Orientation.signs 2 0xb410b310) = box27034_8_gram219_run0 :=
  box27034_8_gram219_run0_eq

private def box27034_8_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram219_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram219_left : Option (Grid 12) := box27034_8_gram219_leftRows.map Grid.ofRows
private theorem box27034_8_gram219_left_eq : splitChild? row27034Orientation.signs box27034_8_gram219_run0 0 0 0 6 (137782141837352) false = box27034_8_gram219_left := by decide +kernel

private def box27034_8_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram219_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram219_right : Option (Grid 12) := box27034_8_gram219_rightRows.map Grid.ofRows
private theorem box27034_8_gram219_right_eq : splitChild? row27034Orientation.signs box27034_8_gram219_run0 0 0 0 6 (137782141837352) true = box27034_8_gram219_right := by decide +kernel

private def box27034_8_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram219_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_8_gram220_run0 : Option (Grid 12) := box27034_8_gram220_run0Rows.map Grid.ofRows
private theorem box27034_8_gram220_run0_eq : (box27034_8_gram219_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_8_gram220_run0 := by decide +kernel

private theorem box27034_8_gram220_run : box27034_8_gram219_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_8_gram220_run0 :=
  box27034_8_gram220_run0_eq

private def box27034_8_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram220_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram220_left : Option (Grid 12) := box27034_8_gram220_leftRows.map Grid.ofRows
private theorem box27034_8_gram220_left_eq : splitChild? row27034Orientation.signs box27034_8_gram220_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram220_left := by decide +kernel

private def box27034_8_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram220_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram220_right : Option (Grid 12) := box27034_8_gram220_rightRows.map Grid.ofRows
private theorem box27034_8_gram220_right_eq : splitChild? row27034Orientation.signs box27034_8_gram220_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram220_right := by decide +kernel

private def box27034_8_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram220_left.bind (run row27034Orientation.signs 14 0x3194916292b0b96090b4b9639063906221b0b140b496639463406140))).map Grid.toRows)
private def box27034_8_gram221_run0 : Option (Grid 12) := box27034_8_gram221_run0Rows.map Grid.ofRows
private theorem box27034_8_gram221_run0_eq : (box27034_8_gram220_left.bind (run row27034Orientation.signs 14 0x3194916292b0b96090b4b9639063906221b0b140b496639463406140)) = box27034_8_gram221_run0 := by decide +kernel

private theorem box27034_8_gram221_run : box27034_8_gram220_left.bind (run row27034Orientation.signs 14 0x3194916292b0b96090b4b9639063906221b0b140b496639463406140) = box27034_8_gram221_run0 :=
  box27034_8_gram221_run0_eq

def box27034_8_gram221 : Tree 12 := .close 14 0x3194916292b0b96090b4b9639063906221b0b140b496639463406140
private theorem box27034_8_gram221_checked : box27034_8_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram220_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram221_run (by decide +kernel)

private def box27034_8_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram220_right.bind (run row27034Orientation.signs 6 0x906292b090b4b9649063b460))).map Grid.toRows)
private def box27034_8_gram222_run0 : Option (Grid 12) := box27034_8_gram222_run0Rows.map Grid.ofRows
private theorem box27034_8_gram222_run0_eq : (box27034_8_gram220_right.bind (run row27034Orientation.signs 6 0x906292b090b4b9649063b460)) = box27034_8_gram222_run0 := by decide +kernel

private theorem box27034_8_gram222_run : box27034_8_gram220_right.bind (run row27034Orientation.signs 6 0x906292b090b4b9649063b460) = box27034_8_gram222_run0 :=
  box27034_8_gram222_run0_eq

def box27034_8_gram222 : Tree 12 := .close 6 0x906292b090b4b9649063b460
private theorem box27034_8_gram222_checked : box27034_8_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram220_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram222_run (by decide +kernel)

def box27034_8_gram220 : Tree 12 := .split 1 0xb260 4 6 (-184002584813056) box27034_8_gram221 box27034_8_gram222
private theorem box27034_8_gram220_checked : box27034_8_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram219_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram220_run box27034_8_gram220_left_eq box27034_8_gram220_right_eq box27034_8_gram221_checked box27034_8_gram222_checked

private def box27034_8_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram219_right.bind (run row27034Orientation.signs 21 0x32403210429692b43241423121b0b140b4203210429692b021b0b140906292b690b6b9639364b2606340))).map Grid.toRows)
private def box27034_8_gram223_run0 : Option (Grid 12) := box27034_8_gram223_run0Rows.map Grid.ofRows
private theorem box27034_8_gram223_run0_eq : (box27034_8_gram219_right.bind (run row27034Orientation.signs 21 0x32403210429692b43241423121b0b140b4203210429692b021b0b140906292b690b6b9639364b2606340)) = box27034_8_gram223_run0 := by decide +kernel

private theorem box27034_8_gram223_run : box27034_8_gram219_right.bind (run row27034Orientation.signs 21 0x32403210429692b43241423121b0b140b4203210429692b021b0b140906292b690b6b9639364b2606340) = box27034_8_gram223_run0 :=
  box27034_8_gram223_run0_eq

def box27034_8_gram223 : Tree 12 := .close 21 0x32403210429692b43241423121b0b140b4203210429692b021b0b140906292b690b6b9639364b2606340
private theorem box27034_8_gram223_checked : box27034_8_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram219_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram223_run (by decide +kernel)

def box27034_8_gram219 : Tree 12 := .split 2 0xb410b310 0 6 (137782141837352) box27034_8_gram220 box27034_8_gram223
private theorem box27034_8_gram219_checked : box27034_8_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram213_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram219_run box27034_8_gram219_left_eq box27034_8_gram219_right_eq box27034_8_gram220_checked box27034_8_gram223_checked

def box27034_8_gram213 : Tree 12 := .split 4 0x9364b49663946340 0 11 (42269787852093) box27034_8_gram214 box27034_8_gram219
private theorem box27034_8_gram213_checked : box27034_8_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram212_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram213_run box27034_8_gram213_left_eq box27034_8_gram213_right_eq box27034_8_gram214_checked box27034_8_gram219_checked

private theorem box27034_8_gram224_run : box27034_8_gram212_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram212_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram212_right

private def box27034_8_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram212_right 0 0 0 11 (42269787852093) false).map Grid.toRows)
private def box27034_8_gram224_left : Option (Grid 12) := box27034_8_gram224_leftRows.map Grid.ofRows
private theorem box27034_8_gram224_left_eq : splitChild? row27034Orientation.signs box27034_8_gram212_right 0 0 0 11 (42269787852093) false = box27034_8_gram224_left := by decide +kernel

private def box27034_8_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram212_right 0 0 0 11 (42269787852093) true).map Grid.toRows)
private def box27034_8_gram224_right : Option (Grid 12) := box27034_8_gram224_rightRows.map Grid.ofRows
private theorem box27034_8_gram224_right_eq : splitChild? row27034Orientation.signs box27034_8_gram212_right 0 0 0 11 (42269787852093) true = box27034_8_gram224_right := by decide +kernel

private def box27034_8_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram224_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_8_gram225_run0 : Option (Grid 12) := box27034_8_gram225_run0Rows.map Grid.ofRows
private theorem box27034_8_gram225_run0_eq : (box27034_8_gram224_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_8_gram225_run0 := by decide +kernel

private theorem box27034_8_gram225_run : box27034_8_gram224_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_8_gram225_run0 :=
  box27034_8_gram225_run0_eq

private def box27034_8_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram225_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram225_left : Option (Grid 12) := box27034_8_gram225_leftRows.map Grid.ofRows
private theorem box27034_8_gram225_left_eq : splitChild? row27034Orientation.signs box27034_8_gram225_run0 0 0 0 6 (137782141837352) false = box27034_8_gram225_left := by decide +kernel

private def box27034_8_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram225_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram225_right : Option (Grid 12) := box27034_8_gram225_rightRows.map Grid.ofRows
private theorem box27034_8_gram225_right_eq : splitChild? row27034Orientation.signs box27034_8_gram225_run0 0 0 0 6 (137782141837352) true = box27034_8_gram225_right := by decide +kernel

private def box27034_8_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram225_left.bind (run row27034Orientation.signs 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140))).map Grid.toRows)
private def box27034_8_gram226_run0 : Option (Grid 12) := box27034_8_gram226_run0Rows.map Grid.ofRows
private theorem box27034_8_gram226_run0_eq : (box27034_8_gram225_left.bind (run row27034Orientation.signs 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140)) = box27034_8_gram226_run0 := by decide +kernel

private theorem box27034_8_gram226_run : box27034_8_gram225_left.bind (run row27034Orientation.signs 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140) = box27034_8_gram226_run0 :=
  box27034_8_gram226_run0_eq

def box27034_8_gram226 : Tree 12 := .close 14 0x429692b3b96393646340631061b0b3403240b14042b0b460b2606140
private theorem box27034_8_gram226_checked : box27034_8_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram225_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram226_run (by decide +kernel)

private def box27034_8_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram225_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_8_gram227_run0 : Option (Grid 12) := box27034_8_gram227_run0Rows.map Grid.ofRows
private theorem box27034_8_gram227_run0_eq : (box27034_8_gram225_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_8_gram227_run0 := by decide +kernel

private theorem box27034_8_gram227_run : box27034_8_gram225_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_8_gram227_run0 :=
  box27034_8_gram227_run0_eq

private def box27034_8_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram227_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram227_left : Option (Grid 12) := box27034_8_gram227_leftRows.map Grid.ofRows
private theorem box27034_8_gram227_left_eq : splitChild? row27034Orientation.signs box27034_8_gram227_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram227_left := by decide +kernel

private def box27034_8_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram227_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram227_right : Option (Grid 12) := box27034_8_gram227_rightRows.map Grid.ofRows
private theorem box27034_8_gram227_right_eq : splitChild? row27034Orientation.signs box27034_8_gram227_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram227_right := by decide +kernel

private def box27034_8_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram227_left.bind (run row27034Orientation.signs 8 0xb0949064906292b092b690b6b964b460))).map Grid.toRows)
private def box27034_8_gram228_run0 : Option (Grid 12) := box27034_8_gram228_run0Rows.map Grid.ofRows
private theorem box27034_8_gram228_run0_eq : (box27034_8_gram227_left.bind (run row27034Orientation.signs 8 0xb0949064906292b092b690b6b964b460)) = box27034_8_gram228_run0 := by decide +kernel

private theorem box27034_8_gram228_run : box27034_8_gram227_left.bind (run row27034Orientation.signs 8 0xb0949064906292b092b690b6b964b460) = box27034_8_gram228_run0 :=
  box27034_8_gram228_run0_eq

def box27034_8_gram228 : Tree 12 := .close 8 0xb0949064906292b092b690b6b964b460
private theorem box27034_8_gram228_checked : box27034_8_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram227_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram228_run (by decide +kernel)

private def box27034_8_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram227_right.bind (run row27034Orientation.signs 5 0x62404296926442b0b460))).map Grid.toRows)
private def box27034_8_gram229_run0 : Option (Grid 12) := box27034_8_gram229_run0Rows.map Grid.ofRows
private theorem box27034_8_gram229_run0_eq : (box27034_8_gram227_right.bind (run row27034Orientation.signs 5 0x62404296926442b0b460)) = box27034_8_gram229_run0 := by decide +kernel

private theorem box27034_8_gram229_run : box27034_8_gram227_right.bind (run row27034Orientation.signs 5 0x62404296926442b0b460) = box27034_8_gram229_run0 :=
  box27034_8_gram229_run0_eq

def box27034_8_gram229 : Tree 12 := .close 5 0x62404296926442b0b460
private theorem box27034_8_gram229_checked : box27034_8_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram227_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram229_run (by decide +kernel)

def box27034_8_gram227 : Tree 12 := .split 1 0xb260 4 6 (-137782141837352) box27034_8_gram228 box27034_8_gram229
private theorem box27034_8_gram227_checked : box27034_8_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram225_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram227_run box27034_8_gram227_left_eq box27034_8_gram227_right_eq box27034_8_gram228_checked box27034_8_gram229_checked

def box27034_8_gram225 : Tree 12 := .split 1 0xb410 0 6 (137782141837352) box27034_8_gram226 box27034_8_gram227
private theorem box27034_8_gram225_checked : box27034_8_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram224_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram225_run box27034_8_gram225_left_eq box27034_8_gram225_right_eq box27034_8_gram226_checked box27034_8_gram227_checked

private def box27034_8_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram224_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_8_gram230_run0 : Option (Grid 12) := box27034_8_gram230_run0Rows.map Grid.ofRows
private theorem box27034_8_gram230_run0_eq : (box27034_8_gram224_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_8_gram230_run0 := by decide +kernel

private theorem box27034_8_gram230_run : box27034_8_gram224_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_8_gram230_run0 :=
  box27034_8_gram230_run0_eq

private def box27034_8_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram230_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram230_left : Option (Grid 12) := box27034_8_gram230_leftRows.map Grid.ofRows
private theorem box27034_8_gram230_left_eq : splitChild? row27034Orientation.signs box27034_8_gram230_run0 0 0 0 6 (137782141837352) false = box27034_8_gram230_left := by decide +kernel

private def box27034_8_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram230_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram230_right : Option (Grid 12) := box27034_8_gram230_rightRows.map Grid.ofRows
private theorem box27034_8_gram230_right_eq : splitChild? row27034Orientation.signs box27034_8_gram230_run0 0 0 0 6 (137782141837352) true = box27034_8_gram230_right := by decide +kernel

private def box27034_8_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram230_left.bind (run row27034Orientation.signs 16 0x429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140))).map Grid.toRows)
private def box27034_8_gram231_run0 : Option (Grid 12) := box27034_8_gram231_run0Rows.map Grid.ofRows
private theorem box27034_8_gram231_run0_eq : (box27034_8_gram230_left.bind (run row27034Orientation.signs 16 0x429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140)) = box27034_8_gram231_run0 := by decide +kernel

private theorem box27034_8_gram231_run : box27034_8_gram230_left.bind (run row27034Orientation.signs 16 0x429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140) = box27034_8_gram231_run0 :=
  box27034_8_gram231_run0_eq

def box27034_8_gram231 : Tree 12 := .close 16 0x429692b3b96363406310936461b0b3403240b140631042b0b460b26063406140
private theorem box27034_8_gram231_checked : box27034_8_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram230_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram231_run (by decide +kernel)

private def box27034_8_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram230_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_8_gram232_run0 : Option (Grid 12) := box27034_8_gram232_run0Rows.map Grid.ofRows
private theorem box27034_8_gram232_run0_eq : (box27034_8_gram230_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_8_gram232_run0 := by decide +kernel

private theorem box27034_8_gram232_run : box27034_8_gram230_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_8_gram232_run0 :=
  box27034_8_gram232_run0_eq

private def box27034_8_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram232_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram232_left : Option (Grid 12) := box27034_8_gram232_leftRows.map Grid.ofRows
private theorem box27034_8_gram232_left_eq : splitChild? row27034Orientation.signs box27034_8_gram232_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram232_left := by decide +kernel

private def box27034_8_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram232_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram232_right : Option (Grid 12) := box27034_8_gram232_rightRows.map Grid.ofRows
private theorem box27034_8_gram232_right_eq : splitChild? row27034Orientation.signs box27034_8_gram232_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram232_right := by decide +kernel

private def box27034_8_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram232_left.bind (run row27034Orientation.signs 5 0x429642b092b6b964b460))).map Grid.toRows)
private def box27034_8_gram233_run0 : Option (Grid 12) := box27034_8_gram233_run0Rows.map Grid.ofRows
private theorem box27034_8_gram233_run0_eq : (box27034_8_gram232_left.bind (run row27034Orientation.signs 5 0x429642b092b6b964b460)) = box27034_8_gram233_run0 := by decide +kernel

private theorem box27034_8_gram233_run : box27034_8_gram232_left.bind (run row27034Orientation.signs 5 0x429642b092b6b964b460) = box27034_8_gram233_run0 :=
  box27034_8_gram233_run0_eq

def box27034_8_gram233 : Tree 12 := .close 5 0x429642b092b6b964b460
private theorem box27034_8_gram233_checked : box27034_8_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram232_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram233_run (by decide +kernel)

private def box27034_8_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram232_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_8_gram234_run0 : Option (Grid 12) := box27034_8_gram234_run0Rows.map Grid.ofRows
private theorem box27034_8_gram234_run0_eq : (box27034_8_gram232_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_8_gram234_run0 := by decide +kernel

private theorem box27034_8_gram234_run : box27034_8_gram232_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_8_gram234_run0 :=
  box27034_8_gram234_run0_eq

def box27034_8_gram234 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_8_gram234_checked : box27034_8_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram232_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram234_run (by decide +kernel)

def box27034_8_gram232 : Tree 12 := .split 1 0xb260 4 6 (-137782141837352) box27034_8_gram233 box27034_8_gram234
private theorem box27034_8_gram232_checked : box27034_8_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram230_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram232_run box27034_8_gram232_left_eq box27034_8_gram232_right_eq box27034_8_gram233_checked box27034_8_gram234_checked

def box27034_8_gram230 : Tree 12 := .split 1 0xb410 0 6 (137782141837352) box27034_8_gram231 box27034_8_gram232
private theorem box27034_8_gram230_checked : box27034_8_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram224_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram230_run box27034_8_gram230_left_eq box27034_8_gram230_right_eq box27034_8_gram231_checked box27034_8_gram232_checked

def box27034_8_gram224 : Tree 12 := .split 0 0x0 0 11 (42269787852093) box27034_8_gram225 box27034_8_gram230
private theorem box27034_8_gram224_checked : box27034_8_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram212_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram224_run box27034_8_gram224_left_eq box27034_8_gram224_right_eq box27034_8_gram225_checked box27034_8_gram230_checked

def box27034_8_gram212 : Tree 12 := .split 1 0x9062 4 6 (-160892363325204) box27034_8_gram213 box27034_8_gram224
private theorem box27034_8_gram212_checked : box27034_8_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram211_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram212_run box27034_8_gram212_left_eq box27034_8_gram212_right_eq box27034_8_gram213_checked box27034_8_gram224_checked

private def box27034_8_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram211_right.bind (run row27034Orientation.signs 2 0xb1406120))).map Grid.toRows)
private def box27034_8_gram235_run0 : Option (Grid 12) := box27034_8_gram235_run0Rows.map Grid.ofRows
private theorem box27034_8_gram235_run0_eq : (box27034_8_gram211_right.bind (run row27034Orientation.signs 2 0xb1406120)) = box27034_8_gram235_run0 := by decide +kernel

private theorem box27034_8_gram235_run : box27034_8_gram211_right.bind (run row27034Orientation.signs 2 0xb1406120) = box27034_8_gram235_run0 :=
  box27034_8_gram235_run0_eq

private def box27034_8_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram235_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram235_left : Option (Grid 12) := box27034_8_gram235_leftRows.map Grid.ofRows
private theorem box27034_8_gram235_left_eq : splitChild? row27034Orientation.signs box27034_8_gram235_run0 0 0 4 6 (-160892363325204) false = box27034_8_gram235_left := by decide +kernel

private def box27034_8_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram235_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram235_right : Option (Grid 12) := box27034_8_gram235_rightRows.map Grid.ofRows
private theorem box27034_8_gram235_right_eq : splitChild? row27034Orientation.signs box27034_8_gram235_run0 0 0 4 6 (-160892363325204) true = box27034_8_gram235_right := by decide +kernel

private def box27034_8_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram235_left.bind (run row27034Orientation.signs 32 0x423032104296329693646431423192b021b0631092b64296b9649063b0629062b261643121b0b460b1406140b410631092b6b964936460b2b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140))).map Grid.toRows)
private def box27034_8_gram236_run0 : Option (Grid 12) := box27034_8_gram236_run0Rows.map Grid.ofRows
private theorem box27034_8_gram236_run0_eq : (box27034_8_gram235_left.bind (run row27034Orientation.signs 32 0x423032104296329693646431423192b021b0631092b64296b9649063b0629062b261643121b0b460b1406140b410631092b6b964936460b2b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140)) = box27034_8_gram236_run0 := by decide +kernel

private def box27034_8_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram236_run0.bind (run row27034Orientation.signs 12 0x423032104296329693646431423192b021b0631092b64296))).map Grid.toRows)
private def box27034_8_gram236_run32 : Option (Grid 12) := box27034_8_gram236_run32Rows.map Grid.ofRows
private theorem box27034_8_gram236_run32_eq : (box27034_8_gram236_run0.bind (run row27034Orientation.signs 12 0x423032104296329693646431423192b021b0631092b64296)) = box27034_8_gram236_run32 := by decide +kernel

private theorem box27034_8_gram236_run : box27034_8_gram235_left.bind (run row27034Orientation.signs 44 0x423032104296329693646431423192b021b0631092b64296b9649063b0629062b261643121b0b460b1406140b410631092b6b964936460b2b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140) = box27034_8_gram236_run32 :=
  run_from_eq row27034Orientation.signs 32 12 0x423032104296329693646431423192b021b0631092b64296b9649063b0629062b261643121b0b460b1406140b410631092b6b964936460b2b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140 box27034_8_gram236_run0_eq (box27034_8_gram236_run32_eq)

def box27034_8_gram236 : Tree 12 := .close 44 0x423032104296329693646431423192b021b0631092b64296b9649063b0629062b261643121b0b460b1406140b410631092b6b964936460b2b062b2616431b4602160b1406140b4106310639460b2b062b261b46021606140
private theorem box27034_8_gram236_checked : box27034_8_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram235_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram236_run (by decide +kernel)

private theorem box27034_8_gram237_run : box27034_8_gram235_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram235_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram235_right

private def box27034_8_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram235_right 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27034_8_gram237_left : Option (Grid 12) := box27034_8_gram237_leftRows.map Grid.ofRows
private theorem box27034_8_gram237_left_eq : splitChild? row27034Orientation.signs box27034_8_gram235_right 0 0 0 6 (184002584813056) false = box27034_8_gram237_left := by decide +kernel

private def box27034_8_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram235_right 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27034_8_gram237_right : Option (Grid 12) := box27034_8_gram237_rightRows.map Grid.ofRows
private theorem box27034_8_gram237_right_eq : splitChild? row27034Orientation.signs box27034_8_gram235_right 0 0 0 6 (184002584813056) true = box27034_8_gram237_right := by decide +kernel

private def box27034_8_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram237_left.bind (run row27034Orientation.signs 8 0x42b0b260b4104210b062b26021606140))).map Grid.toRows)
private def box27034_8_gram238_run0 : Option (Grid 12) := box27034_8_gram238_run0Rows.map Grid.ofRows
private theorem box27034_8_gram238_run0_eq : (box27034_8_gram237_left.bind (run row27034Orientation.signs 8 0x42b0b260b4104210b062b26021606140)) = box27034_8_gram238_run0 := by decide +kernel

private theorem box27034_8_gram238_run : box27034_8_gram237_left.bind (run row27034Orientation.signs 8 0x42b0b260b4104210b062b26021606140) = box27034_8_gram238_run0 :=
  box27034_8_gram238_run0_eq

private def box27034_8_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram238_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram238_left : Option (Grid 12) := box27034_8_gram238_leftRows.map Grid.ofRows
private theorem box27034_8_gram238_left_eq : splitChild? row27034Orientation.signs box27034_8_gram238_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram238_left := by decide +kernel

private def box27034_8_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram238_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram238_right : Option (Grid 12) := box27034_8_gram238_rightRows.map Grid.ofRows
private theorem box27034_8_gram238_right_eq : splitChild? row27034Orientation.signs box27034_8_gram238_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram238_right := by decide +kernel

private def box27034_8_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram238_left.bind (run row27034Orientation.signs 23 0x423032104296329692b4b964b26192314231b1402140b42042969364321092b66394b9649164b460216063406140))).map Grid.toRows)
private def box27034_8_gram239_run0 : Option (Grid 12) := box27034_8_gram239_run0Rows.map Grid.ofRows
private theorem box27034_8_gram239_run0_eq : (box27034_8_gram238_left.bind (run row27034Orientation.signs 23 0x423032104296329692b4b964b26192314231b1402140b42042969364321092b66394b9649164b460216063406140)) = box27034_8_gram239_run0 := by decide +kernel

private theorem box27034_8_gram239_run : box27034_8_gram238_left.bind (run row27034Orientation.signs 23 0x423032104296329692b4b964b26192314231b1402140b42042969364321092b66394b9649164b460216063406140) = box27034_8_gram239_run0 :=
  box27034_8_gram239_run0_eq

def box27034_8_gram239 : Tree 12 := .close 23 0x423032104296329692b4b964b26192314231b1402140b42042969364321092b66394b9649164b460216063406140
private theorem box27034_8_gram239_checked : box27034_8_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram238_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram239_run (by decide +kernel)

private def box27034_8_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram238_right.bind (run row27034Orientation.signs 9 0x624042969231321093649164216063406140))).map Grid.toRows)
private def box27034_8_gram240_run0 : Option (Grid 12) := box27034_8_gram240_run0Rows.map Grid.ofRows
private theorem box27034_8_gram240_run0_eq : (box27034_8_gram238_right.bind (run row27034Orientation.signs 9 0x624042969231321093649164216063406140)) = box27034_8_gram240_run0 := by decide +kernel

private theorem box27034_8_gram240_run : box27034_8_gram238_right.bind (run row27034Orientation.signs 9 0x624042969231321093649164216063406140) = box27034_8_gram240_run0 :=
  box27034_8_gram240_run0_eq

def box27034_8_gram240 : Tree 12 := .close 9 0x624042969231321093649164216063406140
private theorem box27034_8_gram240_checked : box27034_8_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram238_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram240_run (by decide +kernel)

def box27034_8_gram238 : Tree 12 := .split 8 0x42b0b260b4104210b062b26021606140 4 6 (-137782141837352) box27034_8_gram239 box27034_8_gram240
private theorem box27034_8_gram238_checked : box27034_8_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram237_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram238_run box27034_8_gram238_left_eq box27034_8_gram238_right_eq box27034_8_gram239_checked box27034_8_gram240_checked

private def box27034_8_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram237_right.bind (run row27034Orientation.signs 26 0x63949362923132b021b0b260b31063103210936460b2b06221b0b260b14061406310916460b2b062b261b460b160216061406120))).map Grid.toRows)
private def box27034_8_gram241_run0 : Option (Grid 12) := box27034_8_gram241_run0Rows.map Grid.ofRows
private theorem box27034_8_gram241_run0_eq : (box27034_8_gram237_right.bind (run row27034Orientation.signs 26 0x63949362923132b021b0b260b31063103210936460b2b06221b0b260b14061406310916460b2b062b261b460b160216061406120)) = box27034_8_gram241_run0 := by decide +kernel

private theorem box27034_8_gram241_run : box27034_8_gram237_right.bind (run row27034Orientation.signs 26 0x63949362923132b021b0b260b31063103210936460b2b06221b0b260b14061406310916460b2b062b261b460b160216061406120) = box27034_8_gram241_run0 :=
  box27034_8_gram241_run0_eq

def box27034_8_gram241 : Tree 12 := .close 26 0x63949362923132b021b0b260b31063103210936460b2b06221b0b260b14061406310916460b2b062b261b460b160216061406120
private theorem box27034_8_gram241_checked : box27034_8_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram237_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram241_run (by decide +kernel)

def box27034_8_gram237 : Tree 12 := .split 0 0x0 0 6 (184002584813056) box27034_8_gram238 box27034_8_gram241
private theorem box27034_8_gram237_checked : box27034_8_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram235_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram237_run box27034_8_gram237_left_eq box27034_8_gram237_right_eq box27034_8_gram238_checked box27034_8_gram241_checked

def box27034_8_gram235 : Tree 12 := .split 2 0xb1406120 4 6 (-160892363325204) box27034_8_gram236 box27034_8_gram237
private theorem box27034_8_gram235_checked : box27034_8_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram211_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram235_run box27034_8_gram235_left_eq box27034_8_gram235_right_eq box27034_8_gram236_checked box27034_8_gram237_checked

def box27034_8_gram211 : Tree 12 := .split 0 0x0 0 6 (160892363325204) box27034_8_gram212 box27034_8_gram235
private theorem box27034_8_gram211_checked : box27034_8_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram210_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram211_run box27034_8_gram211_left_eq box27034_8_gram211_right_eq box27034_8_gram212_checked box27034_8_gram235_checked

private def box27034_8_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram210_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_8_gram242_run0 : Option (Grid 12) := box27034_8_gram242_run0Rows.map Grid.ofRows
private theorem box27034_8_gram242_run0_eq : (box27034_8_gram210_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_8_gram242_run0 := by decide +kernel

private theorem box27034_8_gram242_run : box27034_8_gram210_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_8_gram242_run0 :=
  box27034_8_gram242_run0_eq

private def box27034_8_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram242_run0 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box27034_8_gram242_left : Option (Grid 12) := box27034_8_gram242_leftRows.map Grid.ofRows
private theorem box27034_8_gram242_left_eq : splitChild? row27034Orientation.signs box27034_8_gram242_run0 0 0 0 6 (160892363325204) false = box27034_8_gram242_left := by decide +kernel

private def box27034_8_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram242_run0 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box27034_8_gram242_right : Option (Grid 12) := box27034_8_gram242_rightRows.map Grid.ofRows
private theorem box27034_8_gram242_right_eq : splitChild? row27034Orientation.signs box27034_8_gram242_run0 0 0 0 6 (160892363325204) true = box27034_8_gram242_right := by decide +kernel

private theorem box27034_8_gram243_run : box27034_8_gram242_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram242_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram242_left

private def box27034_8_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram242_left 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram243_left : Option (Grid 12) := box27034_8_gram243_leftRows.map Grid.ofRows
private theorem box27034_8_gram243_left_eq : splitChild? row27034Orientation.signs box27034_8_gram242_left 0 0 4 6 (-160892363325204) false = box27034_8_gram243_left := by decide +kernel

private def box27034_8_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram242_left 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram243_right : Option (Grid 12) := box27034_8_gram243_rightRows.map Grid.ofRows
private theorem box27034_8_gram243_right_eq : splitChild? row27034Orientation.signs box27034_8_gram242_left 0 0 4 6 (-160892363325204) true = box27034_8_gram243_right := by decide +kernel

private def box27034_8_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram243_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_8_gram244_run0 : Option (Grid 12) := box27034_8_gram244_run0Rows.map Grid.ofRows
private theorem box27034_8_gram244_run0_eq : (box27034_8_gram243_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_8_gram244_run0 := by decide +kernel

private theorem box27034_8_gram244_run : box27034_8_gram243_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_8_gram244_run0 :=
  box27034_8_gram244_run0_eq

private def box27034_8_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram244_run0 0 0 0 11 (89367793123183) false).map Grid.toRows)
private def box27034_8_gram244_left : Option (Grid 12) := box27034_8_gram244_leftRows.map Grid.ofRows
private theorem box27034_8_gram244_left_eq : splitChild? row27034Orientation.signs box27034_8_gram244_run0 0 0 0 11 (89367793123183) false = box27034_8_gram244_left := by decide +kernel

private def box27034_8_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram244_run0 0 0 0 11 (89367793123183) true).map Grid.toRows)
private def box27034_8_gram244_right : Option (Grid 12) := box27034_8_gram244_rightRows.map Grid.ofRows
private theorem box27034_8_gram244_right_eq : splitChild? row27034Orientation.signs box27034_8_gram244_run0 0 0 0 11 (89367793123183) true = box27034_8_gram244_right := by decide +kernel

private def box27034_8_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram244_left.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_8_gram245_run0 : Option (Grid 12) := box27034_8_gram245_run0Rows.map Grid.ofRows
private theorem box27034_8_gram245_run0_eq : (box27034_8_gram244_left.bind (run row27034Orientation.signs 1 0xb140)) = box27034_8_gram245_run0 := by decide +kernel

private theorem box27034_8_gram245_run : box27034_8_gram244_left.bind (run row27034Orientation.signs 1 0xb140) = box27034_8_gram245_run0 :=
  box27034_8_gram245_run0_eq

private def box27034_8_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram245_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram245_left : Option (Grid 12) := box27034_8_gram245_leftRows.map Grid.ofRows
private theorem box27034_8_gram245_left_eq : splitChild? row27034Orientation.signs box27034_8_gram245_run0 0 0 0 6 (137782141837352) false = box27034_8_gram245_left := by decide +kernel

private def box27034_8_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram245_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram245_right : Option (Grid 12) := box27034_8_gram245_rightRows.map Grid.ofRows
private theorem box27034_8_gram245_right_eq : splitChild? row27034Orientation.signs box27034_8_gram245_run0 0 0 0 6 (137782141837352) true = box27034_8_gram245_right := by decide +kernel

private def box27034_8_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram245_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_8_gram246_run0 : Option (Grid 12) := box27034_8_gram246_run0Rows.map Grid.ofRows
private theorem box27034_8_gram246_run0_eq : (box27034_8_gram245_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_8_gram246_run0 := by decide +kernel

private theorem box27034_8_gram246_run : box27034_8_gram245_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_8_gram246_run0 :=
  box27034_8_gram246_run0_eq

private def box27034_8_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram246_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram246_left : Option (Grid 12) := box27034_8_gram246_leftRows.map Grid.ofRows
private theorem box27034_8_gram246_left_eq : splitChild? row27034Orientation.signs box27034_8_gram246_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram246_left := by decide +kernel

private def box27034_8_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram246_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram246_right : Option (Grid 12) := box27034_8_gram246_rightRows.map Grid.ofRows
private theorem box27034_8_gram246_right_eq : splitChild? row27034Orientation.signs box27034_8_gram246_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram246_right := by decide +kernel

private def box27034_8_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram246_left.bind (run row27034Orientation.signs 14 0x32404296329692b3b9634231b3103210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_8_gram247_run0 : Option (Grid 12) := box27034_8_gram247_run0Rows.map Grid.ofRows
private theorem box27034_8_gram247_run0_eq : (box27034_8_gram246_left.bind (run row27034Orientation.signs 14 0x32404296329692b3b9634231b3103210936421b0b140b49663946340)) = box27034_8_gram247_run0 := by decide +kernel

private theorem box27034_8_gram247_run : box27034_8_gram246_left.bind (run row27034Orientation.signs 14 0x32404296329692b3b9634231b3103210936421b0b140b49663946340) = box27034_8_gram247_run0 :=
  box27034_8_gram247_run0_eq

def box27034_8_gram247 : Tree 12 := .close 14 0x32404296329692b3b9634231b3103210936421b0b140b49663946340
private theorem box27034_8_gram247_checked : box27034_8_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram246_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram247_run (by decide +kernel)

private def box27034_8_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram246_right.bind (run row27034Orientation.signs 14 0x209692b490b492b3b96342b0b460b410b31090b69364b16063406140))).map Grid.toRows)
private def box27034_8_gram248_run0 : Option (Grid 12) := box27034_8_gram248_run0Rows.map Grid.ofRows
private theorem box27034_8_gram248_run0_eq : (box27034_8_gram246_right.bind (run row27034Orientation.signs 14 0x209692b490b492b3b96342b0b460b410b31090b69364b16063406140)) = box27034_8_gram248_run0 := by decide +kernel

private theorem box27034_8_gram248_run : box27034_8_gram246_right.bind (run row27034Orientation.signs 14 0x209692b490b492b3b96342b0b460b410b31090b69364b16063406140) = box27034_8_gram248_run0 :=
  box27034_8_gram248_run0_eq

def box27034_8_gram248 : Tree 12 := .close 14 0x209692b490b492b3b96342b0b460b410b31090b69364b16063406140
private theorem box27034_8_gram248_checked : box27034_8_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram246_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram248_run (by decide +kernel)

def box27034_8_gram246 : Tree 12 := .split 1 0xb260 4 6 (-184002584813056) box27034_8_gram247 box27034_8_gram248
private theorem box27034_8_gram246_checked : box27034_8_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram245_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram246_run box27034_8_gram246_left_eq box27034_8_gram246_right_eq box27034_8_gram247_checked box27034_8_gram248_checked

private def box27034_8_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram245_right.bind (run row27034Orientation.signs 14 0x906292b090b6b9639062b31092b6b9633210936421b0b26063406120))).map Grid.toRows)
private def box27034_8_gram249_run0 : Option (Grid 12) := box27034_8_gram249_run0Rows.map Grid.ofRows
private theorem box27034_8_gram249_run0_eq : (box27034_8_gram245_right.bind (run row27034Orientation.signs 14 0x906292b090b6b9639062b31092b6b9633210936421b0b26063406120)) = box27034_8_gram249_run0 := by decide +kernel

private theorem box27034_8_gram249_run : box27034_8_gram245_right.bind (run row27034Orientation.signs 14 0x906292b090b6b9639062b31092b6b9633210936421b0b26063406120) = box27034_8_gram249_run0 :=
  box27034_8_gram249_run0_eq

private def box27034_8_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram249_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram249_left : Option (Grid 12) := box27034_8_gram249_leftRows.map Grid.ofRows
private theorem box27034_8_gram249_left_eq : splitChild? row27034Orientation.signs box27034_8_gram249_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram249_left := by decide +kernel

private def box27034_8_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram249_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram249_right : Option (Grid 12) := box27034_8_gram249_rightRows.map Grid.ofRows
private theorem box27034_8_gram249_right_eq : splitChild? row27034Orientation.signs box27034_8_gram249_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram249_right := by decide +kernel

private def box27034_8_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram249_left.bind (run row27034Orientation.signs 9 0x319491629231936063949364916491626140))).map Grid.toRows)
private def box27034_8_gram250_run0 : Option (Grid 12) := box27034_8_gram250_run0Rows.map Grid.ofRows
private theorem box27034_8_gram250_run0_eq : (box27034_8_gram249_left.bind (run row27034Orientation.signs 9 0x319491629231936063949364916491626140)) = box27034_8_gram250_run0 := by decide +kernel

private theorem box27034_8_gram250_run : box27034_8_gram249_left.bind (run row27034Orientation.signs 9 0x319491629231936063949364916491626140) = box27034_8_gram250_run0 :=
  box27034_8_gram250_run0_eq

def box27034_8_gram250 : Tree 12 := .close 9 0x319491629231936063949364916491626140
private theorem box27034_8_gram250_checked : box27034_8_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram249_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram250_run (by decide +kernel)

private def box27034_8_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram249_right.bind (run row27034Orientation.signs 7 0x4296926492b3b963423142969364))).map Grid.toRows)
private def box27034_8_gram251_run0 : Option (Grid 12) := box27034_8_gram251_run0Rows.map Grid.ofRows
private theorem box27034_8_gram251_run0_eq : (box27034_8_gram249_right.bind (run row27034Orientation.signs 7 0x4296926492b3b963423142969364)) = box27034_8_gram251_run0 := by decide +kernel

private theorem box27034_8_gram251_run : box27034_8_gram249_right.bind (run row27034Orientation.signs 7 0x4296926492b3b963423142969364) = box27034_8_gram251_run0 :=
  box27034_8_gram251_run0_eq

def box27034_8_gram251 : Tree 12 := .close 7 0x4296926492b3b963423142969364
private theorem box27034_8_gram251_checked : box27034_8_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram249_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram251_run (by decide +kernel)

def box27034_8_gram249 : Tree 12 := .split 14 0x906292b090b6b9639062b31092b6b9633210936421b0b26063406120 4 6 (-184002584813056) box27034_8_gram250 box27034_8_gram251
private theorem box27034_8_gram249_checked : box27034_8_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram245_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram249_run box27034_8_gram249_left_eq box27034_8_gram249_right_eq box27034_8_gram250_checked box27034_8_gram251_checked

def box27034_8_gram245 : Tree 12 := .split 1 0xb140 0 6 (137782141837352) box27034_8_gram246 box27034_8_gram249
private theorem box27034_8_gram245_checked : box27034_8_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram244_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram245_run box27034_8_gram245_left_eq box27034_8_gram245_right_eq box27034_8_gram246_checked box27034_8_gram249_checked

private def box27034_8_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram244_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_8_gram252_run0 : Option (Grid 12) := box27034_8_gram252_run0Rows.map Grid.ofRows
private theorem box27034_8_gram252_run0_eq : (box27034_8_gram244_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_8_gram252_run0 := by decide +kernel

private theorem box27034_8_gram252_run : box27034_8_gram244_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_8_gram252_run0 :=
  box27034_8_gram252_run0_eq

private def box27034_8_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram252_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram252_left : Option (Grid 12) := box27034_8_gram252_leftRows.map Grid.ofRows
private theorem box27034_8_gram252_left_eq : splitChild? row27034Orientation.signs box27034_8_gram252_run0 0 0 0 6 (137782141837352) false = box27034_8_gram252_left := by decide +kernel

private def box27034_8_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram252_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram252_right : Option (Grid 12) := box27034_8_gram252_rightRows.map Grid.ofRows
private theorem box27034_8_gram252_right_eq : splitChild? row27034Orientation.signs box27034_8_gram252_run0 0 0 0 6 (137782141837352) true = box27034_8_gram252_right := by decide +kernel

private def box27034_8_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram252_left.bind (run row27034Orientation.signs 9 0x4231b410b310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_8_gram253_run0 : Option (Grid 12) := box27034_8_gram253_run0Rows.map Grid.ofRows
private theorem box27034_8_gram253_run0_eq : (box27034_8_gram252_left.bind (run row27034Orientation.signs 9 0x4231b410b310321021b0b1209364b2606340)) = box27034_8_gram253_run0 := by decide +kernel

private theorem box27034_8_gram253_run : box27034_8_gram252_left.bind (run row27034Orientation.signs 9 0x4231b410b310321021b0b1209364b2606340) = box27034_8_gram253_run0 :=
  box27034_8_gram253_run0_eq

private def box27034_8_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram253_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram253_left : Option (Grid 12) := box27034_8_gram253_leftRows.map Grid.ofRows
private theorem box27034_8_gram253_left_eq : splitChild? row27034Orientation.signs box27034_8_gram253_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram253_left := by decide +kernel

private def box27034_8_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram253_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram253_right : Option (Grid 12) := box27034_8_gram253_rightRows.map Grid.ofRows
private theorem box27034_8_gram253_right_eq : splitChild? row27034Orientation.signs box27034_8_gram253_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram253_right := by decide +kernel

private def box27034_8_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram253_left.bind (run row27034Orientation.signs 17 0x432132403210429692b492b3b963423121b0b140b49642966394936492b3b9636340))).map Grid.toRows)
private def box27034_8_gram254_run0 : Option (Grid 12) := box27034_8_gram254_run0Rows.map Grid.ofRows
private theorem box27034_8_gram254_run0_eq : (box27034_8_gram253_left.bind (run row27034Orientation.signs 17 0x432132403210429692b492b3b963423121b0b140b49642966394936492b3b9636340)) = box27034_8_gram254_run0 := by decide +kernel

private theorem box27034_8_gram254_run : box27034_8_gram253_left.bind (run row27034Orientation.signs 17 0x432132403210429692b492b3b963423121b0b140b49642966394936492b3b9636340) = box27034_8_gram254_run0 :=
  box27034_8_gram254_run0_eq

def box27034_8_gram254 : Tree 12 := .close 17 0x432132403210429692b492b3b963423121b0b140b49642966394936492b3b9636340
private theorem box27034_8_gram254_checked : box27034_8_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram253_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram254_run (by decide +kernel)

private def box27034_8_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram253_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340))).map Grid.toRows)
private def box27034_8_gram255_run0 : Option (Grid 12) := box27034_8_gram255_run0Rows.map Grid.ofRows
private theorem box27034_8_gram255_run0_eq : (box27034_8_gram253_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340)) = box27034_8_gram255_run0 := by decide +kernel

private theorem box27034_8_gram255_run : box27034_8_gram253_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96342606340) = box27034_8_gram255_run0 :=
  box27034_8_gram255_run0_eq

def box27034_8_gram255 : Tree 12 := .close 6 0x6240429692b3b96342606340
private theorem box27034_8_gram255_checked : box27034_8_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram253_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram255_run (by decide +kernel)

def box27034_8_gram253 : Tree 12 := .split 9 0x4231b410b310321021b0b1209364b2606340 4 6 (-184002584813056) box27034_8_gram254 box27034_8_gram255
private theorem box27034_8_gram253_checked : box27034_8_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram252_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram253_run box27034_8_gram253_left_eq box27034_8_gram253_right_eq box27034_8_gram254_checked box27034_8_gram255_checked

private def box27034_8_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram252_right.bind (run row27034Orientation.signs 21 0x32403210429692b4324142312140b410429692b3b9634231b120b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_8_gram256_run0 : Option (Grid 12) := box27034_8_gram256_run0Rows.map Grid.ofRows
private theorem box27034_8_gram256_run0_eq : (box27034_8_gram252_right.bind (run row27034Orientation.signs 21 0x32403210429692b4324142312140b410429692b3b9634231b120b3103210936421b0b260b16063406120)) = box27034_8_gram256_run0 := by decide +kernel

private theorem box27034_8_gram256_run : box27034_8_gram252_right.bind (run row27034Orientation.signs 21 0x32403210429692b4324142312140b410429692b3b9634231b120b3103210936421b0b260b16063406120) = box27034_8_gram256_run0 :=
  box27034_8_gram256_run0_eq

def box27034_8_gram256 : Tree 12 := .close 21 0x32403210429692b4324142312140b410429692b3b9634231b120b3103210936421b0b260b16063406120
private theorem box27034_8_gram256_checked : box27034_8_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram252_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram256_run (by decide +kernel)

def box27034_8_gram252 : Tree 12 := .split 1 0xb140 0 6 (137782141837352) box27034_8_gram253 box27034_8_gram256
private theorem box27034_8_gram252_checked : box27034_8_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram244_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram252_run box27034_8_gram252_left_eq box27034_8_gram252_right_eq box27034_8_gram253_checked box27034_8_gram256_checked

def box27034_8_gram244 : Tree 12 := .split 3 0xb49642966394 0 11 (89367793123183) box27034_8_gram245 box27034_8_gram252
private theorem box27034_8_gram244_checked : box27034_8_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram243_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram244_run box27034_8_gram244_left_eq box27034_8_gram244_right_eq box27034_8_gram245_checked box27034_8_gram252_checked

private theorem box27034_8_gram257_run : box27034_8_gram243_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram243_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram243_right

private def box27034_8_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram243_right 0 0 0 11 (89367793123183) false).map Grid.toRows)
private def box27034_8_gram257_left : Option (Grid 12) := box27034_8_gram257_leftRows.map Grid.ofRows
private theorem box27034_8_gram257_left_eq : splitChild? row27034Orientation.signs box27034_8_gram243_right 0 0 0 11 (89367793123183) false = box27034_8_gram257_left := by decide +kernel

private def box27034_8_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram243_right 0 0 0 11 (89367793123183) true).map Grid.toRows)
private def box27034_8_gram257_right : Option (Grid 12) := box27034_8_gram257_rightRows.map Grid.ofRows
private theorem box27034_8_gram257_right_eq : splitChild? row27034Orientation.signs box27034_8_gram243_right 0 0 0 11 (89367793123183) true = box27034_8_gram257_right := by decide +kernel

private def box27034_8_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram257_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_8_gram258_run0 : Option (Grid 12) := box27034_8_gram258_run0Rows.map Grid.ofRows
private theorem box27034_8_gram258_run0_eq : (box27034_8_gram257_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_8_gram258_run0 := by decide +kernel

private theorem box27034_8_gram258_run : box27034_8_gram257_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_8_gram258_run0 :=
  box27034_8_gram258_run0_eq

private def box27034_8_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram258_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram258_left : Option (Grid 12) := box27034_8_gram258_leftRows.map Grid.ofRows
private theorem box27034_8_gram258_left_eq : splitChild? row27034Orientation.signs box27034_8_gram258_run0 0 0 0 6 (137782141837352) false = box27034_8_gram258_left := by decide +kernel

private def box27034_8_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram258_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram258_right : Option (Grid 12) := box27034_8_gram258_rightRows.map Grid.ofRows
private theorem box27034_8_gram258_right_eq : splitChild? row27034Orientation.signs box27034_8_gram258_run0 0 0 0 6 (137782141837352) true = box27034_8_gram258_right := by decide +kernel

private def box27034_8_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram258_left.bind (run row27034Orientation.signs 4 0x93646310b2606140))).map Grid.toRows)
private def box27034_8_gram259_run0 : Option (Grid 12) := box27034_8_gram259_run0Rows.map Grid.ofRows
private theorem box27034_8_gram259_run0_eq : (box27034_8_gram258_left.bind (run row27034Orientation.signs 4 0x93646310b2606140)) = box27034_8_gram259_run0 := by decide +kernel

private theorem box27034_8_gram259_run : box27034_8_gram258_left.bind (run row27034Orientation.signs 4 0x93646310b2606140) = box27034_8_gram259_run0 :=
  box27034_8_gram259_run0_eq

private def box27034_8_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram259_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram259_left : Option (Grid 12) := box27034_8_gram259_leftRows.map Grid.ofRows
private theorem box27034_8_gram259_left_eq : splitChild? row27034Orientation.signs box27034_8_gram259_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram259_left := by decide +kernel

private def box27034_8_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram259_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram259_right : Option (Grid 12) := box27034_8_gram259_rightRows.map Grid.ofRows
private theorem box27034_8_gram259_right_eq : splitChild? row27034Orientation.signs box27034_8_gram259_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram259_right := by decide +kernel

private def box27034_8_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram259_left.bind (run row27034Orientation.signs 12 0xb094b96490639062634092b6b4966394b9649364b4606340))).map Grid.toRows)
private def box27034_8_gram260_run0 : Option (Grid 12) := box27034_8_gram260_run0Rows.map Grid.ofRows
private theorem box27034_8_gram260_run0_eq : (box27034_8_gram259_left.bind (run row27034Orientation.signs 12 0xb094b96490639062634092b6b4966394b9649364b4606340)) = box27034_8_gram260_run0 := by decide +kernel

private theorem box27034_8_gram260_run : box27034_8_gram259_left.bind (run row27034Orientation.signs 12 0xb094b96490639062634092b6b4966394b9649364b4606340) = box27034_8_gram260_run0 :=
  box27034_8_gram260_run0_eq

def box27034_8_gram260 : Tree 12 := .close 12 0xb094b96490639062634092b6b4966394b9649364b4606340
private theorem box27034_8_gram260_checked : box27034_8_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram259_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram260_run (by decide +kernel)

private def box27034_8_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram259_right.bind (run row27034Orientation.signs 9 0x209692b490b4b9649264906342b0b4606340))).map Grid.toRows)
private def box27034_8_gram261_run0 : Option (Grid 12) := box27034_8_gram261_run0Rows.map Grid.ofRows
private theorem box27034_8_gram261_run0_eq : (box27034_8_gram259_right.bind (run row27034Orientation.signs 9 0x209692b490b4b9649264906342b0b4606340)) = box27034_8_gram261_run0 := by decide +kernel

private theorem box27034_8_gram261_run : box27034_8_gram259_right.bind (run row27034Orientation.signs 9 0x209692b490b4b9649264906342b0b4606340) = box27034_8_gram261_run0 :=
  box27034_8_gram261_run0_eq

def box27034_8_gram261 : Tree 12 := .close 9 0x209692b490b4b9649264906342b0b4606340
private theorem box27034_8_gram261_checked : box27034_8_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram259_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram261_run (by decide +kernel)

def box27034_8_gram259 : Tree 12 := .split 4 0x93646310b2606140 4 6 (-137782141837352) box27034_8_gram260 box27034_8_gram261
private theorem box27034_8_gram259_checked : box27034_8_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram258_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram259_run box27034_8_gram259_left_eq box27034_8_gram259_right_eq box27034_8_gram260_checked box27034_8_gram261_checked

private def box27034_8_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram258_right.bind (run row27034Orientation.signs 4 0x6310b26061406120))).map Grid.toRows)
private def box27034_8_gram262_run0 : Option (Grid 12) := box27034_8_gram262_run0Rows.map Grid.ofRows
private theorem box27034_8_gram262_run0_eq : (box27034_8_gram258_right.bind (run row27034Orientation.signs 4 0x6310b26061406120)) = box27034_8_gram262_run0 := by decide +kernel

private theorem box27034_8_gram262_run : box27034_8_gram258_right.bind (run row27034Orientation.signs 4 0x6310b26061406120) = box27034_8_gram262_run0 :=
  box27034_8_gram262_run0_eq

private def box27034_8_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram262_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram262_left : Option (Grid 12) := box27034_8_gram262_leftRows.map Grid.ofRows
private theorem box27034_8_gram262_left_eq : splitChild? row27034Orientation.signs box27034_8_gram262_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram262_left := by decide +kernel

private def box27034_8_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram262_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram262_right : Option (Grid 12) := box27034_8_gram262_rightRows.map Grid.ofRows
private theorem box27034_8_gram262_right_eq : splitChild? row27034Orientation.signs box27034_8_gram262_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram262_right := by decide +kernel

private def box27034_8_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram262_left.bind (run row27034Orientation.signs 15 0x6420429692b3b96342b0b460b410b310631032109364b160216063406140))).map Grid.toRows)
private def box27034_8_gram263_run0 : Option (Grid 12) := box27034_8_gram263_run0Rows.map Grid.ofRows
private theorem box27034_8_gram263_run0_eq : (box27034_8_gram262_left.bind (run row27034Orientation.signs 15 0x6420429692b3b96342b0b460b410b310631032109364b160216063406140)) = box27034_8_gram263_run0 := by decide +kernel

private theorem box27034_8_gram263_run : box27034_8_gram262_left.bind (run row27034Orientation.signs 15 0x6420429692b3b96342b0b460b410b310631032109364b160216063406140) = box27034_8_gram263_run0 :=
  box27034_8_gram263_run0_eq

def box27034_8_gram263 : Tree 12 := .close 15 0x6420429692b3b96342b0b460b410b310631032109364b160216063406140
private theorem box27034_8_gram263_checked : box27034_8_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram262_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram263_run (by decide +kernel)

private def box27034_8_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram262_right.bind (run row27034Orientation.signs 13 0x926492b3b96342b0b460b410b31032109364b160216063406140))).map Grid.toRows)
private def box27034_8_gram264_run0 : Option (Grid 12) := box27034_8_gram264_run0Rows.map Grid.ofRows
private theorem box27034_8_gram264_run0_eq : (box27034_8_gram262_right.bind (run row27034Orientation.signs 13 0x926492b3b96342b0b460b410b31032109364b160216063406140)) = box27034_8_gram264_run0 := by decide +kernel

private theorem box27034_8_gram264_run : box27034_8_gram262_right.bind (run row27034Orientation.signs 13 0x926492b3b96342b0b460b410b31032109364b160216063406140) = box27034_8_gram264_run0 :=
  box27034_8_gram264_run0_eq

def box27034_8_gram264 : Tree 12 := .close 13 0x926492b3b96342b0b460b410b31032109364b160216063406140
private theorem box27034_8_gram264_checked : box27034_8_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram262_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram264_run (by decide +kernel)

def box27034_8_gram262 : Tree 12 := .split 4 0x6310b26061406120 4 6 (-137782141837352) box27034_8_gram263 box27034_8_gram264
private theorem box27034_8_gram262_checked : box27034_8_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram258_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram262_run box27034_8_gram262_left_eq box27034_8_gram262_right_eq box27034_8_gram263_checked box27034_8_gram264_checked

def box27034_8_gram258 : Tree 12 := .split 1 0xb410 0 6 (137782141837352) box27034_8_gram259 box27034_8_gram262
private theorem box27034_8_gram258_checked : box27034_8_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram257_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram258_run box27034_8_gram258_left_eq box27034_8_gram258_right_eq box27034_8_gram259_checked box27034_8_gram262_checked

private def box27034_8_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram257_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_8_gram265_run0 : Option (Grid 12) := box27034_8_gram265_run0Rows.map Grid.ofRows
private theorem box27034_8_gram265_run0_eq : (box27034_8_gram257_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_8_gram265_run0 := by decide +kernel

private theorem box27034_8_gram265_run : box27034_8_gram257_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_8_gram265_run0 :=
  box27034_8_gram265_run0_eq

private def box27034_8_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram265_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram265_left : Option (Grid 12) := box27034_8_gram265_leftRows.map Grid.ofRows
private theorem box27034_8_gram265_left_eq : splitChild? row27034Orientation.signs box27034_8_gram265_run0 0 0 0 6 (137782141837352) false = box27034_8_gram265_left := by decide +kernel

private def box27034_8_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram265_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram265_right : Option (Grid 12) := box27034_8_gram265_rightRows.map Grid.ofRows
private theorem box27034_8_gram265_right_eq : splitChild? row27034Orientation.signs box27034_8_gram265_run0 0 0 0 6 (137782141837352) true = box27034_8_gram265_right := by decide +kernel

private def box27034_8_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram265_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140))).map Grid.toRows)
private def box27034_8_gram266_run0 : Option (Grid 12) := box27034_8_gram266_run0Rows.map Grid.ofRows
private theorem box27034_8_gram266_run0_eq : (box27034_8_gram265_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140)) = box27034_8_gram266_run0 := by decide +kernel

private theorem box27034_8_gram266_run : box27034_8_gram265_left.bind (run row27034Orientation.signs 9 0xb4109364b1206310321021b0b26063406140) = box27034_8_gram266_run0 :=
  box27034_8_gram266_run0_eq

private def box27034_8_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram266_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram266_left : Option (Grid 12) := box27034_8_gram266_leftRows.map Grid.ofRows
private theorem box27034_8_gram266_left_eq : splitChild? row27034Orientation.signs box27034_8_gram266_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram266_left := by decide +kernel

private def box27034_8_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram266_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram266_right : Option (Grid 12) := box27034_8_gram266_rightRows.map Grid.ofRows
private theorem box27034_8_gram266_right_eq : splitChild? row27034Orientation.signs box27034_8_gram266_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram266_right := by decide +kernel

private def box27034_8_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram266_left.bind (run row27034Orientation.signs 14 0xb294b96492b3b96342b0b4606340b410b310b49663949364b1606140))).map Grid.toRows)
private def box27034_8_gram267_run0 : Option (Grid 12) := box27034_8_gram267_run0Rows.map Grid.ofRows
private theorem box27034_8_gram267_run0_eq : (box27034_8_gram266_left.bind (run row27034Orientation.signs 14 0xb294b96492b3b96342b0b4606340b410b310b49663949364b1606140)) = box27034_8_gram267_run0 := by decide +kernel

private theorem box27034_8_gram267_run : box27034_8_gram266_left.bind (run row27034Orientation.signs 14 0xb294b96492b3b96342b0b4606340b410b310b49663949364b1606140) = box27034_8_gram267_run0 :=
  box27034_8_gram267_run0_eq

def box27034_8_gram267 : Tree 12 := .close 14 0xb294b96492b3b96342b0b4606340b410b310b49663949364b1606140
private theorem box27034_8_gram267_checked : box27034_8_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram266_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram267_run (by decide +kernel)

private def box27034_8_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram266_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b32142b0b460b16063406140))).map Grid.toRows)
private def box27034_8_gram268_run0 : Option (Grid 12) := box27034_8_gram268_run0Rows.map Grid.ofRows
private theorem box27034_8_gram268_run0_eq : (box27034_8_gram266_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b32142b0b460b16063406140)) = box27034_8_gram268_run0 := by decide +kernel

private theorem box27034_8_gram268_run : box27034_8_gram266_right.bind (run row27034Orientation.signs 11 0xb294b964926492b3b963b32142b0b460b16063406140) = box27034_8_gram268_run0 :=
  box27034_8_gram268_run0_eq

def box27034_8_gram268 : Tree 12 := .close 11 0xb294b964926492b3b963b32142b0b460b16063406140
private theorem box27034_8_gram268_checked : box27034_8_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram266_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram268_run (by decide +kernel)

def box27034_8_gram266 : Tree 12 := .split 9 0xb4109364b1206310321021b0b26063406140 4 6 (-137782141837352) box27034_8_gram267 box27034_8_gram268
private theorem box27034_8_gram266_checked : box27034_8_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram265_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram266_run box27034_8_gram266_left_eq box27034_8_gram266_right_eq box27034_8_gram267_checked box27034_8_gram268_checked

private def box27034_8_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram265_right.bind (run row27034Orientation.signs 11 0xb410b3103210936421b0b1206310b260634061406120))).map Grid.toRows)
private def box27034_8_gram269_run0 : Option (Grid 12) := box27034_8_gram269_run0Rows.map Grid.ofRows
private theorem box27034_8_gram269_run0_eq : (box27034_8_gram265_right.bind (run row27034Orientation.signs 11 0xb410b3103210936421b0b1206310b260634061406120)) = box27034_8_gram269_run0 := by decide +kernel

private theorem box27034_8_gram269_run : box27034_8_gram265_right.bind (run row27034Orientation.signs 11 0xb410b3103210936421b0b1206310b260634061406120) = box27034_8_gram269_run0 :=
  box27034_8_gram269_run0_eq

private def box27034_8_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram269_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram269_left : Option (Grid 12) := box27034_8_gram269_leftRows.map Grid.ofRows
private theorem box27034_8_gram269_left_eq : splitChild? row27034Orientation.signs box27034_8_gram269_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram269_left := by decide +kernel

private def box27034_8_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram269_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram269_right : Option (Grid 12) := box27034_8_gram269_rightRows.map Grid.ofRows
private theorem box27034_8_gram269_right_eq : splitChild? row27034Orientation.signs box27034_8_gram269_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram269_right := by decide +kernel

private def box27034_8_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram269_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b4606340b410b31063103210b16021606140))).map Grid.toRows)
private def box27034_8_gram270_run0 : Option (Grid 12) := box27034_8_gram270_run0Rows.map Grid.ofRows
private theorem box27034_8_gram270_run0_eq : (box27034_8_gram269_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b4606340b410b31063103210b16021606140)) = box27034_8_gram270_run0 := by decide +kernel

private theorem box27034_8_gram270_run : box27034_8_gram269_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b4606340b410b31063103210b16021606140) = box27034_8_gram270_run0 :=
  box27034_8_gram270_run0_eq

def box27034_8_gram270 : Tree 12 := .close 13 0x429692b3b96342b0b4606340b410b31063103210b16021606140
private theorem box27034_8_gram270_checked : box27034_8_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram269_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram270_run (by decide +kernel)

private def box27034_8_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram269_right.bind (run row27034Orientation.signs 6 0x429692b3b96342b0b4606340))).map Grid.toRows)
private def box27034_8_gram271_run0 : Option (Grid 12) := box27034_8_gram271_run0Rows.map Grid.ofRows
private theorem box27034_8_gram271_run0_eq : (box27034_8_gram269_right.bind (run row27034Orientation.signs 6 0x429692b3b96342b0b4606340)) = box27034_8_gram271_run0 := by decide +kernel

private theorem box27034_8_gram271_run : box27034_8_gram269_right.bind (run row27034Orientation.signs 6 0x429692b3b96342b0b4606340) = box27034_8_gram271_run0 :=
  box27034_8_gram271_run0_eq

def box27034_8_gram271 : Tree 12 := .close 6 0x429692b3b96342b0b4606340
private theorem box27034_8_gram271_checked : box27034_8_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram269_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram271_run (by decide +kernel)

def box27034_8_gram269 : Tree 12 := .split 11 0xb410b3103210936421b0b1206310b260634061406120 4 6 (-137782141837352) box27034_8_gram270 box27034_8_gram271
private theorem box27034_8_gram269_checked : box27034_8_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram265_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram269_run box27034_8_gram269_left_eq box27034_8_gram269_right_eq box27034_8_gram270_checked box27034_8_gram271_checked

def box27034_8_gram265 : Tree 12 := .split 1 0xb130 0 6 (137782141837352) box27034_8_gram266 box27034_8_gram269
private theorem box27034_8_gram265_checked : box27034_8_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram257_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram265_run box27034_8_gram265_left_eq box27034_8_gram265_right_eq box27034_8_gram266_checked box27034_8_gram269_checked

def box27034_8_gram257 : Tree 12 := .split 0 0x0 0 11 (89367793123183) box27034_8_gram258 box27034_8_gram265
private theorem box27034_8_gram257_checked : box27034_8_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram243_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram257_run box27034_8_gram257_left_eq box27034_8_gram257_right_eq box27034_8_gram258_checked box27034_8_gram265_checked

def box27034_8_gram243 : Tree 12 := .split 0 0x0 4 6 (-160892363325204) box27034_8_gram244 box27034_8_gram257
private theorem box27034_8_gram243_checked : box27034_8_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram242_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram243_run box27034_8_gram243_left_eq box27034_8_gram243_right_eq box27034_8_gram244_checked box27034_8_gram257_checked

private def box27034_8_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram242_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_8_gram272_run0 : Option (Grid 12) := box27034_8_gram272_run0Rows.map Grid.ofRows
private theorem box27034_8_gram272_run0_eq : (box27034_8_gram242_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_8_gram272_run0 := by decide +kernel

private theorem box27034_8_gram272_run : box27034_8_gram242_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_8_gram272_run0 :=
  box27034_8_gram272_run0_eq

private def box27034_8_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram272_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram272_left : Option (Grid 12) := box27034_8_gram272_leftRows.map Grid.ofRows
private theorem box27034_8_gram272_left_eq : splitChild? row27034Orientation.signs box27034_8_gram272_run0 0 0 4 6 (-160892363325204) false = box27034_8_gram272_left := by decide +kernel

private def box27034_8_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram272_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram272_right : Option (Grid 12) := box27034_8_gram272_rightRows.map Grid.ofRows
private theorem box27034_8_gram272_right_eq : splitChild? row27034Orientation.signs box27034_8_gram272_run0 0 0 4 6 (-160892363325204) true = box27034_8_gram272_right := by decide +kernel

private def box27034_8_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram272_left.bind (run row27034Orientation.signs 32 0x32403210429632966431423192b021b0b2606340b9639063906264319231603121b0b2606140631032104296936491646431603121b0b260614063106031b140b49663946140))).map Grid.toRows)
private def box27034_8_gram273_run0 : Option (Grid 12) := box27034_8_gram273_run0Rows.map Grid.ofRows
private theorem box27034_8_gram273_run0_eq : (box27034_8_gram272_left.bind (run row27034Orientation.signs 32 0x32403210429632966431423192b021b0b2606340b9639063906264319231603121b0b2606140631032104296936491646431603121b0b260614063106031b140b49663946140)) = box27034_8_gram273_run0 := by decide +kernel

private def box27034_8_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram273_run0.bind (run row27034Orientation.signs 3 0x324032104296))).map Grid.toRows)
private def box27034_8_gram273_run32 : Option (Grid 12) := box27034_8_gram273_run32Rows.map Grid.ofRows
private theorem box27034_8_gram273_run32_eq : (box27034_8_gram273_run0.bind (run row27034Orientation.signs 3 0x324032104296)) = box27034_8_gram273_run32 := by decide +kernel

private theorem box27034_8_gram273_run : box27034_8_gram272_left.bind (run row27034Orientation.signs 35 0x32403210429632966431423192b021b0b2606340b9639063906264319231603121b0b2606140631032104296936491646431603121b0b260614063106031b140b49663946140) = box27034_8_gram273_run32 :=
  run_from_eq row27034Orientation.signs 32 3 0x32403210429632966431423192b021b0b2606340b9639063906264319231603121b0b2606140631032104296936491646431603121b0b260614063106031b140b49663946140 box27034_8_gram273_run0_eq (box27034_8_gram273_run32_eq)

def box27034_8_gram273 : Tree 12 := .close 35 0x32403210429632966431423192b021b0b2606340b9639063906264319231603121b0b2606140631032104296936491646431603121b0b260614063106031b140b49663946140
private theorem box27034_8_gram273_checked : box27034_8_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram272_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram273_run (by decide +kernel)

private theorem box27034_8_gram274_run : box27034_8_gram272_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram272_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram272_right

private def box27034_8_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram272_right 0 0 0 11 (89367793123183) false).map Grid.toRows)
private def box27034_8_gram274_left : Option (Grid 12) := box27034_8_gram274_leftRows.map Grid.ofRows
private theorem box27034_8_gram274_left_eq : splitChild? row27034Orientation.signs box27034_8_gram272_right 0 0 0 11 (89367793123183) false = box27034_8_gram274_left := by decide +kernel

private def box27034_8_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram272_right 0 0 0 11 (89367793123183) true).map Grid.toRows)
private def box27034_8_gram274_right : Option (Grid 12) := box27034_8_gram274_rightRows.map Grid.ofRows
private theorem box27034_8_gram274_right_eq : splitChild? row27034Orientation.signs box27034_8_gram272_right 0 0 0 11 (89367793123183) true = box27034_8_gram274_right := by decide +kernel

private def box27034_8_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram274_left.bind (run row27034Orientation.signs 3 0x421021b0b260))).map Grid.toRows)
private def box27034_8_gram275_run0 : Option (Grid 12) := box27034_8_gram275_run0Rows.map Grid.ofRows
private theorem box27034_8_gram275_run0_eq : (box27034_8_gram274_left.bind (run row27034Orientation.signs 3 0x421021b0b260)) = box27034_8_gram275_run0 := by decide +kernel

private theorem box27034_8_gram275_run : box27034_8_gram274_left.bind (run row27034Orientation.signs 3 0x421021b0b260) = box27034_8_gram275_run0 :=
  box27034_8_gram275_run0_eq

private def box27034_8_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram275_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27034_8_gram275_left : Option (Grid 12) := box27034_8_gram275_leftRows.map Grid.ofRows
private theorem box27034_8_gram275_left_eq : splitChild? row27034Orientation.signs box27034_8_gram275_run0 0 0 0 6 (184002584813056) false = box27034_8_gram275_left := by decide +kernel

private def box27034_8_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram275_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27034_8_gram275_right : Option (Grid 12) := box27034_8_gram275_rightRows.map Grid.ofRows
private theorem box27034_8_gram275_right_eq : splitChild? row27034Orientation.signs box27034_8_gram275_run0 0 0 0 6 (184002584813056) true = box27034_8_gram275_right := by decide +kernel

private def box27034_8_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram275_left.bind (run row27034Orientation.signs 2 0xb310b260))).map Grid.toRows)
private def box27034_8_gram276_run0 : Option (Grid 12) := box27034_8_gram276_run0Rows.map Grid.ofRows
private theorem box27034_8_gram276_run0_eq : (box27034_8_gram275_left.bind (run row27034Orientation.signs 2 0xb310b260)) = box27034_8_gram276_run0 := by decide +kernel

private theorem box27034_8_gram276_run : box27034_8_gram275_left.bind (run row27034Orientation.signs 2 0xb310b260) = box27034_8_gram276_run0 :=
  box27034_8_gram276_run0_eq

private def box27034_8_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram276_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram276_left : Option (Grid 12) := box27034_8_gram276_leftRows.map Grid.ofRows
private theorem box27034_8_gram276_left_eq : splitChild? row27034Orientation.signs box27034_8_gram276_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram276_left := by decide +kernel

private def box27034_8_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram276_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram276_right : Option (Grid 12) := box27034_8_gram276_rightRows.map Grid.ofRows
private theorem box27034_8_gram276_right_eq : splitChild? row27034Orientation.signs box27034_8_gram276_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram276_right := by decide +kernel

private def box27034_8_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram276_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340))).map Grid.toRows)
private def box27034_8_gram277_run0 : Option (Grid 12) := box27034_8_gram277_run0Rows.map Grid.ofRows
private theorem box27034_8_gram277_run0_eq : (box27034_8_gram276_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340)) = box27034_8_gram277_run0 := by decide +kernel

private theorem box27034_8_gram277_run : box27034_8_gram276_left.bind (run row27034Orientation.signs 11 0x429692b3b96342313210936421b0b1406394b4606340) = box27034_8_gram277_run0 :=
  box27034_8_gram277_run0_eq

def box27034_8_gram277 : Tree 12 := .close 11 0x429692b3b96342313210936421b0b1406394b4606340
private theorem box27034_8_gram277_checked : box27034_8_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram276_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram277_run (by decide +kernel)

private def box27034_8_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram276_right.bind (run row27034Orientation.signs 11 0x429692b3b96342b0b460b410b3109364b16063406140))).map Grid.toRows)
private def box27034_8_gram278_run0 : Option (Grid 12) := box27034_8_gram278_run0Rows.map Grid.ofRows
private theorem box27034_8_gram278_run0_eq : (box27034_8_gram276_right.bind (run row27034Orientation.signs 11 0x429692b3b96342b0b460b410b3109364b16063406140)) = box27034_8_gram278_run0 := by decide +kernel

private theorem box27034_8_gram278_run : box27034_8_gram276_right.bind (run row27034Orientation.signs 11 0x429692b3b96342b0b460b410b3109364b16063406140) = box27034_8_gram278_run0 :=
  box27034_8_gram278_run0_eq

def box27034_8_gram278 : Tree 12 := .close 11 0x429692b3b96342b0b460b410b3109364b16063406140
private theorem box27034_8_gram278_checked : box27034_8_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram276_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram278_run (by decide +kernel)

def box27034_8_gram276 : Tree 12 := .split 2 0xb310b260 4 6 (-137782141837352) box27034_8_gram277 box27034_8_gram278
private theorem box27034_8_gram276_checked : box27034_8_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram275_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram276_run box27034_8_gram276_left_eq box27034_8_gram276_right_eq box27034_8_gram277_checked box27034_8_gram278_checked

private def box27034_8_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram275_right.bind (run row27034Orientation.signs 10 0x3210423121b0b1403210b460b260216061406120))).map Grid.toRows)
private def box27034_8_gram279_run0 : Option (Grid 12) := box27034_8_gram279_run0Rows.map Grid.ofRows
private theorem box27034_8_gram279_run0_eq : (box27034_8_gram275_right.bind (run row27034Orientation.signs 10 0x3210423121b0b1403210b460b260216061406120)) = box27034_8_gram279_run0 := by decide +kernel

private theorem box27034_8_gram279_run : box27034_8_gram275_right.bind (run row27034Orientation.signs 10 0x3210423121b0b1403210b460b260216061406120) = box27034_8_gram279_run0 :=
  box27034_8_gram279_run0_eq

private def box27034_8_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram279_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram279_left : Option (Grid 12) := box27034_8_gram279_leftRows.map Grid.ofRows
private theorem box27034_8_gram279_left_eq : splitChild? row27034Orientation.signs box27034_8_gram279_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram279_left := by decide +kernel

private def box27034_8_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram279_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram279_right : Option (Grid 12) := box27034_8_gram279_rightRows.map Grid.ofRows
private theorem box27034_8_gram279_right_eq : splitChild? row27034Orientation.signs box27034_8_gram279_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram279_right := by decide +kernel

private def box27034_8_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram279_left.bind (run row27034Orientation.signs 20 0x6492926142616431923142b021b0b260b14061406310639493649164b46163416021b46063406140))).map Grid.toRows)
private def box27034_8_gram280_run0 : Option (Grid 12) := box27034_8_gram280_run0Rows.map Grid.ofRows
private theorem box27034_8_gram280_run0_eq : (box27034_8_gram279_left.bind (run row27034Orientation.signs 20 0x6492926142616431923142b021b0b260b14061406310639493649164b46163416021b46063406140)) = box27034_8_gram280_run0 := by decide +kernel

private theorem box27034_8_gram280_run : box27034_8_gram279_left.bind (run row27034Orientation.signs 20 0x6492926142616431923142b021b0b260b14061406310639493649164b46163416021b46063406140) = box27034_8_gram280_run0 :=
  box27034_8_gram280_run0_eq

def box27034_8_gram280 : Tree 12 := .close 20 0x6492926142616431923142b021b0b260b14061406310639493649164b46163416021b46063406140
private theorem box27034_8_gram280_checked : box27034_8_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram279_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram280_run (by decide +kernel)

private def box27034_8_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram279_right.bind (run row27034Orientation.signs 5 0x42969231936491646340))).map Grid.toRows)
private def box27034_8_gram281_run0 : Option (Grid 12) := box27034_8_gram281_run0Rows.map Grid.ofRows
private theorem box27034_8_gram281_run0_eq : (box27034_8_gram279_right.bind (run row27034Orientation.signs 5 0x42969231936491646340)) = box27034_8_gram281_run0 := by decide +kernel

private theorem box27034_8_gram281_run : box27034_8_gram279_right.bind (run row27034Orientation.signs 5 0x42969231936491646340) = box27034_8_gram281_run0 :=
  box27034_8_gram281_run0_eq

def box27034_8_gram281 : Tree 12 := .close 5 0x42969231936491646340
private theorem box27034_8_gram281_checked : box27034_8_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram279_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram281_run (by decide +kernel)

def box27034_8_gram279 : Tree 12 := .split 10 0x3210423121b0b1403210b460b260216061406120 4 6 (-137782141837352) box27034_8_gram280 box27034_8_gram281
private theorem box27034_8_gram279_checked : box27034_8_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram275_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram279_run box27034_8_gram279_left_eq box27034_8_gram279_right_eq box27034_8_gram280_checked box27034_8_gram281_checked

def box27034_8_gram275 : Tree 12 := .split 3 0x421021b0b260 0 6 (184002584813056) box27034_8_gram276 box27034_8_gram279
private theorem box27034_8_gram275_checked : box27034_8_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram274_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram275_run box27034_8_gram275_left_eq box27034_8_gram275_right_eq box27034_8_gram276_checked box27034_8_gram279_checked

private def box27034_8_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram274_right.bind (run row27034Orientation.signs 2 0x4210b130))).map Grid.toRows)
private def box27034_8_gram282_run0 : Option (Grid 12) := box27034_8_gram282_run0Rows.map Grid.ofRows
private theorem box27034_8_gram282_run0_eq : (box27034_8_gram274_right.bind (run row27034Orientation.signs 2 0x4210b130)) = box27034_8_gram282_run0 := by decide +kernel

private theorem box27034_8_gram282_run : box27034_8_gram274_right.bind (run row27034Orientation.signs 2 0x4210b130) = box27034_8_gram282_run0 :=
  box27034_8_gram282_run0_eq

private def box27034_8_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram282_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27034_8_gram282_left : Option (Grid 12) := box27034_8_gram282_leftRows.map Grid.ofRows
private theorem box27034_8_gram282_left_eq : splitChild? row27034Orientation.signs box27034_8_gram282_run0 0 0 0 6 (184002584813056) false = box27034_8_gram282_left := by decide +kernel

private def box27034_8_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram282_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27034_8_gram282_right : Option (Grid 12) := box27034_8_gram282_rightRows.map Grid.ofRows
private theorem box27034_8_gram282_right_eq : splitChild? row27034Orientation.signs box27034_8_gram282_run0 0 0 0 6 (184002584813056) true = box27034_8_gram282_right := by decide +kernel

private def box27034_8_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram282_left.bind (run row27034Orientation.signs 8 0xb410b310321021b0b1209364b2606340))).map Grid.toRows)
private def box27034_8_gram283_run0 : Option (Grid 12) := box27034_8_gram283_run0Rows.map Grid.ofRows
private theorem box27034_8_gram283_run0_eq : (box27034_8_gram282_left.bind (run row27034Orientation.signs 8 0xb410b310321021b0b1209364b2606340)) = box27034_8_gram283_run0 := by decide +kernel

private theorem box27034_8_gram283_run : box27034_8_gram282_left.bind (run row27034Orientation.signs 8 0xb410b310321021b0b1209364b2606340) = box27034_8_gram283_run0 :=
  box27034_8_gram283_run0_eq

private def box27034_8_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram283_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram283_left : Option (Grid 12) := box27034_8_gram283_leftRows.map Grid.ofRows
private theorem box27034_8_gram283_left_eq : splitChild? row27034Orientation.signs box27034_8_gram283_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram283_left := by decide +kernel

private def box27034_8_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram283_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram283_right : Option (Grid 12) := box27034_8_gram283_rightRows.map Grid.ofRows
private theorem box27034_8_gram283_right_eq : splitChild? row27034Orientation.signs box27034_8_gram283_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram283_right := by decide +kernel

private def box27034_8_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram283_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b96342b021b0b140b496639493646340))).map Grid.toRows)
private def box27034_8_gram284_run0 : Option (Grid 12) := box27034_8_gram284_run0Rows.map Grid.ofRows
private theorem box27034_8_gram284_run0_eq : (box27034_8_gram283_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b96342b021b0b140b496639493646340)) = box27034_8_gram284_run0 := by decide +kernel

private theorem box27034_8_gram284_run : box27034_8_gram283_left.bind (run row27034Orientation.signs 13 0x432132403210429692b3b96342b021b0b140b496639493646340) = box27034_8_gram284_run0 :=
  box27034_8_gram284_run0_eq

def box27034_8_gram284 : Tree 12 := .close 13 0x432132403210429692b3b96342b021b0b140b496639493646340
private theorem box27034_8_gram284_checked : box27034_8_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram283_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram284_run (by decide +kernel)

private def box27034_8_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram283_right.bind (run row27034Orientation.signs 12 0x6294926492b3b96342b0b4604296936492b3b963b4636340))).map Grid.toRows)
private def box27034_8_gram285_run0 : Option (Grid 12) := box27034_8_gram285_run0Rows.map Grid.ofRows
private theorem box27034_8_gram285_run0_eq : (box27034_8_gram283_right.bind (run row27034Orientation.signs 12 0x6294926492b3b96342b0b4604296936492b3b963b4636340)) = box27034_8_gram285_run0 := by decide +kernel

private theorem box27034_8_gram285_run : box27034_8_gram283_right.bind (run row27034Orientation.signs 12 0x6294926492b3b96342b0b4604296936492b3b963b4636340) = box27034_8_gram285_run0 :=
  box27034_8_gram285_run0_eq

def box27034_8_gram285 : Tree 12 := .close 12 0x6294926492b3b96342b0b4604296936492b3b963b4636340
private theorem box27034_8_gram285_checked : box27034_8_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram283_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram285_run (by decide +kernel)

def box27034_8_gram283 : Tree 12 := .split 8 0xb410b310321021b0b1209364b2606340 4 6 (-137782141837352) box27034_8_gram284 box27034_8_gram285
private theorem box27034_8_gram283_checked : box27034_8_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram282_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram283_run box27034_8_gram283_left_eq box27034_8_gram283_right_eq box27034_8_gram284_checked box27034_8_gram285_checked

private def box27034_8_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram282_right.bind (run row27034Orientation.signs 16 0x429692b3b96342b0b410b3103210936421b0b140b1206310b460b26061406120))).map Grid.toRows)
private def box27034_8_gram286_run0 : Option (Grid 12) := box27034_8_gram286_run0Rows.map Grid.ofRows
private theorem box27034_8_gram286_run0_eq : (box27034_8_gram282_right.bind (run row27034Orientation.signs 16 0x429692b3b96342b0b410b3103210936421b0b140b1206310b460b26061406120)) = box27034_8_gram286_run0 := by decide +kernel

private theorem box27034_8_gram286_run : box27034_8_gram282_right.bind (run row27034Orientation.signs 16 0x429692b3b96342b0b410b3103210936421b0b140b1206310b460b26061406120) = box27034_8_gram286_run0 :=
  box27034_8_gram286_run0_eq

private def box27034_8_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram286_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram286_left : Option (Grid 12) := box27034_8_gram286_leftRows.map Grid.ofRows
private theorem box27034_8_gram286_left_eq : splitChild? row27034Orientation.signs box27034_8_gram286_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram286_left := by decide +kernel

private def box27034_8_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram286_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram286_right : Option (Grid 12) := box27034_8_gram286_rightRows.map Grid.ofRows
private theorem box27034_8_gram286_right_eq : splitChild? row27034Orientation.signs box27034_8_gram286_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram286_right := by decide +kernel

private def box27034_8_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram286_left.bind (run row27034Orientation.signs 10 0x429692b4b96492b3b963b46142616341b4606140))).map Grid.toRows)
private def box27034_8_gram287_run0 : Option (Grid 12) := box27034_8_gram287_run0Rows.map Grid.ofRows
private theorem box27034_8_gram287_run0_eq : (box27034_8_gram286_left.bind (run row27034Orientation.signs 10 0x429692b4b96492b3b963b46142616341b4606140)) = box27034_8_gram287_run0 := by decide +kernel

private theorem box27034_8_gram287_run : box27034_8_gram286_left.bind (run row27034Orientation.signs 10 0x429692b4b96492b3b963b46142616341b4606140) = box27034_8_gram287_run0 :=
  box27034_8_gram287_run0_eq

def box27034_8_gram287 : Tree 12 := .close 10 0x429692b4b96492b3b963b46142616341b4606140
private theorem box27034_8_gram287_checked : box27034_8_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram286_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram287_run (by decide +kernel)

private def box27034_8_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram286_right.bind (run row27034Orientation.signs 5 0x429692b3b96342319364))).map Grid.toRows)
private def box27034_8_gram288_run0 : Option (Grid 12) := box27034_8_gram288_run0Rows.map Grid.ofRows
private theorem box27034_8_gram288_run0_eq : (box27034_8_gram286_right.bind (run row27034Orientation.signs 5 0x429692b3b96342319364)) = box27034_8_gram288_run0 := by decide +kernel

private theorem box27034_8_gram288_run : box27034_8_gram286_right.bind (run row27034Orientation.signs 5 0x429692b3b96342319364) = box27034_8_gram288_run0 :=
  box27034_8_gram288_run0_eq

def box27034_8_gram288 : Tree 12 := .close 5 0x429692b3b96342319364
private theorem box27034_8_gram288_checked : box27034_8_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram286_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram288_run (by decide +kernel)

def box27034_8_gram286 : Tree 12 := .split 16 0x429692b3b96342b0b410b3103210936421b0b140b1206310b460b26061406120 4 6 (-137782141837352) box27034_8_gram287 box27034_8_gram288
private theorem box27034_8_gram286_checked : box27034_8_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram282_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram286_run box27034_8_gram286_left_eq box27034_8_gram286_right_eq box27034_8_gram287_checked box27034_8_gram288_checked

def box27034_8_gram282 : Tree 12 := .split 2 0x4210b130 0 6 (184002584813056) box27034_8_gram283 box27034_8_gram286
private theorem box27034_8_gram282_checked : box27034_8_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram274_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram282_run box27034_8_gram282_left_eq box27034_8_gram282_right_eq box27034_8_gram283_checked box27034_8_gram286_checked

def box27034_8_gram274 : Tree 12 := .split 0 0x0 0 11 (89367793123183) box27034_8_gram275 box27034_8_gram282
private theorem box27034_8_gram274_checked : box27034_8_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram272_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram274_run box27034_8_gram274_left_eq box27034_8_gram274_right_eq box27034_8_gram275_checked box27034_8_gram282_checked

def box27034_8_gram272 : Tree 12 := .split 1 0x6120 4 6 (-160892363325204) box27034_8_gram273 box27034_8_gram274
private theorem box27034_8_gram272_checked : box27034_8_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram242_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram272_run box27034_8_gram272_left_eq box27034_8_gram272_right_eq box27034_8_gram273_checked box27034_8_gram274_checked

def box27034_8_gram242 : Tree 12 := .split 1 0xb310 0 6 (160892363325204) box27034_8_gram243 box27034_8_gram272
private theorem box27034_8_gram242_checked : box27034_8_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram210_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram242_run box27034_8_gram242_left_eq box27034_8_gram242_right_eq box27034_8_gram243_checked box27034_8_gram272_checked

def box27034_8_gram210 : Tree 12 := .split 2 0xb4966394 0 11 (65818790487638) box27034_8_gram211 box27034_8_gram242
theorem box27034_8_gram210_checked : box27034_8_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram209_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram210_run box27034_8_gram210_left_eq box27034_8_gram210_right_eq box27034_8_gram211_checked box27034_8_gram242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

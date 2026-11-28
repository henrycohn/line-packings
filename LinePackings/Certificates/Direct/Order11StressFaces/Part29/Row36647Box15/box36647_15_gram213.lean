module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram212_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_15_gram213_run0 : Option (Grid 11) := box36647_15_gram213_run0Rows.map Grid.ofRows
private theorem box36647_15_gram213_run0_eq : (box36647_15_gram212_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a261a5a265)) = box36647_15_gram213_run0 := by decide +kernel

private def box36647_15_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram213_run0.bind (run row36647Orientation.signs 2 0xa26565a2))).map Grid.toRows)
private def box36647_15_gram213_run8 : Option (Grid 11) := box36647_15_gram213_run8Rows.map Grid.ofRows
private theorem box36647_15_gram213_run8_eq : (box36647_15_gram213_run0.bind (run row36647Orientation.signs 2 0xa26565a2)) = box36647_15_gram213_run8 := by decide +kernel

private theorem box36647_15_gram213_run : box36647_15_gram212_left.bind (run row36647Orientation.signs 10 0xa26565a2a26565a2a26565a2a26565a261a5a265) = box36647_15_gram213_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa26565a2a26565a2a26565a2a26565a261a5a265 box36647_15_gram213_run0_eq (box36647_15_gram213_run8_eq)

private def box36647_15_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram213_run8 0 0 4 5 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram213_left : Option (Grid 11) := box36647_15_gram213_leftRows.map Grid.ofRows
private theorem box36647_15_gram213_left_eq : splitChild? row36647Orientation.signs box36647_15_gram213_run8 0 0 4 5 (78309170554478) false = box36647_15_gram213_left := by decide +kernel

private def box36647_15_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram213_run8 0 0 4 5 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram213_right : Option (Grid 11) := box36647_15_gram213_rightRows.map Grid.ofRows
private theorem box36647_15_gram213_right_eq : splitChild? row36647Orientation.signs box36647_15_gram213_run8 0 0 4 5 (78309170554478) true = box36647_15_gram213_right := by decide +kernel

private def box36647_15_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram213_left.bind (run row36647Orientation.signs 8 0xa4524251216521a6615465a2619491549564))).map Grid.toRows)
private def box36647_15_gram214_run0 : Option (Grid 11) := box36647_15_gram214_run0Rows.map Grid.ofRows
private theorem box36647_15_gram214_run0_eq : (box36647_15_gram213_left.bind (run row36647Orientation.signs 8 0xa4524251216521a6615465a2619491549564)) = box36647_15_gram214_run0 := by decide +kernel

private def box36647_15_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram214_run0.bind (run row36647Orientation.signs 1 0xa452))).map Grid.toRows)
private def box36647_15_gram214_run8 : Option (Grid 11) := box36647_15_gram214_run8Rows.map Grid.ofRows
private theorem box36647_15_gram214_run8_eq : (box36647_15_gram214_run0.bind (run row36647Orientation.signs 1 0xa452)) = box36647_15_gram214_run8 := by decide +kernel

private theorem box36647_15_gram214_run : box36647_15_gram213_left.bind (run row36647Orientation.signs 9 0xa4524251216521a6615465a2619491549564) = box36647_15_gram214_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa4524251216521a6615465a2619491549564 box36647_15_gram214_run0_eq (box36647_15_gram214_run8_eq)

private def box36647_15_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram214_run8 0 0 4 6 (-176538294099918) false).map Grid.toRows)
private def box36647_15_gram214_left : Option (Grid 11) := box36647_15_gram214_leftRows.map Grid.ofRows
private theorem box36647_15_gram214_left_eq : splitChild? row36647Orientation.signs box36647_15_gram214_run8 0 0 4 6 (-176538294099918) false = box36647_15_gram214_left := by decide +kernel

private def box36647_15_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram214_run8 0 0 4 6 (-176538294099918) true).map Grid.toRows)
private def box36647_15_gram214_right : Option (Grid 11) := box36647_15_gram214_rightRows.map Grid.ofRows
private theorem box36647_15_gram214_right_eq : splitChild? row36647Orientation.signs box36647_15_gram214_run8 0 0 4 6 (-176538294099918) true = box36647_15_gram214_right := by decide +kernel

private def box36647_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram214_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_15_gram215_run0 : Option (Grid 11) := box36647_15_gram215_run0Rows.map Grid.ofRows
private theorem box36647_15_gram215_run0_eq : (box36647_15_gram214_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_15_gram215_run0 := by decide +kernel

private theorem box36647_15_gram215_run : box36647_15_gram214_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_15_gram215_run0 :=
  box36647_15_gram215_run0_eq

private def box36647_15_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram215_run0 0 0 4 5 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram215_left : Option (Grid 11) := box36647_15_gram215_leftRows.map Grid.ofRows
private theorem box36647_15_gram215_left_eq : splitChild? row36647Orientation.signs box36647_15_gram215_run0 0 0 4 5 (66030530111298) false = box36647_15_gram215_left := by decide +kernel

private def box36647_15_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram215_run0 0 0 4 5 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram215_right : Option (Grid 11) := box36647_15_gram215_rightRows.map Grid.ofRows
private theorem box36647_15_gram215_right_eq : splitChild? row36647Orientation.signs box36647_15_gram215_run0 0 0 4 5 (66030530111298) true = box36647_15_gram215_right := by decide +kernel

private def box36647_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram215_left.bind (run row36647Orientation.signs 4 0x904140515021a465))).map Grid.toRows)
private def box36647_15_gram216_run0 : Option (Grid 11) := box36647_15_gram216_run0Rows.map Grid.ofRows
private theorem box36647_15_gram216_run0_eq : (box36647_15_gram215_left.bind (run row36647Orientation.signs 4 0x904140515021a465)) = box36647_15_gram216_run0 := by decide +kernel

private theorem box36647_15_gram216_run : box36647_15_gram215_left.bind (run row36647Orientation.signs 4 0x904140515021a465) = box36647_15_gram216_run0 :=
  box36647_15_gram216_run0_eq

private def box36647_15_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram216_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram216_left : Option (Grid 11) := box36647_15_gram216_leftRows.map Grid.ofRows
private theorem box36647_15_gram216_left_eq : splitChild? row36647Orientation.signs box36647_15_gram216_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram216_left := by decide +kernel

private def box36647_15_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram216_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram216_right : Option (Grid 11) := box36647_15_gram216_rightRows.map Grid.ofRows
private theorem box36647_15_gram216_right_eq : splitChild? row36647Orientation.signs box36647_15_gram216_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram216_right := by decide +kernel

private def box36647_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram216_left.bind (run row36647Orientation.signs 8 0x21707120721071547083874282a980a998647254749290a186a4a9649254725491547492a062605250217495a46592654265a1652165869495646154))).map Grid.toRows)
private def box36647_15_gram217_run0 : Option (Grid 11) := box36647_15_gram217_run0Rows.map Grid.ofRows
private theorem box36647_15_gram217_run0_eq : (box36647_15_gram216_left.bind (run row36647Orientation.signs 8 0x21707120721071547083874282a980a998647254749290a186a4a9649254725491547492a062605250217495a46592654265a1652165869495646154)) = box36647_15_gram217_run0 := by decide +kernel

private def box36647_15_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram217_run0.bind (run row36647Orientation.signs 8 0x21707120721071547083874282a980a998647254749290a186a4a9649254725491547492a062605250217495))).map Grid.toRows)
private def box36647_15_gram217_run8 : Option (Grid 11) := box36647_15_gram217_run8Rows.map Grid.ofRows
private theorem box36647_15_gram217_run8_eq : (box36647_15_gram217_run0.bind (run row36647Orientation.signs 8 0x21707120721071547083874282a980a998647254749290a186a4a9649254725491547492a062605250217495)) = box36647_15_gram217_run8 := by decide +kernel

private def box36647_15_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram217_run8.bind (run row36647Orientation.signs 8 0x21707120721071547083874282a980a998647254749290a186a4a964))).map Grid.toRows)
private def box36647_15_gram217_run16 : Option (Grid 11) := box36647_15_gram217_run16Rows.map Grid.ofRows
private theorem box36647_15_gram217_run16_eq : (box36647_15_gram217_run8.bind (run row36647Orientation.signs 8 0x21707120721071547083874282a980a998647254749290a186a4a964)) = box36647_15_gram217_run16 := by decide +kernel

private def box36647_15_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram217_run16.bind (run row36647Orientation.signs 6 0x217071207210715470838742))).map Grid.toRows)
private def box36647_15_gram217_run24 : Option (Grid 11) := box36647_15_gram217_run24Rows.map Grid.ofRows
private theorem box36647_15_gram217_run24_eq : (box36647_15_gram217_run16.bind (run row36647Orientation.signs 6 0x217071207210715470838742)) = box36647_15_gram217_run24 := by decide +kernel

private theorem box36647_15_gram217_run : box36647_15_gram216_left.bind (run row36647Orientation.signs 30 0x21707120721071547083874282a980a998647254749290a186a4a9649254725491547492a062605250217495a46592654265a1652165869495646154) = box36647_15_gram217_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x21707120721071547083874282a980a998647254749290a186a4a9649254725491547492a062605250217495a46592654265a1652165869495646154 box36647_15_gram217_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x21707120721071547083874282a980a998647254749290a186a4a9649254725491547492a062605250217495 box36647_15_gram217_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x21707120721071547083874282a980a998647254749290a186a4a964 box36647_15_gram217_run16_eq (box36647_15_gram217_run24_eq)))

def box36647_15_gram217 : Tree 11 := .close 30 0x21707120721071547083874282a980a998647254749290a186a4a9649254725491547492a062605250217495a46592654265a1652165869495646154
private theorem box36647_15_gram217_checked : box36647_15_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram216_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram217_run (by decide +kernel)

private def box36647_15_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram216_right.bind (run row36647Orientation.signs 8 0x7021217071207210725471547083879274928092984290a182a9a96498649254725491547492a062605260515021a46592654265a165216586a495646154))).map Grid.toRows)
private def box36647_15_gram218_run0 : Option (Grid 11) := box36647_15_gram218_run0Rows.map Grid.ofRows
private theorem box36647_15_gram218_run0_eq : (box36647_15_gram216_right.bind (run row36647Orientation.signs 8 0x7021217071207210725471547083879274928092984290a182a9a96498649254725491547492a062605260515021a46592654265a165216586a495646154)) = box36647_15_gram218_run0 := by decide +kernel

private def box36647_15_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram218_run0.bind (run row36647Orientation.signs 8 0x7021217071207210725471547083879274928092984290a182a9a96498649254725491547492a062605260515021))).map Grid.toRows)
private def box36647_15_gram218_run8 : Option (Grid 11) := box36647_15_gram218_run8Rows.map Grid.ofRows
private theorem box36647_15_gram218_run8_eq : (box36647_15_gram218_run0.bind (run row36647Orientation.signs 8 0x7021217071207210725471547083879274928092984290a182a9a96498649254725491547492a062605260515021)) = box36647_15_gram218_run8 := by decide +kernel

private def box36647_15_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram218_run8.bind (run row36647Orientation.signs 8 0x7021217071207210725471547083879274928092984290a182a9a9649864))).map Grid.toRows)
private def box36647_15_gram218_run16 : Option (Grid 11) := box36647_15_gram218_run16Rows.map Grid.ofRows
private theorem box36647_15_gram218_run16_eq : (box36647_15_gram218_run8.bind (run row36647Orientation.signs 8 0x7021217071207210725471547083879274928092984290a182a9a9649864)) = box36647_15_gram218_run16 := by decide +kernel

private def box36647_15_gram218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram218_run16.bind (run row36647Orientation.signs 7 0x7021217071207210725471547083))).map Grid.toRows)
private def box36647_15_gram218_run24 : Option (Grid 11) := box36647_15_gram218_run24Rows.map Grid.ofRows
private theorem box36647_15_gram218_run24_eq : (box36647_15_gram218_run16.bind (run row36647Orientation.signs 7 0x7021217071207210725471547083)) = box36647_15_gram218_run24 := by decide +kernel

private theorem box36647_15_gram218_run : box36647_15_gram216_right.bind (run row36647Orientation.signs 31 0x7021217071207210725471547083879274928092984290a182a9a96498649254725491547492a062605260515021a46592654265a165216586a495646154) = box36647_15_gram218_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x7021217071207210725471547083879274928092984290a182a9a96498649254725491547492a062605260515021a46592654265a165216586a495646154 box36647_15_gram218_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x7021217071207210725471547083879274928092984290a182a9a96498649254725491547492a062605260515021 box36647_15_gram218_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x7021217071207210725471547083879274928092984290a182a9a9649864 box36647_15_gram218_run16_eq (box36647_15_gram218_run24_eq)))

def box36647_15_gram218 : Tree 11 := .close 31 0x7021217071207210725471547083879274928092984290a182a9a96498649254725491547492a062605260515021a46592654265a165216586a495646154
private theorem box36647_15_gram218_checked : box36647_15_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram216_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram218_run (by decide +kernel)

def box36647_15_gram216 : Tree 11 := .split 4 0x904140515021a465 4 6 (-188816934543098) box36647_15_gram217 box36647_15_gram218
private theorem box36647_15_gram216_checked : box36647_15_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram215_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram216_run box36647_15_gram216_left_eq box36647_15_gram216_right_eq box36647_15_gram217_checked box36647_15_gram218_checked

private def box36647_15_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram215_right.bind (run row36647Orientation.signs 8 0x90419154a062605240515021a4652165956461544251))).map Grid.toRows)
private def box36647_15_gram219_run0 : Option (Grid 11) := box36647_15_gram219_run0Rows.map Grid.ofRows
private theorem box36647_15_gram219_run0_eq : (box36647_15_gram215_right.bind (run row36647Orientation.signs 8 0x90419154a062605240515021a4652165956461544251)) = box36647_15_gram219_run0 := by decide +kernel

private def box36647_15_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram219_run0.bind (run row36647Orientation.signs 3 0x90419154a062))).map Grid.toRows)
private def box36647_15_gram219_run8 : Option (Grid 11) := box36647_15_gram219_run8Rows.map Grid.ofRows
private theorem box36647_15_gram219_run8_eq : (box36647_15_gram219_run0.bind (run row36647Orientation.signs 3 0x90419154a062)) = box36647_15_gram219_run8 := by decide +kernel

private theorem box36647_15_gram219_run : box36647_15_gram215_right.bind (run row36647Orientation.signs 11 0x90419154a062605240515021a4652165956461544251) = box36647_15_gram219_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x90419154a062605240515021a4652165956461544251 box36647_15_gram219_run0_eq (box36647_15_gram219_run8_eq)

private def box36647_15_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram219_run8 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram219_left : Option (Grid 11) := box36647_15_gram219_leftRows.map Grid.ofRows
private theorem box36647_15_gram219_left_eq : splitChild? row36647Orientation.signs box36647_15_gram219_run8 0 0 4 6 (-188816934543098) false = box36647_15_gram219_left := by decide +kernel

private def box36647_15_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram219_run8 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram219_right : Option (Grid 11) := box36647_15_gram219_rightRows.map Grid.ofRows
private theorem box36647_15_gram219_right_eq : splitChild? row36647Orientation.signs box36647_15_gram219_run8 0 0 4 6 (-188816934543098) true = box36647_15_gram219_right := by decide +kernel

private def box36647_15_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram219_left.bind (run row36647Orientation.signs 8 0x95747451712072547083874282a980a998647492a062605290a150a186a4a964925472549154749242a67495a46592654265a165869495646154))).map Grid.toRows)
private def box36647_15_gram220_run0 : Option (Grid 11) := box36647_15_gram220_run0Rows.map Grid.ofRows
private theorem box36647_15_gram220_run0_eq : (box36647_15_gram219_left.bind (run row36647Orientation.signs 8 0x95747451712072547083874282a980a998647492a062605290a150a186a4a964925472549154749242a67495a46592654265a165869495646154)) = box36647_15_gram220_run0 := by decide +kernel

private def box36647_15_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram220_run0.bind (run row36647Orientation.signs 8 0x95747451712072547083874282a980a998647492a062605290a150a186a4a964925472549154749242a6))).map Grid.toRows)
private def box36647_15_gram220_run8 : Option (Grid 11) := box36647_15_gram220_run8Rows.map Grid.ofRows
private theorem box36647_15_gram220_run8_eq : (box36647_15_gram220_run0.bind (run row36647Orientation.signs 8 0x95747451712072547083874282a980a998647492a062605290a150a186a4a964925472549154749242a6)) = box36647_15_gram220_run8 := by decide +kernel

private def box36647_15_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram220_run8.bind (run row36647Orientation.signs 8 0x95747451712072547083874282a980a998647492a062605290a1))).map Grid.toRows)
private def box36647_15_gram220_run16 : Option (Grid 11) := box36647_15_gram220_run16Rows.map Grid.ofRows
private theorem box36647_15_gram220_run16_eq : (box36647_15_gram220_run8.bind (run row36647Orientation.signs 8 0x95747451712072547083874282a980a998647492a062605290a1)) = box36647_15_gram220_run16 := by decide +kernel

private def box36647_15_gram220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram220_run16.bind (run row36647Orientation.signs 5 0x95747451712072547083))).map Grid.toRows)
private def box36647_15_gram220_run24 : Option (Grid 11) := box36647_15_gram220_run24Rows.map Grid.ofRows
private theorem box36647_15_gram220_run24_eq : (box36647_15_gram220_run16.bind (run row36647Orientation.signs 5 0x95747451712072547083)) = box36647_15_gram220_run24 := by decide +kernel

private theorem box36647_15_gram220_run : box36647_15_gram219_left.bind (run row36647Orientation.signs 29 0x95747451712072547083874282a980a998647492a062605290a150a186a4a964925472549154749242a67495a46592654265a165869495646154) = box36647_15_gram220_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x95747451712072547083874282a980a998647492a062605290a150a186a4a964925472549154749242a67495a46592654265a165869495646154 box36647_15_gram220_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x95747451712072547083874282a980a998647492a062605290a150a186a4a964925472549154749242a6 box36647_15_gram220_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x95747451712072547083874282a980a998647492a062605290a1 box36647_15_gram220_run16_eq (box36647_15_gram220_run24_eq)))

def box36647_15_gram220 : Tree 11 := .close 29 0x95747451712072547083874282a980a998647492a062605290a150a186a4a964925472549154749242a67495a46592654265a165869495646154
private theorem box36647_15_gram220_checked : box36647_15_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram219_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram220_run (by decide +kernel)

private def box36647_15_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram219_right.bind (run row36647Orientation.signs 8 0x80738072874270a1a7517451712082a972547154708374929842874270a182a980a9a765a964986476549254725471547492a062605290a150a15021a46592654265a165216586a4a96495646154))).map Grid.toRows)
private def box36647_15_gram221_run0 : Option (Grid 11) := box36647_15_gram221_run0Rows.map Grid.ofRows
private theorem box36647_15_gram221_run0_eq : (box36647_15_gram219_right.bind (run row36647Orientation.signs 8 0x80738072874270a1a7517451712082a972547154708374929842874270a182a980a9a765a964986476549254725471547492a062605290a150a15021a46592654265a165216586a4a96495646154)) = box36647_15_gram221_run0 := by decide +kernel

private def box36647_15_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram221_run0.bind (run row36647Orientation.signs 8 0x80738072874270a1a7517451712082a972547154708374929842874270a182a980a9a765a964986476549254725471547492a062605290a150a15021a465))).map Grid.toRows)
private def box36647_15_gram221_run8 : Option (Grid 11) := box36647_15_gram221_run8Rows.map Grid.ofRows
private theorem box36647_15_gram221_run8_eq : (box36647_15_gram221_run0.bind (run row36647Orientation.signs 8 0x80738072874270a1a7517451712082a972547154708374929842874270a182a980a9a765a964986476549254725471547492a062605290a150a15021a465)) = box36647_15_gram221_run8 := by decide +kernel

private def box36647_15_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram221_run8.bind (run row36647Orientation.signs 8 0x80738072874270a1a7517451712082a972547154708374929842874270a182a980a9a765a9649864765492547254))).map Grid.toRows)
private def box36647_15_gram221_run16 : Option (Grid 11) := box36647_15_gram221_run16Rows.map Grid.ofRows
private theorem box36647_15_gram221_run16_eq : (box36647_15_gram221_run8.bind (run row36647Orientation.signs 8 0x80738072874270a1a7517451712082a972547154708374929842874270a182a980a9a765a9649864765492547254)) = box36647_15_gram221_run16 := by decide +kernel

private def box36647_15_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram221_run16.bind (run row36647Orientation.signs 8 0x80738072874270a1a7517451712082a972547154708374929842874270a1))).map Grid.toRows)
private def box36647_15_gram221_run24 : Option (Grid 11) := box36647_15_gram221_run24Rows.map Grid.ofRows
private theorem box36647_15_gram221_run24_eq : (box36647_15_gram221_run16.bind (run row36647Orientation.signs 8 0x80738072874270a1a7517451712082a972547154708374929842874270a1)) = box36647_15_gram221_run24 := by decide +kernel

private def box36647_15_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram221_run24.bind (run row36647Orientation.signs 7 0x80738072874270a1a75174517120))).map Grid.toRows)
private def box36647_15_gram221_run32 : Option (Grid 11) := box36647_15_gram221_run32Rows.map Grid.ofRows
private theorem box36647_15_gram221_run32_eq : (box36647_15_gram221_run24.bind (run row36647Orientation.signs 7 0x80738072874270a1a75174517120)) = box36647_15_gram221_run32 := by decide +kernel

private theorem box36647_15_gram221_run : box36647_15_gram219_right.bind (run row36647Orientation.signs 39 0x80738072874270a1a7517451712082a972547154708374929842874270a182a980a9a765a964986476549254725471547492a062605290a150a15021a46592654265a165216586a4a96495646154) = box36647_15_gram221_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x80738072874270a1a7517451712082a972547154708374929842874270a182a980a9a765a964986476549254725471547492a062605290a150a15021a46592654265a165216586a4a96495646154 box36647_15_gram221_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x80738072874270a1a7517451712082a972547154708374929842874270a182a980a9a765a964986476549254725471547492a062605290a150a15021a465 box36647_15_gram221_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x80738072874270a1a7517451712082a972547154708374929842874270a182a980a9a765a9649864765492547254 box36647_15_gram221_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x80738072874270a1a7517451712082a972547154708374929842874270a1 box36647_15_gram221_run24_eq (box36647_15_gram221_run32_eq))))

def box36647_15_gram221 : Tree 11 := .close 39 0x80738072874270a1a7517451712082a972547154708374929842874270a182a980a9a765a964986476549254725471547492a062605290a150a15021a46592654265a165216586a4a96495646154
private theorem box36647_15_gram221_checked : box36647_15_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram219_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram221_run (by decide +kernel)

def box36647_15_gram219 : Tree 11 := .split 11 0x90419154a062605240515021a4652165956461544251 4 6 (-188816934543098) box36647_15_gram220 box36647_15_gram221
private theorem box36647_15_gram219_checked : box36647_15_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram215_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram219_run box36647_15_gram219_left_eq box36647_15_gram219_right_eq box36647_15_gram220_checked box36647_15_gram221_checked

def box36647_15_gram215 : Tree 11 := .split 1 0x8694 4 5 (66030530111298) box36647_15_gram216 box36647_15_gram219
private theorem box36647_15_gram215_checked : box36647_15_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram214_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram215_run box36647_15_gram215_left_eq box36647_15_gram215_right_eq box36647_15_gram216_checked box36647_15_gram219_checked

private def box36647_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram214_right.bind (run row36647Orientation.signs 8 0x82a686a49164915460525021a465426595646154))).map Grid.toRows)
private def box36647_15_gram222_run0 : Option (Grid 11) := box36647_15_gram222_run0Rows.map Grid.ofRows
private theorem box36647_15_gram222_run0_eq : (box36647_15_gram214_right.bind (run row36647Orientation.signs 8 0x82a686a49164915460525021a465426595646154)) = box36647_15_gram222_run0 := by decide +kernel

private def box36647_15_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram222_run0.bind (run row36647Orientation.signs 2 0x82a686a4))).map Grid.toRows)
private def box36647_15_gram222_run8 : Option (Grid 11) := box36647_15_gram222_run8Rows.map Grid.ofRows
private theorem box36647_15_gram222_run8_eq : (box36647_15_gram222_run0.bind (run row36647Orientation.signs 2 0x82a686a4)) = box36647_15_gram222_run8 := by decide +kernel

private theorem box36647_15_gram222_run : box36647_15_gram214_right.bind (run row36647Orientation.signs 10 0x82a686a49164915460525021a465426595646154) = box36647_15_gram222_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x82a686a49164915460525021a465426595646154 box36647_15_gram222_run0_eq (box36647_15_gram222_run8_eq)

private def box36647_15_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram222_run8 0 0 4 5 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram222_left : Option (Grid 11) := box36647_15_gram222_leftRows.map Grid.ofRows
private theorem box36647_15_gram222_left_eq : splitChild? row36647Orientation.signs box36647_15_gram222_run8 0 0 4 5 (66030530111298) false = box36647_15_gram222_left := by decide +kernel

private def box36647_15_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram222_run8 0 0 4 5 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram222_right : Option (Grid 11) := box36647_15_gram222_rightRows.map Grid.ofRows
private theorem box36647_15_gram222_right_eq : splitChild? row36647Orientation.signs box36647_15_gram222_run8 0 0 4 5 (66030530111298) true = box36647_15_gram222_right := by decide +kernel

private def box36647_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram222_left.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492a062984290a160a1904182a9a9649864925472547492a062a452605240515021a4654265a16521659564925461544251))).map Grid.toRows)
private def box36647_15_gram223_run0 : Option (Grid 11) := box36647_15_gram223_run0Rows.map Grid.ofRows
private theorem box36647_15_gram223_run0_eq : (box36647_15_gram222_left.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492a062984290a160a1904182a9a9649864925472547492a062a452605240515021a4654265a16521659564925461544251)) = box36647_15_gram223_run0 := by decide +kernel

private def box36647_15_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram223_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492a062984290a160a1904182a9a9649864925472547492a062a452605240515021))).map Grid.toRows)
private def box36647_15_gram223_run8 : Option (Grid 11) := box36647_15_gram223_run8Rows.map Grid.ofRows
private theorem box36647_15_gram223_run8_eq : (box36647_15_gram223_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492a062984290a160a1904182a9a9649864925472547492a062a452605240515021)) = box36647_15_gram223_run8 := by decide +kernel

private def box36647_15_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram223_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492a062984290a160a1904182a9a9649864))).map Grid.toRows)
private def box36647_15_gram223_run16 : Option (Grid 11) := box36647_15_gram223_run16Rows.map Grid.ofRows
private theorem box36647_15_gram223_run16_eq : (box36647_15_gram223_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492a062984290a160a1904182a9a9649864)) = box36647_15_gram223_run16 := by decide +kernel

private def box36647_15_gram223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram223_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492))).map Grid.toRows)
private def box36647_15_gram223_run24 : Option (Grid 11) := box36647_15_gram223_run24Rows.map Grid.ofRows
private theorem box36647_15_gram223_run24_eq : (box36647_15_gram223_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492)) = box36647_15_gram223_run24 := by decide +kernel

private def box36647_15_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram223_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874290a170a160a1))).map Grid.toRows)
private def box36647_15_gram223_run32 : Option (Grid 11) := box36647_15_gram223_run32Rows.map Grid.ofRows
private theorem box36647_15_gram223_run32_eq : (box36647_15_gram223_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0629842874290a170a160a1)) = box36647_15_gram223_run32 := by decide +kernel

private def box36647_15_gram223_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram223_run32.bind (run row36647Orientation.signs 3 0x40a990a840a8))).map Grid.toRows)
private def box36647_15_gram223_run40 : Option (Grid 11) := box36647_15_gram223_run40Rows.map Grid.ofRows
private theorem box36647_15_gram223_run40_eq : (box36647_15_gram223_run32.bind (run row36647Orientation.signs 3 0x40a990a840a8)) = box36647_15_gram223_run40 := by decide +kernel

private theorem box36647_15_gram223_run : box36647_15_gram222_left.bind (run row36647Orientation.signs 43 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492a062984290a160a1904182a9a9649864925472547492a062a452605240515021a4654265a16521659564925461544251) = box36647_15_gram223_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492a062984290a160a1904182a9a9649864925472547492a062a452605240515021a4654265a16521659564925461544251 box36647_15_gram223_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492a062984290a160a1904182a9a9649864925472547492a062a452605240515021 box36647_15_gram223_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492a062984290a160a1904182a9a9649864 box36647_15_gram223_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492 box36647_15_gram223_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x40a990a840a8a0988073a0629842874290a170a160a1 box36647_15_gram223_run32_eq (box36647_15_gram223_run40_eq)))))

def box36647_15_gram223 : Tree 11 := .close 43 0x40a990a840a8a0988073a0629842874290a170a160a182a980a971a5a7657654725471547492a062984290a160a1904182a9a9649864925472547492a062a452605240515021a4654265a16521659564925461544251
private theorem box36647_15_gram223_checked : box36647_15_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram222_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram223_run (by decide +kernel)

private def box36647_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram222_right.bind (run row36647Orientation.signs 8 0x7210716576547254715470547083879274928092984290a140519041a021502182a9a1652165a964986492649164925491546154a062a45295426451425140519541))).map Grid.toRows)
private def box36647_15_gram224_run0 : Option (Grid 11) := box36647_15_gram224_run0Rows.map Grid.ofRows
private theorem box36647_15_gram224_run0_eq : (box36647_15_gram222_right.bind (run row36647Orientation.signs 8 0x7210716576547254715470547083879274928092984290a140519041a021502182a9a1652165a964986492649164925491546154a062a45295426451425140519541)) = box36647_15_gram224_run0 := by decide +kernel

private def box36647_15_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram224_run0.bind (run row36647Orientation.signs 8 0x7210716576547254715470547083879274928092984290a140519041a021502182a9a1652165a96498649264916492549154))).map Grid.toRows)
private def box36647_15_gram224_run8 : Option (Grid 11) := box36647_15_gram224_run8Rows.map Grid.ofRows
private theorem box36647_15_gram224_run8_eq : (box36647_15_gram224_run0.bind (run row36647Orientation.signs 8 0x7210716576547254715470547083879274928092984290a140519041a021502182a9a1652165a96498649264916492549154)) = box36647_15_gram224_run8 := by decide +kernel

private def box36647_15_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram224_run8.bind (run row36647Orientation.signs 8 0x7210716576547254715470547083879274928092984290a140519041a021502182a9))).map Grid.toRows)
private def box36647_15_gram224_run16 : Option (Grid 11) := box36647_15_gram224_run16Rows.map Grid.ofRows
private theorem box36647_15_gram224_run16_eq : (box36647_15_gram224_run8.bind (run row36647Orientation.signs 8 0x7210716576547254715470547083879274928092984290a140519041a021502182a9)) = box36647_15_gram224_run16 := by decide +kernel

private def box36647_15_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram224_run16.bind (run row36647Orientation.signs 8 0x721071657654725471547054708387927492))).map Grid.toRows)
private def box36647_15_gram224_run24 : Option (Grid 11) := box36647_15_gram224_run24Rows.map Grid.ofRows
private theorem box36647_15_gram224_run24_eq : (box36647_15_gram224_run16.bind (run row36647Orientation.signs 8 0x721071657654725471547054708387927492)) = box36647_15_gram224_run24 := by decide +kernel

private def box36647_15_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram224_run24.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_15_gram224_run32 : Option (Grid 11) := box36647_15_gram224_run32Rows.map Grid.ofRows
private theorem box36647_15_gram224_run32_eq : (box36647_15_gram224_run24.bind (run row36647Orientation.signs 1 0x7210)) = box36647_15_gram224_run32 := by decide +kernel

private theorem box36647_15_gram224_run : box36647_15_gram222_right.bind (run row36647Orientation.signs 33 0x7210716576547254715470547083879274928092984290a140519041a021502182a9a1652165a964986492649164925491546154a062a45295426451425140519541) = box36647_15_gram224_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x7210716576547254715470547083879274928092984290a140519041a021502182a9a1652165a964986492649164925491546154a062a45295426451425140519541 box36647_15_gram224_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x7210716576547254715470547083879274928092984290a140519041a021502182a9a1652165a96498649264916492549154 box36647_15_gram224_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x7210716576547254715470547083879274928092984290a140519041a021502182a9 box36647_15_gram224_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x721071657654725471547054708387927492 box36647_15_gram224_run24_eq (box36647_15_gram224_run32_eq))))

def box36647_15_gram224 : Tree 11 := .close 33 0x7210716576547254715470547083879274928092984290a140519041a021502182a9a1652165a964986492649164925491546154a062a45295426451425140519541
private theorem box36647_15_gram224_checked : box36647_15_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram222_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram224_run (by decide +kernel)

def box36647_15_gram222 : Tree 11 := .split 10 0x82a686a49164915460525021a465426595646154 4 5 (66030530111298) box36647_15_gram223 box36647_15_gram224
private theorem box36647_15_gram222_checked : box36647_15_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram214_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram222_run box36647_15_gram222_left_eq box36647_15_gram222_right_eq box36647_15_gram223_checked box36647_15_gram224_checked

def box36647_15_gram214 : Tree 11 := .split 9 0xa4524251216521a6615465a2619491549564 4 6 (-176538294099918) box36647_15_gram215 box36647_15_gram222
private theorem box36647_15_gram214_checked : box36647_15_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram213_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram214_run box36647_15_gram214_left_eq box36647_15_gram214_right_eq box36647_15_gram215_checked box36647_15_gram222_checked

private def box36647_15_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram213_right.bind (run row36647Orientation.signs 8 0x65a2a2656194915465a2a265956465a2))).map Grid.toRows)
private def box36647_15_gram225_run0 : Option (Grid 11) := box36647_15_gram225_run0Rows.map Grid.ofRows
private theorem box36647_15_gram225_run0_eq : (box36647_15_gram213_right.bind (run row36647Orientation.signs 8 0x65a2a2656194915465a2a265956465a2)) = box36647_15_gram225_run0 := by decide +kernel

private theorem box36647_15_gram225_run : box36647_15_gram213_right.bind (run row36647Orientation.signs 8 0x65a2a2656194915465a2a265956465a2) = box36647_15_gram225_run0 :=
  box36647_15_gram225_run0_eq

private def box36647_15_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram225_run0 0 0 4 6 (-176538294099918) false).map Grid.toRows)
private def box36647_15_gram225_left : Option (Grid 11) := box36647_15_gram225_leftRows.map Grid.ofRows
private theorem box36647_15_gram225_left_eq : splitChild? row36647Orientation.signs box36647_15_gram225_run0 0 0 4 6 (-176538294099918) false = box36647_15_gram225_left := by decide +kernel

private def box36647_15_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram225_run0 0 0 4 6 (-176538294099918) true).map Grid.toRows)
private def box36647_15_gram225_right : Option (Grid 11) := box36647_15_gram225_rightRows.map Grid.ofRows
private theorem box36647_15_gram225_right_eq : splitChild? row36647Orientation.signs box36647_15_gram225_run0 0 0 4 6 (-176538294099918) true = box36647_15_gram225_right := by decide +kernel

private def box36647_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram225_left.bind (run row36647Orientation.signs 6 0x5021216521a6a49686946154))).map Grid.toRows)
private def box36647_15_gram226_run0 : Option (Grid 11) := box36647_15_gram226_run0Rows.map Grid.ofRows
private theorem box36647_15_gram226_run0_eq : (box36647_15_gram225_left.bind (run row36647Orientation.signs 6 0x5021216521a6a49686946154)) = box36647_15_gram226_run0 := by decide +kernel

private theorem box36647_15_gram226_run : box36647_15_gram225_left.bind (run row36647Orientation.signs 6 0x5021216521a6a49686946154) = box36647_15_gram226_run0 :=
  box36647_15_gram226_run0_eq

private def box36647_15_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram226_run0 0 0 4 5 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram226_left : Option (Grid 11) := box36647_15_gram226_leftRows.map Grid.ofRows
private theorem box36647_15_gram226_left_eq : splitChild? row36647Orientation.signs box36647_15_gram226_run0 0 0 4 5 (90587810997658) false = box36647_15_gram226_left := by decide +kernel

private def box36647_15_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram226_run0 0 0 4 5 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram226_right : Option (Grid 11) := box36647_15_gram226_rightRows.map Grid.ofRows
private theorem box36647_15_gram226_right_eq : splitChild? row36647Orientation.signs box36647_15_gram226_run0 0 0 4 5 (90587810997658) true = box36647_15_gram226_right := by decide +kernel

private def box36647_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram226_left.bind (run row36647Orientation.signs 8 0x9154a062605290415021a4654265216595649154615442514051))).map Grid.toRows)
private def box36647_15_gram227_run0 : Option (Grid 11) := box36647_15_gram227_run0Rows.map Grid.ofRows
private theorem box36647_15_gram227_run0_eq : (box36647_15_gram226_left.bind (run row36647Orientation.signs 8 0x9154a062605290415021a4654265216595649154615442514051)) = box36647_15_gram227_run0 := by decide +kernel

private def box36647_15_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram227_run0.bind (run row36647Orientation.signs 5 0x9154a062605290415021))).map Grid.toRows)
private def box36647_15_gram227_run8 : Option (Grid 11) := box36647_15_gram227_run8Rows.map Grid.ofRows
private theorem box36647_15_gram227_run8_eq : (box36647_15_gram227_run0.bind (run row36647Orientation.signs 5 0x9154a062605290415021)) = box36647_15_gram227_run8 := by decide +kernel

private theorem box36647_15_gram227_run : box36647_15_gram226_left.bind (run row36647Orientation.signs 13 0x9154a062605290415021a4654265216595649154615442514051) = box36647_15_gram227_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x9154a062605290415021a4654265216595649154615442514051 box36647_15_gram227_run0_eq (box36647_15_gram227_run8_eq)

private def box36647_15_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram227_run8 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram227_left : Option (Grid 11) := box36647_15_gram227_leftRows.map Grid.ofRows
private theorem box36647_15_gram227_left_eq : splitChild? row36647Orientation.signs box36647_15_gram227_run8 0 0 4 6 (-188816934543098) false = box36647_15_gram227_left := by decide +kernel

private def box36647_15_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram227_run8 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram227_right : Option (Grid 11) := box36647_15_gram227_rightRows.map Grid.ofRows
private theorem box36647_15_gram227_right_eq : splitChild? row36647Orientation.signs box36647_15_gram227_run8 0 0 4 6 (-188816934543098) true = box36647_15_gram227_right := by decide +kernel

private def box36647_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram227_left.bind (run row36647Orientation.signs 8 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062874260a182a980a998647492a06290a160a192a686a4a9649154a062605250a150217495a465a1652165869495646154))).map Grid.toRows)
private def box36647_15_gram228_run0 : Option (Grid 11) := box36647_15_gram228_run0Rows.map Grid.ofRows
private theorem box36647_15_gram228_run0_eq : (box36647_15_gram227_left.bind (run row36647Orientation.signs 8 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062874260a182a980a998647492a06290a160a192a686a4a9649154a062605250a150217495a465a1652165869495646154)) = box36647_15_gram228_run0 := by decide +kernel

private def box36647_15_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram228_run0.bind (run row36647Orientation.signs 8 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062874260a182a980a998647492a06290a160a192a686a4a9649154a062605250a1))).map Grid.toRows)
private def box36647_15_gram228_run8 : Option (Grid 11) := box36647_15_gram228_run8Rows.map Grid.ofRows
private theorem box36647_15_gram228_run8_eq : (box36647_15_gram228_run0.bind (run row36647Orientation.signs 8 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062874260a182a980a998647492a06290a160a192a686a4a9649154a062605250a1)) = box36647_15_gram228_run8 := by decide +kernel

private def box36647_15_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram228_run8.bind (run row36647Orientation.signs 8 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062874260a182a980a998647492a06290a1))).map Grid.toRows)
private def box36647_15_gram228_run16 : Option (Grid 11) := box36647_15_gram228_run16Rows.map Grid.ofRows
private theorem box36647_15_gram228_run16_eq : (box36647_15_gram228_run8.bind (run row36647Orientation.signs 8 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062874260a182a980a998647492a06290a1)) = box36647_15_gram228_run16 := by decide +kernel

private def box36647_15_gram228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram228_run16.bind (run row36647Orientation.signs 8 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062))).map Grid.toRows)
private def box36647_15_gram228_run24 : Option (Grid 11) := box36647_15_gram228_run24Rows.map Grid.ofRows
private theorem box36647_15_gram228_run24_eq : (box36647_15_gram228_run16.bind (run row36647Orientation.signs 8 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062)) = box36647_15_gram228_run24 := by decide +kernel

private def box36647_15_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram228_run24.bind (run row36647Orientation.signs 8 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a062))).map Grid.toRows)
private def box36647_15_gram228_run32 : Option (Grid 11) := box36647_15_gram228_run32Rows.map Grid.ofRows
private theorem box36647_15_gram228_run32_eq : (box36647_15_gram228_run24.bind (run row36647Orientation.signs 8 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a062)) = box36647_15_gram228_run32 := by decide +kernel

private def box36647_15_gram228_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram228_run32.bind (run row36647Orientation.signs 8 0x7210716570657694725470836072874280a974967694))).map Grid.toRows)
private def box36647_15_gram228_run40 : Option (Grid 11) := box36647_15_gram228_run40Rows.map Grid.ofRows
private theorem box36647_15_gram228_run40_eq : (box36647_15_gram228_run32.bind (run row36647Orientation.signs 8 0x7210716570657694725470836072874280a974967694)) = box36647_15_gram228_run40 := by decide +kernel

private def box36647_15_gram228_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram228_run40.bind (run row36647Orientation.signs 3 0x721071657065))).map Grid.toRows)
private def box36647_15_gram228_run48 : Option (Grid 11) := box36647_15_gram228_run48Rows.map Grid.ofRows
private theorem box36647_15_gram228_run48_eq : (box36647_15_gram228_run40.bind (run row36647Orientation.signs 3 0x721071657065)) = box36647_15_gram228_run48 := by decide +kernel

private theorem box36647_15_gram228_run : box36647_15_gram227_left.bind (run row36647Orientation.signs 51 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062874260a182a980a998647492a06290a160a192a686a4a9649154a062605250a150217495a465a1652165869495646154) = box36647_15_gram228_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062874260a182a980a998647492a06290a160a192a686a4a9649154a062605250a150217495a465a1652165869495646154 box36647_15_gram228_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062874260a182a980a998647492a06290a160a192a686a4a9649154a062605250a1 box36647_15_gram228_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062874260a182a980a998647492a06290a1 box36647_15_gram228_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062 box36647_15_gram228_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a062 box36647_15_gram228_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x7210716570657694725470836072874280a974967694 box36647_15_gram228_run40_eq (box36647_15_gram228_run48_eq))))))

def box36647_15_gram228 : Tree 11 := .close 51 0x7210716570657694725470836072874280a9749676947654907274517120708380a99072a06260a1708380a99072a06260a17083a062874260a182a980a998647492a06290a160a192a686a4a9649154a062605250a150217495a465a1652165869495646154
private theorem box36647_15_gram228_checked : box36647_15_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram227_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram228_run (by decide +kernel)

private def box36647_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram227_right.bind (run row36647Orientation.signs 8 0x407374924382437240727042407174513270712082a97254715470547083749298428742405182a980a9a9649864925472547492a0626052504290a160a14051a021502142a6a4659265a165216586a4a96495646154))).map Grid.toRows)
private def box36647_15_gram229_run0 : Option (Grid 11) := box36647_15_gram229_run0Rows.map Grid.ofRows
private theorem box36647_15_gram229_run0_eq : (box36647_15_gram227_right.bind (run row36647Orientation.signs 8 0x407374924382437240727042407174513270712082a97254715470547083749298428742405182a980a9a9649864925472547492a0626052504290a160a14051a021502142a6a4659265a165216586a4a96495646154)) = box36647_15_gram229_run0 := by decide +kernel

private def box36647_15_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram229_run0.bind (run row36647Orientation.signs 8 0x407374924382437240727042407174513270712082a97254715470547083749298428742405182a980a9a9649864925472547492a0626052504290a160a14051a021502142a6))).map Grid.toRows)
private def box36647_15_gram229_run8 : Option (Grid 11) := box36647_15_gram229_run8Rows.map Grid.ofRows
private theorem box36647_15_gram229_run8_eq : (box36647_15_gram229_run0.bind (run row36647Orientation.signs 8 0x407374924382437240727042407174513270712082a97254715470547083749298428742405182a980a9a9649864925472547492a0626052504290a160a14051a021502142a6)) = box36647_15_gram229_run8 := by decide +kernel

private def box36647_15_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram229_run8.bind (run row36647Orientation.signs 8 0x407374924382437240727042407174513270712082a97254715470547083749298428742405182a980a9a9649864925472547492a062))).map Grid.toRows)
private def box36647_15_gram229_run16 : Option (Grid 11) := box36647_15_gram229_run16Rows.map Grid.ofRows
private theorem box36647_15_gram229_run16_eq : (box36647_15_gram229_run8.bind (run row36647Orientation.signs 8 0x407374924382437240727042407174513270712082a97254715470547083749298428742405182a980a9a9649864925472547492a062)) = box36647_15_gram229_run16 := by decide +kernel

private def box36647_15_gram229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram229_run16.bind (run row36647Orientation.signs 8 0x407374924382437240727042407174513270712082a972547154705470837492984287424051))).map Grid.toRows)
private def box36647_15_gram229_run24 : Option (Grid 11) := box36647_15_gram229_run24Rows.map Grid.ofRows
private theorem box36647_15_gram229_run24_eq : (box36647_15_gram229_run16.bind (run row36647Orientation.signs 8 0x407374924382437240727042407174513270712082a972547154705470837492984287424051)) = box36647_15_gram229_run24 := by decide +kernel

private def box36647_15_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram229_run24.bind (run row36647Orientation.signs 8 0x407374924382437240727042407174513270712082a9))).map Grid.toRows)
private def box36647_15_gram229_run32 : Option (Grid 11) := box36647_15_gram229_run32Rows.map Grid.ofRows
private theorem box36647_15_gram229_run32_eq : (box36647_15_gram229_run24.bind (run row36647Orientation.signs 8 0x407374924382437240727042407174513270712082a9)) = box36647_15_gram229_run32 := by decide +kernel

private def box36647_15_gram229_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram229_run32.bind (run row36647Orientation.signs 3 0x407374924382))).map Grid.toRows)
private def box36647_15_gram229_run40 : Option (Grid 11) := box36647_15_gram229_run40Rows.map Grid.ofRows
private theorem box36647_15_gram229_run40_eq : (box36647_15_gram229_run32.bind (run row36647Orientation.signs 3 0x407374924382)) = box36647_15_gram229_run40 := by decide +kernel

private theorem box36647_15_gram229_run : box36647_15_gram227_right.bind (run row36647Orientation.signs 43 0x407374924382437240727042407174513270712082a97254715470547083749298428742405182a980a9a9649864925472547492a0626052504290a160a14051a021502142a6a4659265a165216586a4a96495646154) = box36647_15_gram229_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x407374924382437240727042407174513270712082a97254715470547083749298428742405182a980a9a9649864925472547492a0626052504290a160a14051a021502142a6a4659265a165216586a4a96495646154 box36647_15_gram229_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x407374924382437240727042407174513270712082a97254715470547083749298428742405182a980a9a9649864925472547492a0626052504290a160a14051a021502142a6 box36647_15_gram229_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x407374924382437240727042407174513270712082a97254715470547083749298428742405182a980a9a9649864925472547492a062 box36647_15_gram229_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x407374924382437240727042407174513270712082a972547154705470837492984287424051 box36647_15_gram229_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x407374924382437240727042407174513270712082a9 box36647_15_gram229_run32_eq (box36647_15_gram229_run40_eq)))))

def box36647_15_gram229 : Tree 11 := .close 43 0x407374924382437240727042407174513270712082a97254715470547083749298428742405182a980a9a9649864925472547492a0626052504290a160a14051a021502142a6a4659265a165216586a4a96495646154
private theorem box36647_15_gram229_checked : box36647_15_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram227_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram229_run (by decide +kernel)

def box36647_15_gram227 : Tree 11 := .split 13 0x9154a062605290415021a4654265216595649154615442514051 4 6 (-188816934543098) box36647_15_gram228 box36647_15_gram229
private theorem box36647_15_gram227_checked : box36647_15_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram226_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram227_run box36647_15_gram227_left_eq box36647_15_gram227_right_eq box36647_15_gram228_checked box36647_15_gram229_checked

private def box36647_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram226_right.bind (run row36647Orientation.signs 8 0x91549041a465426595649154a062605242514051))).map Grid.toRows)
private def box36647_15_gram230_run0 : Option (Grid 11) := box36647_15_gram230_run0Rows.map Grid.ofRows
private theorem box36647_15_gram230_run0_eq : (box36647_15_gram226_right.bind (run row36647Orientation.signs 8 0x91549041a465426595649154a062605242514051)) = box36647_15_gram230_run0 := by decide +kernel

private def box36647_15_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram230_run0.bind (run row36647Orientation.signs 2 0x91549041))).map Grid.toRows)
private def box36647_15_gram230_run8 : Option (Grid 11) := box36647_15_gram230_run8Rows.map Grid.ofRows
private theorem box36647_15_gram230_run8_eq : (box36647_15_gram230_run0.bind (run row36647Orientation.signs 2 0x91549041)) = box36647_15_gram230_run8 := by decide +kernel

private theorem box36647_15_gram230_run : box36647_15_gram226_right.bind (run row36647Orientation.signs 10 0x91549041a465426595649154a062605242514051) = box36647_15_gram230_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x91549041a465426595649154a062605242514051 box36647_15_gram230_run0_eq (box36647_15_gram230_run8_eq)

private def box36647_15_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram230_run8 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram230_left : Option (Grid 11) := box36647_15_gram230_leftRows.map Grid.ofRows
private theorem box36647_15_gram230_left_eq : splitChild? row36647Orientation.signs box36647_15_gram230_run8 0 0 4 6 (-188816934543098) false = box36647_15_gram230_left := by decide +kernel

private def box36647_15_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram230_run8 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram230_right : Option (Grid 11) := box36647_15_gram230_rightRows.map Grid.ofRows
private theorem box36647_15_gram230_right_eq : splitChild? row36647Orientation.signs box36647_15_gram230_run8 0 0 4 6 (-188816934543098) true = box36647_15_gram230_right := by decide +kernel

private def box36647_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram230_left.bind (run row36647Orientation.signs 8 0x82a9986490a192a686a4a9649154a062605250217495a465a1652165869495646154))).map Grid.toRows)
private def box36647_15_gram231_run0 : Option (Grid 11) := box36647_15_gram231_run0Rows.map Grid.ofRows
private theorem box36647_15_gram231_run0_eq : (box36647_15_gram230_left.bind (run row36647Orientation.signs 8 0x82a9986490a192a686a4a9649154a062605250217495a465a1652165869495646154)) = box36647_15_gram231_run0 := by decide +kernel

private def box36647_15_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram231_run0.bind (run row36647Orientation.signs 8 0x82a9986490a192a686a4a9649154a0626052))).map Grid.toRows)
private def box36647_15_gram231_run8 : Option (Grid 11) := box36647_15_gram231_run8Rows.map Grid.ofRows
private theorem box36647_15_gram231_run8_eq : (box36647_15_gram231_run0.bind (run row36647Orientation.signs 8 0x82a9986490a192a686a4a9649154a0626052)) = box36647_15_gram231_run8 := by decide +kernel

private def box36647_15_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram231_run8.bind (run row36647Orientation.signs 1 0x82a9))).map Grid.toRows)
private def box36647_15_gram231_run16 : Option (Grid 11) := box36647_15_gram231_run16Rows.map Grid.ofRows
private theorem box36647_15_gram231_run16_eq : (box36647_15_gram231_run8.bind (run row36647Orientation.signs 1 0x82a9)) = box36647_15_gram231_run16 := by decide +kernel

private theorem box36647_15_gram231_run : box36647_15_gram230_left.bind (run row36647Orientation.signs 17 0x82a9986490a192a686a4a9649154a062605250217495a465a1652165869495646154) = box36647_15_gram231_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x82a9986490a192a686a4a9649154a062605250217495a465a1652165869495646154 box36647_15_gram231_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x82a9986490a192a686a4a9649154a0626052 box36647_15_gram231_run8_eq (box36647_15_gram231_run16_eq))

private def box36647_15_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram231_run16 0 0 4 5 (96727131219248) false).map Grid.toRows)
private def box36647_15_gram231_left : Option (Grid 11) := box36647_15_gram231_leftRows.map Grid.ofRows
private theorem box36647_15_gram231_left_eq : splitChild? row36647Orientation.signs box36647_15_gram231_run16 0 0 4 5 (96727131219248) false = box36647_15_gram231_left := by decide +kernel

private def box36647_15_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram231_run16 0 0 4 5 (96727131219248) true).map Grid.toRows)
private def box36647_15_gram231_right : Option (Grid 11) := box36647_15_gram231_rightRows.map Grid.ofRows
private theorem box36647_15_gram231_right_eq : splitChild? row36647Orientation.signs box36647_15_gram231_run16 0 0 4 5 (96727131219248) true = box36647_15_gram231_right := by decide +kernel

private def box36647_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram231_left.bind (run row36647Orientation.signs 8 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062605287427042504290a14051502182a980a97495a46592654265a16521659564765491546154a0626052504242514051))).map Grid.toRows)
private def box36647_15_gram232_run0 : Option (Grid 11) := box36647_15_gram232_run0Rows.map Grid.ofRows
private theorem box36647_15_gram232_run0_eq : (box36647_15_gram231_left.bind (run row36647Orientation.signs 8 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062605287427042504290a14051502182a980a97495a46592654265a16521659564765491546154a0626052504242514051)) = box36647_15_gram232_run0 := by decide +kernel

private def box36647_15_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram232_run0.bind (run row36647Orientation.signs 8 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062605287427042504290a14051502182a980a97495a46592654265a16521659564))).map Grid.toRows)
private def box36647_15_gram232_run8 : Option (Grid 11) := box36647_15_gram232_run8Rows.map Grid.ofRows
private theorem box36647_15_gram232_run8_eq : (box36647_15_gram232_run0.bind (run row36647Orientation.signs 8 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062605287427042504290a14051502182a980a97495a46592654265a16521659564)) = box36647_15_gram232_run8 := by decide +kernel

private def box36647_15_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram232_run8.bind (run row36647Orientation.signs 8 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062605287427042504290a14051502182a9))).map Grid.toRows)
private def box36647_15_gram232_run16 : Option (Grid 11) := box36647_15_gram232_run16Rows.map Grid.ofRows
private theorem box36647_15_gram232_run16_eq : (box36647_15_gram232_run8.bind (run row36647Orientation.signs 8 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062605287427042504290a14051502182a9)) = box36647_15_gram232_run16 := by decide +kernel

private def box36647_15_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram232_run16.bind (run row36647Orientation.signs 8 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062))).map Grid.toRows)
private def box36647_15_gram232_run24 : Option (Grid 11) := box36647_15_gram232_run24Rows.map Grid.ofRows
private theorem box36647_15_gram232_run24_eq : (box36647_15_gram232_run16.bind (run row36647Orientation.signs 8 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062)) = box36647_15_gram232_run24 := by decide +kernel

private def box36647_15_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram232_run24.bind (run row36647Orientation.signs 8 0x217071207210716570838742704276914051712082a9))).map Grid.toRows)
private def box36647_15_gram232_run32 : Option (Grid 11) := box36647_15_gram232_run32Rows.map Grid.ofRows
private theorem box36647_15_gram232_run32_eq : (box36647_15_gram232_run24.bind (run row36647Orientation.signs 8 0x217071207210716570838742704276914051712082a9)) = box36647_15_gram232_run32 := by decide +kernel

private def box36647_15_gram232_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram232_run32.bind (run row36647Orientation.signs 3 0x217071207210))).map Grid.toRows)
private def box36647_15_gram232_run40 : Option (Grid 11) := box36647_15_gram232_run40Rows.map Grid.ofRows
private theorem box36647_15_gram232_run40_eq : (box36647_15_gram232_run32.bind (run row36647Orientation.signs 3 0x217071207210)) = box36647_15_gram232_run40 := by decide +kernel

private theorem box36647_15_gram232_run : box36647_15_gram231_left.bind (run row36647Orientation.signs 43 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062605287427042504290a14051502182a980a97495a46592654265a16521659564765491546154a0626052504242514051) = box36647_15_gram232_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062605287427042504290a14051502182a980a97495a46592654265a16521659564765491546154a0626052504242514051 box36647_15_gram232_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062605287427042504290a14051502182a980a97495a46592654265a16521659564 box36647_15_gram232_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062605287427042504290a14051502182a9 box36647_15_gram232_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062 box36647_15_gram232_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x217071207210716570838742704276914051712082a9 box36647_15_gram232_run32_eq (box36647_15_gram232_run40_eq)))))

def box36647_15_gram232 : Tree 11 := .close 43 0x217071207210716570838742704276914051712082a980a998a4a9649254915471547083a062605287427042504290a14051502182a980a97495a46592654265a16521659564765491546154a0626052504242514051
private theorem box36647_15_gram232_checked : box36647_15_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram231_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram232_run (by decide +kernel)

private def box36647_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram231_right.bind (run row36647Orientation.signs 8 0x74967695769495747654749274517120925470838742804270424051502180a974954265216595646154504242514051))).map Grid.toRows)
private def box36647_15_gram233_run0 : Option (Grid 11) := box36647_15_gram233_run0Rows.map Grid.ofRows
private theorem box36647_15_gram233_run0_eq : (box36647_15_gram231_right.bind (run row36647Orientation.signs 8 0x74967695769495747654749274517120925470838742804270424051502180a974954265216595646154504242514051)) = box36647_15_gram233_run0 := by decide +kernel

private def box36647_15_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram233_run0.bind (run row36647Orientation.signs 8 0x74967695769495747654749274517120925470838742804270424051502180a9))).map Grid.toRows)
private def box36647_15_gram233_run8 : Option (Grid 11) := box36647_15_gram233_run8Rows.map Grid.ofRows
private theorem box36647_15_gram233_run8_eq : (box36647_15_gram233_run0.bind (run row36647Orientation.signs 8 0x74967695769495747654749274517120925470838742804270424051502180a9)) = box36647_15_gram233_run8 := by decide +kernel

private def box36647_15_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram233_run8.bind (run row36647Orientation.signs 8 0x74967695769495747654749274517120))).map Grid.toRows)
private def box36647_15_gram233_run16 : Option (Grid 11) := box36647_15_gram233_run16Rows.map Grid.ofRows
private theorem box36647_15_gram233_run16_eq : (box36647_15_gram233_run8.bind (run row36647Orientation.signs 8 0x74967695769495747654749274517120)) = box36647_15_gram233_run16 := by decide +kernel

private theorem box36647_15_gram233_run : box36647_15_gram231_right.bind (run row36647Orientation.signs 24 0x74967695769495747654749274517120925470838742804270424051502180a974954265216595646154504242514051) = box36647_15_gram233_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x74967695769495747654749274517120925470838742804270424051502180a974954265216595646154504242514051 box36647_15_gram233_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x74967695769495747654749274517120925470838742804270424051502180a9 box36647_15_gram233_run8_eq (box36647_15_gram233_run16_eq))

def box36647_15_gram233 : Tree 11 := .close 24 0x74967695769495747654749274517120925470838742804270424051502180a974954265216595646154504242514051
private theorem box36647_15_gram233_checked : box36647_15_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram231_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram233_run (by decide +kernel)

def box36647_15_gram231 : Tree 11 := .split 17 0x82a9986490a192a686a4a9649154a062605250217495a465a1652165869495646154 4 5 (96727131219248) box36647_15_gram232 box36647_15_gram233
private theorem box36647_15_gram231_checked : box36647_15_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram230_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram231_run box36647_15_gram231_left_eq box36647_15_gram231_right_eq box36647_15_gram232_checked box36647_15_gram233_checked

private def box36647_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram230_right.bind (run row36647Orientation.signs 8 0x40a84075708380737492a062874280427042405182a980a998a4a964925474926052504290a14051a0215021a46592654265a1652165a96495646154))).map Grid.toRows)
private def box36647_15_gram234_run0 : Option (Grid 11) := box36647_15_gram234_run0Rows.map Grid.ofRows
private theorem box36647_15_gram234_run0_eq : (box36647_15_gram230_right.bind (run row36647Orientation.signs 8 0x40a84075708380737492a062874280427042405182a980a998a4a964925474926052504290a14051a0215021a46592654265a1652165a96495646154)) = box36647_15_gram234_run0 := by decide +kernel

private def box36647_15_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram234_run0.bind (run row36647Orientation.signs 8 0x40a84075708380737492a062874280427042405182a980a998a4a964925474926052504290a14051a0215021))).map Grid.toRows)
private def box36647_15_gram234_run8 : Option (Grid 11) := box36647_15_gram234_run8Rows.map Grid.ofRows
private theorem box36647_15_gram234_run8_eq : (box36647_15_gram234_run0.bind (run row36647Orientation.signs 8 0x40a84075708380737492a062874280427042405182a980a998a4a964925474926052504290a14051a0215021)) = box36647_15_gram234_run8 := by decide +kernel

private def box36647_15_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram234_run8.bind (run row36647Orientation.signs 8 0x40a84075708380737492a062874280427042405182a980a998a4a964))).map Grid.toRows)
private def box36647_15_gram234_run16 : Option (Grid 11) := box36647_15_gram234_run16Rows.map Grid.ofRows
private theorem box36647_15_gram234_run16_eq : (box36647_15_gram234_run8.bind (run row36647Orientation.signs 8 0x40a84075708380737492a062874280427042405182a980a998a4a964)) = box36647_15_gram234_run16 := by decide +kernel

private def box36647_15_gram234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram234_run16.bind (run row36647Orientation.signs 6 0x40a84075708380737492a062))).map Grid.toRows)
private def box36647_15_gram234_run24 : Option (Grid 11) := box36647_15_gram234_run24Rows.map Grid.ofRows
private theorem box36647_15_gram234_run24_eq : (box36647_15_gram234_run16.bind (run row36647Orientation.signs 6 0x40a84075708380737492a062)) = box36647_15_gram234_run24 := by decide +kernel

private theorem box36647_15_gram234_run : box36647_15_gram230_right.bind (run row36647Orientation.signs 30 0x40a84075708380737492a062874280427042405182a980a998a4a964925474926052504290a14051a0215021a46592654265a1652165a96495646154) = box36647_15_gram234_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x40a84075708380737492a062874280427042405182a980a998a4a964925474926052504290a14051a0215021a46592654265a1652165a96495646154 box36647_15_gram234_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x40a84075708380737492a062874280427042405182a980a998a4a964925474926052504290a14051a0215021 box36647_15_gram234_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x40a84075708380737492a062874280427042405182a980a998a4a964 box36647_15_gram234_run16_eq (box36647_15_gram234_run24_eq)))

def box36647_15_gram234 : Tree 11 := .close 30 0x40a84075708380737492a062874280427042405182a980a998a4a964925474926052504290a14051a0215021a46592654265a1652165a96495646154
private theorem box36647_15_gram234_checked : box36647_15_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram230_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram234_run (by decide +kernel)

def box36647_15_gram230 : Tree 11 := .split 10 0x91549041a465426595649154a062605242514051 4 6 (-188816934543098) box36647_15_gram231 box36647_15_gram234
private theorem box36647_15_gram230_checked : box36647_15_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram226_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram230_run box36647_15_gram230_left_eq box36647_15_gram230_right_eq box36647_15_gram231_checked box36647_15_gram234_checked

def box36647_15_gram226 : Tree 11 := .split 6 0x5021216521a6a49686946154 4 5 (90587810997658) box36647_15_gram227 box36647_15_gram230
private theorem box36647_15_gram226_checked : box36647_15_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram225_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram226_run box36647_15_gram226_left_eq box36647_15_gram226_right_eq box36647_15_gram227_checked box36647_15_gram230_checked

private def box36647_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram225_right.bind (run row36647Orientation.signs 2 0x65416154))).map Grid.toRows)
private def box36647_15_gram235_run0 : Option (Grid 11) := box36647_15_gram235_run0Rows.map Grid.ofRows
private theorem box36647_15_gram235_run0_eq : (box36647_15_gram225_right.bind (run row36647Orientation.signs 2 0x65416154)) = box36647_15_gram235_run0 := by decide +kernel

private theorem box36647_15_gram235_run : box36647_15_gram225_right.bind (run row36647Orientation.signs 2 0x65416154) = box36647_15_gram235_run0 :=
  box36647_15_gram235_run0_eq

def box36647_15_gram235 : Tree 11 := .close 2 0x65416154
private theorem box36647_15_gram235_checked : box36647_15_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram225_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram235_run (by decide +kernel)

def box36647_15_gram225 : Tree 11 := .split 8 0x65a2a2656194915465a2a265956465a2 4 6 (-176538294099918) box36647_15_gram226 box36647_15_gram235
private theorem box36647_15_gram225_checked : box36647_15_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram213_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram225_run box36647_15_gram225_left_eq box36647_15_gram225_right_eq box36647_15_gram226_checked box36647_15_gram235_checked

def box36647_15_gram213 : Tree 11 := .split 10 0xa26565a2a26565a2a26565a2a26565a261a5a265 4 5 (78309170554478) box36647_15_gram214 box36647_15_gram225
theorem box36647_15_gram213_checked : box36647_15_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram212_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram213_run box36647_15_gram213_left_eq box36647_15_gram213_right_eq box36647_15_gram214_checked box36647_15_gram225_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

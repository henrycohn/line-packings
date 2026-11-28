module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram211_left.bind (run row30328Orientation.signs 7 0xb052a051a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram212_run0 : Option (Grid 12) := box30328_24_gram212_run0Rows.map Grid.ofRows
private theorem box30328_24_gram212_run0_eq : (box30328_24_gram211_left.bind (run row30328Orientation.signs 7 0xb052a051a8b572b5a1b5b2a5ba75)) = box30328_24_gram212_run0 := by decide +kernel

private theorem box30328_24_gram212_run : box30328_24_gram211_left.bind (run row30328Orientation.signs 7 0xb052a051a8b572b5a1b5b2a5ba75) = box30328_24_gram212_run0 :=
  box30328_24_gram212_run0_eq

private def box30328_24_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram212_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram212_left : Option (Grid 12) := box30328_24_gram212_leftRows.map Grid.ofRows
private theorem box30328_24_gram212_left_eq : splitChild? row30328Orientation.signs box30328_24_gram212_run0 0 0 0 7 (106133392324145) false = box30328_24_gram212_left := by decide +kernel

private def box30328_24_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram212_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram212_right : Option (Grid 12) := box30328_24_gram212_rightRows.map Grid.ofRows
private theorem box30328_24_gram212_right_eq : splitChild? row30328Orientation.signs box30328_24_gram212_run0 0 0 0 7 (106133392324145) true = box30328_24_gram212_right := by decide +kernel

private def box30328_24_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram212_left.bind (run row30328Orientation.signs 32 0xb073a072b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a0b073a051a1b0b3a0b073a372a072b3a072a03270b073a372a07272a0b3a7a372a0723270))).map Grid.toRows)
private def box30328_24_gram213_run0 : Option (Grid 12) := box30328_24_gram213_run0Rows.map Grid.ofRows
private theorem box30328_24_gram213_run0_eq : (box30328_24_gram212_left.bind (run row30328Orientation.signs 32 0xb073a072b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a0b073a051a1b0b3a0b073a372a072b3a072a03270b073a372a07272a0b3a7a372a0723270)) = box30328_24_gram213_run0 := by decide +kernel

private def box30328_24_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram213_run0.bind (run row30328Orientation.signs 32 0xb073a072b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051))).map Grid.toRows)
private def box30328_24_gram213_run32 : Option (Grid 12) := box30328_24_gram213_run32Rows.map Grid.ofRows
private theorem box30328_24_gram213_run32_eq : (box30328_24_gram213_run0.bind (run row30328Orientation.signs 32 0xb073a072b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051)) = box30328_24_gram213_run32 := by decide +kernel

private def box30328_24_gram213_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram213_run32.bind (run row30328Orientation.signs 16 0xb073a072b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073))).map Grid.toRows)
private def box30328_24_gram213_run64 : Option (Grid 12) := box30328_24_gram213_run64Rows.map Grid.ofRows
private theorem box30328_24_gram213_run64_eq : (box30328_24_gram213_run32.bind (run row30328Orientation.signs 16 0xb073a072b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073)) = box30328_24_gram213_run64 := by decide +kernel

private theorem box30328_24_gram213_run : box30328_24_gram212_left.bind (run row30328Orientation.signs 80 0xb073a072b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a0b073a051a1b0b3a0b073a372a072b3a072a03270b073a372a07272a0b3a7a372a0723270) = box30328_24_gram213_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0xb073a072b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a0b073a051a1b0b3a0b073a372a072b3a072a03270b073a372a07272a0b3a7a372a0723270 box30328_24_gram213_run0_eq (run_from_eq row30328Orientation.signs 32 16 0xb073a072b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051 box30328_24_gram213_run32_eq (box30328_24_gram213_run64_eq))

private def box30328_24_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram213_run64 0 0 0 5 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram213_left : Option (Grid 12) := box30328_24_gram213_leftRows.map Grid.ofRows
private theorem box30328_24_gram213_left_eq : splitChild? row30328Orientation.signs box30328_24_gram213_run64 0 0 0 5 (128860601135484) false = box30328_24_gram213_left := by decide +kernel

private def box30328_24_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram213_run64 0 0 0 5 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram213_right : Option (Grid 12) := box30328_24_gram213_rightRows.map Grid.ofRows
private theorem box30328_24_gram213_right_eq : splitChild? row30328Orientation.signs box30328_24_gram213_run64 0 0 0 5 (128860601135484) true = box30328_24_gram213_right := by decide +kernel

private def box30328_24_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram213_left.bind (run row30328Orientation.signs 16 0xb250b07371b0b370b073b3a0a372a07272a0327071203120b052a051a1b02150))).map Grid.toRows)
private def box30328_24_gram214_run0 : Option (Grid 12) := box30328_24_gram214_run0Rows.map Grid.ofRows
private theorem box30328_24_gram214_run0_eq : (box30328_24_gram213_left.bind (run row30328Orientation.signs 16 0xb250b07371b0b370b073b3a0a372a07272a0327071203120b052a051a1b02150)) = box30328_24_gram214_run0 := by decide +kernel

private theorem box30328_24_gram214_run : box30328_24_gram213_left.bind (run row30328Orientation.signs 16 0xb250b07371b0b370b073b3a0a372a07272a0327071203120b052a051a1b02150) = box30328_24_gram214_run0 :=
  box30328_24_gram214_run0_eq

private def box30328_24_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram214_run0 0 0 5 7 (-198087219154788) false).map Grid.toRows)
private def box30328_24_gram214_left : Option (Grid 12) := box30328_24_gram214_leftRows.map Grid.ofRows
private theorem box30328_24_gram214_left_eq : splitChild? row30328Orientation.signs box30328_24_gram214_run0 0 0 5 7 (-198087219154788) false = box30328_24_gram214_left := by decide +kernel

private def box30328_24_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram214_run0 0 0 5 7 (-198087219154788) true).map Grid.toRows)
private def box30328_24_gram214_right : Option (Grid 12) := box30328_24_gram214_rightRows.map Grid.ofRows
private theorem box30328_24_gram214_right_eq : splitChild? row30328Orientation.signs box30328_24_gram214_run0 0 0 5 7 (-198087219154788) true = box30328_24_gram214_right := by decide +kernel

private def box30328_24_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram214_left.bind (run row30328Orientation.signs 11 0x8073875365a2a6b053b731b7a0b571a5ba7560727250))).map Grid.toRows)
private def box30328_24_gram215_run0 : Option (Grid 12) := box30328_24_gram215_run0Rows.map Grid.ofRows
private theorem box30328_24_gram215_run0_eq : (box30328_24_gram214_left.bind (run row30328Orientation.signs 11 0x8073875365a2a6b053b731b7a0b571a5ba7560727250)) = box30328_24_gram215_run0 := by decide +kernel

private theorem box30328_24_gram215_run : box30328_24_gram214_left.bind (run row30328Orientation.signs 11 0x8073875365a2a6b053b731b7a0b571a5ba7560727250) = box30328_24_gram215_run0 :=
  box30328_24_gram215_run0_eq

private def box30328_24_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram215_run0 0 0 0 7 (100451590121310) false).map Grid.toRows)
private def box30328_24_gram215_left : Option (Grid 12) := box30328_24_gram215_leftRows.map Grid.ofRows
private theorem box30328_24_gram215_left_eq : splitChild? row30328Orientation.signs box30328_24_gram215_run0 0 0 0 7 (100451590121310) false = box30328_24_gram215_left := by decide +kernel

private def box30328_24_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram215_run0 0 0 0 7 (100451590121310) true).map Grid.toRows)
private def box30328_24_gram215_right : Option (Grid 12) := box30328_24_gram215_rightRows.map Grid.ofRows
private theorem box30328_24_gram215_right_eq : splitChild? row30328Orientation.signs box30328_24_gram215_run0 0 0 0 7 (100451590121310) true = box30328_24_gram215_right := by decide +kernel

private def box30328_24_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram215_left.bind (run row30328Orientation.signs 32 0xa28442a34263a25343a2a48253824382a3726372a8327632853242716431423174806370a850615031508730612064a963b882768765658374838073607372638753a25382535382867280528732a632763285326532a432427163b882767483a2538672a3728732403143b882b68653a2538253a372637265b086a04210321053b7b073a853a6726572a3726072b370537032703170725071508230))).map Grid.toRows)
private def box30328_24_gram216_run0 : Option (Grid 12) := box30328_24_gram216_run0Rows.map Grid.ofRows
private theorem box30328_24_gram216_run0_eq : (box30328_24_gram215_left.bind (run row30328Orientation.signs 32 0xa28442a34263a25343a2a48253824382a3726372a8327632853242716431423174806370a850615031508730612064a963b882768765658374838073607372638753a25382535382867280528732a632763285326532a432427163b882767483a2538672a3728732403143b882b68653a2538253a372637265b086a04210321053b7b073a853a6726572a3726072b370537032703170725071508230)) = box30328_24_gram216_run0 := by decide +kernel

private def box30328_24_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram216_run0.bind (run row30328Orientation.signs 32 0xa28442a34263a25343a2a48253824382a3726372a8327632853242716431423174806370a850615031508730612064a963b882768765658374838073607372638753a25382535382867280528732a632763285326532a432427163b8))).map Grid.toRows)
private def box30328_24_gram216_run32 : Option (Grid 12) := box30328_24_gram216_run32Rows.map Grid.ofRows
private theorem box30328_24_gram216_run32_eq : (box30328_24_gram216_run0.bind (run row30328Orientation.signs 32 0xa28442a34263a25343a2a48253824382a3726372a8327632853242716431423174806370a850615031508730612064a963b882768765658374838073607372638753a25382535382867280528732a632763285326532a432427163b8)) = box30328_24_gram216_run32 := by decide +kernel

private def box30328_24_gram216_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram216_run32.bind (run row30328Orientation.signs 14 0xa28442a34263a25343a2a48253824382a3726372a832763285324271))).map Grid.toRows)
private def box30328_24_gram216_run64 : Option (Grid 12) := box30328_24_gram216_run64Rows.map Grid.ofRows
private theorem box30328_24_gram216_run64_eq : (box30328_24_gram216_run32.bind (run row30328Orientation.signs 14 0xa28442a34263a25343a2a48253824382a3726372a832763285324271)) = box30328_24_gram216_run64 := by decide +kernel

private theorem box30328_24_gram216_run : box30328_24_gram215_left.bind (run row30328Orientation.signs 78 0xa28442a34263a25343a2a48253824382a3726372a8327632853242716431423174806370a850615031508730612064a963b882768765658374838073607372638753a25382535382867280528732a632763285326532a432427163b882767483a2538672a3728732403143b882b68653a2538253a372637265b086a04210321053b7b073a853a6726572a3726072b370537032703170725071508230) = box30328_24_gram216_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0xa28442a34263a25343a2a48253824382a3726372a8327632853242716431423174806370a850615031508730612064a963b882768765658374838073607372638753a25382535382867280528732a632763285326532a432427163b882767483a2538672a3728732403143b882b68653a2538253a372637265b086a04210321053b7b073a853a6726572a3726072b370537032703170725071508230 box30328_24_gram216_run0_eq (run_from_eq row30328Orientation.signs 32 14 0xa28442a34263a25343a2a48253824382a3726372a8327632853242716431423174806370a850615031508730612064a963b882768765658374838073607372638753a25382535382867280528732a632763285326532a432427163b8 box30328_24_gram216_run32_eq (box30328_24_gram216_run64_eq))

def box30328_24_gram216 : Tree 12 := .close 78 0xa28442a34263a25343a2a48253824382a3726372a8327632853242716431423174806370a850615031508730612064a963b882768765658374838073607372638753a25382535382867280528732a632763285326532a432427163b882767483a2538672a3728732403143b882b68653a2538253a372637265b086a04210321053b7b073a853a6726572a3726072b370537032703170725071508230
private theorem box30328_24_gram216_checked : box30328_24_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram215_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram216_run (by decide +kernel)

private def box30328_24_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram215_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram217_run0 : Option (Grid 12) := box30328_24_gram217_run0Rows.map Grid.ofRows
private theorem box30328_24_gram217_run0_eq : (box30328_24_gram215_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram217_run0 := by decide +kernel

private theorem box30328_24_gram217_run : box30328_24_gram215_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram217_run0 :=
  box30328_24_gram217_run0_eq

def box30328_24_gram217 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram217_checked : box30328_24_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram215_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram217_run (by decide +kernel)

def box30328_24_gram215 : Tree 12 := .split 11 0x8073875365a2a6b053b731b7a0b571a5ba7560727250 0 7 (100451590121310) box30328_24_gram216 box30328_24_gram217
private theorem box30328_24_gram215_checked : box30328_24_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram214_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram215_run box30328_24_gram215_left_eq box30328_24_gram215_right_eq box30328_24_gram216_checked box30328_24_gram217_checked

private def box30328_24_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram214_right.bind (run row30328Orientation.signs 14 0x63b886a08073a8538753a6726072a3b753b731b772b5a0b571a5ba75))).map Grid.toRows)
private def box30328_24_gram218_run0 : Option (Grid 12) := box30328_24_gram218_run0Rows.map Grid.ofRows
private theorem box30328_24_gram218_run0_eq : (box30328_24_gram214_right.bind (run row30328Orientation.signs 14 0x63b886a08073a8538753a6726072a3b753b731b772b5a0b571a5ba75)) = box30328_24_gram218_run0 := by decide +kernel

private theorem box30328_24_gram218_run : box30328_24_gram214_right.bind (run row30328Orientation.signs 14 0x63b886a08073a8538753a6726072a3b753b731b772b5a0b571a5ba75) = box30328_24_gram218_run0 :=
  box30328_24_gram218_run0_eq

private def box30328_24_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram218_run0 0 0 0 7 (100451590121310) false).map Grid.toRows)
private def box30328_24_gram218_left : Option (Grid 12) := box30328_24_gram218_leftRows.map Grid.ofRows
private theorem box30328_24_gram218_left_eq : splitChild? row30328Orientation.signs box30328_24_gram218_run0 0 0 0 7 (100451590121310) false = box30328_24_gram218_left := by decide +kernel

private def box30328_24_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram218_run0 0 0 0 7 (100451590121310) true).map Grid.toRows)
private def box30328_24_gram218_right : Option (Grid 12) := box30328_24_gram218_rightRows.map Grid.ofRows
private theorem box30328_24_gram218_right_eq : splitChild? row30328Orientation.signs box30328_24_gram218_run0 0 0 0 7 (100451590121310) true = box30328_24_gram218_right := by decide +kernel

private def box30328_24_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram218_left.bind (run row30328Orientation.signs 32 0x80738762805272868276768586538253538263728732653272a063b882b66583a25386728762873282b6867387538253a37263728230321053b787b3b37031707210))).map Grid.toRows)
private def box30328_24_gram219_run0 : Option (Grid 12) := box30328_24_gram219_run0Rows.map Grid.ofRows
private theorem box30328_24_gram219_run0_eq : (box30328_24_gram218_left.bind (run row30328Orientation.signs 32 0x80738762805272868276768586538253538263728732653272a063b882b66583a25386728762873282b6867387538253a37263728230321053b787b3b37031707210)) = box30328_24_gram219_run0 := by decide +kernel

private def box30328_24_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram219_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_24_gram219_run32 : Option (Grid 12) := box30328_24_gram219_run32Rows.map Grid.ofRows
private theorem box30328_24_gram219_run32_eq : (box30328_24_gram219_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_24_gram219_run32 := by decide +kernel

private theorem box30328_24_gram219_run : box30328_24_gram218_left.bind (run row30328Orientation.signs 33 0x80738762805272868276768586538253538263728732653272a063b882b66583a25386728762873282b6867387538253a37263728230321053b787b3b37031707210) = box30328_24_gram219_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x80738762805272868276768586538253538263728732653272a063b882b66583a25386728762873282b6867387538253a37263728230321053b787b3b37031707210 box30328_24_gram219_run0_eq (box30328_24_gram219_run32_eq)

def box30328_24_gram219 : Tree 12 := .close 33 0x80738762805272868276768586538253538263728732653272a063b882b66583a25386728762873282b6867387538253a37263728230321053b787b3b37031707210
private theorem box30328_24_gram219_checked : box30328_24_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram218_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram219_run (by decide +kernel)

private def box30328_24_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram218_right.bind (run row30328Orientation.signs 24 0x852082768073867287628052873282b686538253637265b086a065a072a08230321053b7b073a0726072b37031707230))).map Grid.toRows)
private def box30328_24_gram220_run0 : Option (Grid 12) := box30328_24_gram220_run0Rows.map Grid.ofRows
private theorem box30328_24_gram220_run0_eq : (box30328_24_gram218_right.bind (run row30328Orientation.signs 24 0x852082768073867287628052873282b686538253637265b086a065a072a08230321053b7b073a0726072b37031707230)) = box30328_24_gram220_run0 := by decide +kernel

private theorem box30328_24_gram220_run : box30328_24_gram218_right.bind (run row30328Orientation.signs 24 0x852082768073867287628052873282b686538253637265b086a065a072a08230321053b7b073a0726072b37031707230) = box30328_24_gram220_run0 :=
  box30328_24_gram220_run0_eq

def box30328_24_gram220 : Tree 12 := .close 24 0x852082768073867287628052873282b686538253637265b086a065a072a08230321053b7b073a0726072b37031707230
private theorem box30328_24_gram220_checked : box30328_24_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram218_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram220_run (by decide +kernel)

def box30328_24_gram218 : Tree 12 := .split 14 0x63b886a08073a8538753a6726072a3b753b731b772b5a0b571a5ba75 0 7 (100451590121310) box30328_24_gram219 box30328_24_gram220
private theorem box30328_24_gram218_checked : box30328_24_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram214_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram218_run box30328_24_gram218_left_eq box30328_24_gram218_right_eq box30328_24_gram219_checked box30328_24_gram220_checked

def box30328_24_gram214 : Tree 12 := .split 16 0xb250b07371b0b370b073b3a0a372a07272a0327071203120b052a051a1b02150 5 7 (-198087219154788) box30328_24_gram215 box30328_24_gram218
private theorem box30328_24_gram214_checked : box30328_24_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram213_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram214_run box30328_24_gram214_left_eq box30328_24_gram214_right_eq box30328_24_gram215_checked box30328_24_gram218_checked

private def box30328_24_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram213_right.bind (run row30328Orientation.signs 14 0xb3a031204210a372a172a072b052a051a1b0b2a03270725071502150))).map Grid.toRows)
private def box30328_24_gram221_run0 : Option (Grid 12) := box30328_24_gram221_run0Rows.map Grid.ofRows
private theorem box30328_24_gram221_run0_eq : (box30328_24_gram213_right.bind (run row30328Orientation.signs 14 0xb3a031204210a372a172a072b052a051a1b0b2a03270725071502150)) = box30328_24_gram221_run0 := by decide +kernel

private theorem box30328_24_gram221_run : box30328_24_gram213_right.bind (run row30328Orientation.signs 14 0xb3a031204210a372a172a072b052a051a1b0b2a03270725071502150) = box30328_24_gram221_run0 :=
  box30328_24_gram221_run0_eq

private def box30328_24_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram221_run0 0 0 5 7 (-198087219154788) false).map Grid.toRows)
private def box30328_24_gram221_left : Option (Grid 12) := box30328_24_gram221_leftRows.map Grid.ofRows
private theorem box30328_24_gram221_left_eq : splitChild? row30328Orientation.signs box30328_24_gram221_run0 0 0 5 7 (-198087219154788) false = box30328_24_gram221_left := by decide +kernel

private def box30328_24_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram221_run0 0 0 5 7 (-198087219154788) true).map Grid.toRows)
private def box30328_24_gram221_right : Option (Grid 12) := box30328_24_gram221_rightRows.map Grid.ofRows
private theorem box30328_24_gram221_right_eq : splitChild? row30328Orientation.signs box30328_24_gram221_run0 0 0 5 7 (-198087219154788) true = box30328_24_gram221_right := by decide +kernel

private def box30328_24_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram221_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram222_run0 : Option (Grid 12) := box30328_24_gram222_run0Rows.map Grid.ofRows
private theorem box30328_24_gram222_run0_eq : (box30328_24_gram221_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram222_run0 := by decide +kernel

private theorem box30328_24_gram222_run : box30328_24_gram221_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram222_run0 :=
  box30328_24_gram222_run0_eq

def box30328_24_gram222 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram222_checked : box30328_24_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram221_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram222_run (by decide +kernel)

private def box30328_24_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram221_right.bind (run row30328Orientation.signs 32 0x63b865a2a6b086a0a253a372607272b5a853a253a672a372b2a072b5a253a372b2a072b5a253a37280738753a253a3728230321043b853b7b2a0b370317031b772b5a0b571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_24_gram223_run0 : Option (Grid 12) := box30328_24_gram223_run0Rows.map Grid.ofRows
private theorem box30328_24_gram223_run0_eq : (box30328_24_gram221_right.bind (run row30328Orientation.signs 32 0x63b865a2a6b086a0a253a372607272b5a853a253a672a372b2a072b5a253a372b2a072b5a253a37280738753a253a3728230321043b853b7b2a0b370317031b772b5a0b571a5b0a5ba75807387535370)) = box30328_24_gram223_run0 := by decide +kernel

private def box30328_24_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram223_run0.bind (run row30328Orientation.signs 8 0x63b865a2a6b086a0a253a372607272b5))).map Grid.toRows)
private def box30328_24_gram223_run32 : Option (Grid 12) := box30328_24_gram223_run32Rows.map Grid.ofRows
private theorem box30328_24_gram223_run32_eq : (box30328_24_gram223_run0.bind (run row30328Orientation.signs 8 0x63b865a2a6b086a0a253a372607272b5)) = box30328_24_gram223_run32 := by decide +kernel

private theorem box30328_24_gram223_run : box30328_24_gram221_right.bind (run row30328Orientation.signs 40 0x63b865a2a6b086a0a253a372607272b5a853a253a672a372b2a072b5a253a372b2a072b5a253a37280738753a253a3728230321043b853b7b2a0b370317031b772b5a0b571a5b0a5ba75807387535370) = box30328_24_gram223_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x63b865a2a6b086a0a253a372607272b5a853a253a672a372b2a072b5a253a372b2a072b5a253a37280738753a253a3728230321043b853b7b2a0b370317031b772b5a0b571a5b0a5ba75807387535370 box30328_24_gram223_run0_eq (box30328_24_gram223_run32_eq)

private def box30328_24_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram223_run32 0 0 0 5 (134542403338319) false).map Grid.toRows)
private def box30328_24_gram223_left : Option (Grid 12) := box30328_24_gram223_leftRows.map Grid.ofRows
private theorem box30328_24_gram223_left_eq : splitChild? row30328Orientation.signs box30328_24_gram223_run32 0 0 0 5 (134542403338319) false = box30328_24_gram223_left := by decide +kernel

private def box30328_24_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram223_run32 0 0 0 5 (134542403338319) true).map Grid.toRows)
private def box30328_24_gram223_right : Option (Grid 12) := box30328_24_gram223_rightRows.map Grid.ofRows
private theorem box30328_24_gram223_right_eq : splitChild? row30328Orientation.signs box30328_24_gram223_run32 0 0 0 5 (134542403338319) true = box30328_24_gram223_right := by decide +kernel

private def box30328_24_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram223_left.bind (run row30328Orientation.signs 32 0x63413150612064a9638560738653a482538243826052a832a63285326532a432427163b865878276876574838653a2538253a37263728732653242313120321063b882b68653637265b0725021505310))).map Grid.toRows)
private def box30328_24_gram224_run0 : Option (Grid 12) := box30328_24_gram224_run0Rows.map Grid.ofRows
private theorem box30328_24_gram224_run0_eq : (box30328_24_gram223_left.bind (run row30328Orientation.signs 32 0x63413150612064a9638560738653a482538243826052a832a63285326532a432427163b865878276876574838653a2538253a37263728732653242313120321063b882b68653637265b0725021505310)) = box30328_24_gram224_run0 := by decide +kernel

private def box30328_24_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram224_run0.bind (run row30328Orientation.signs 8 0x63413150612064a9638560738653a482))).map Grid.toRows)
private def box30328_24_gram224_run32 : Option (Grid 12) := box30328_24_gram224_run32Rows.map Grid.ofRows
private theorem box30328_24_gram224_run32_eq : (box30328_24_gram224_run0.bind (run row30328Orientation.signs 8 0x63413150612064a9638560738653a482)) = box30328_24_gram224_run32 := by decide +kernel

private theorem box30328_24_gram224_run : box30328_24_gram223_left.bind (run row30328Orientation.signs 40 0x63413150612064a9638560738653a482538243826052a832a63285326532a432427163b865878276876574838653a2538253a37263728732653242313120321063b882b68653637265b0725021505310) = box30328_24_gram224_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x63413150612064a9638560738653a482538243826052a832a63285326532a432427163b865878276876574838653a2538253a37263728732653242313120321063b882b68653637265b0725021505310 box30328_24_gram224_run0_eq (box30328_24_gram224_run32_eq)

def box30328_24_gram224 : Tree 12 := .close 40 0x63413150612064a9638560738653a482538243826052a832a63285326532a432427163b865878276876574838653a2538253a37263728732653242313120321063b882b68653637265b0725021505310
private theorem box30328_24_gram224_checked : box30328_24_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram223_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram224_run (by decide +kernel)

private def box30328_24_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram223_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram225_run0 : Option (Grid 12) := box30328_24_gram225_run0Rows.map Grid.ofRows
private theorem box30328_24_gram225_run0_eq : (box30328_24_gram223_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram225_run0 := by decide +kernel

private theorem box30328_24_gram225_run : box30328_24_gram223_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram225_run0 :=
  box30328_24_gram225_run0_eq

def box30328_24_gram225 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram225_checked : box30328_24_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram223_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram225_run (by decide +kernel)

def box30328_24_gram223 : Tree 12 := .split 40 0x63b865a2a6b086a0a253a372607272b5a853a253a672a372b2a072b5a253a372b2a072b5a253a37280738753a253a3728230321043b853b7b2a0b370317031b772b5a0b571a5b0a5ba75807387535370 0 5 (134542403338319) box30328_24_gram224 box30328_24_gram225
private theorem box30328_24_gram223_checked : box30328_24_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram221_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram223_run box30328_24_gram223_left_eq box30328_24_gram223_right_eq box30328_24_gram224_checked box30328_24_gram225_checked

def box30328_24_gram221 : Tree 12 := .split 14 0xb3a031204210a372a172a072b052a051a1b0b2a03270725071502150 5 7 (-198087219154788) box30328_24_gram222 box30328_24_gram223
private theorem box30328_24_gram221_checked : box30328_24_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram213_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram221_run box30328_24_gram221_left_eq box30328_24_gram221_right_eq box30328_24_gram222_checked box30328_24_gram223_checked

def box30328_24_gram213 : Tree 12 := .split 80 0xb073a072b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a03270b073a372a072b052a051a1b0b3a0b2a072a0b073a051a1b0b3a0b073a372a072b3a072a03270b073a372a07272a0b3a7a372a0723270 0 5 (128860601135484) box30328_24_gram214 box30328_24_gram221
private theorem box30328_24_gram213_checked : box30328_24_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram212_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram213_run box30328_24_gram213_left_eq box30328_24_gram213_right_eq box30328_24_gram214_checked box30328_24_gram221_checked

private def box30328_24_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram212_right.bind (run row30328Orientation.signs 18 0xb073b370b073a172b052b3a0b2a071a5b073b3a26572a3726372a0723270725071507230))).map Grid.toRows)
private def box30328_24_gram226_run0 : Option (Grid 12) := box30328_24_gram226_run0Rows.map Grid.ofRows
private theorem box30328_24_gram226_run0_eq : (box30328_24_gram212_right.bind (run row30328Orientation.signs 18 0xb073b370b073a172b052b3a0b2a071a5b073b3a26572a3726372a0723270725071507230)) = box30328_24_gram226_run0 := by decide +kernel

private theorem box30328_24_gram226_run : box30328_24_gram212_right.bind (run row30328Orientation.signs 18 0xb073b370b073a172b052b3a0b2a071a5b073b3a26572a3726372a0723270725071507230) = box30328_24_gram226_run0 :=
  box30328_24_gram226_run0_eq

private def box30328_24_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram226_run0 0 0 0 5 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram226_left : Option (Grid 12) := box30328_24_gram226_leftRows.map Grid.ofRows
private theorem box30328_24_gram226_left_eq : splitChild? row30328Orientation.signs box30328_24_gram226_run0 0 0 0 5 (128860601135484) false = box30328_24_gram226_left := by decide +kernel

private def box30328_24_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram226_run0 0 0 0 5 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram226_right : Option (Grid 12) := box30328_24_gram226_rightRows.map Grid.ofRows
private theorem box30328_24_gram226_right_eq : splitChild? row30328Orientation.signs box30328_24_gram226_run0 0 0 0 5 (128860601135484) true = box30328_24_gram226_right := by decide +kernel

private def box30328_24_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram226_left.bind (run row30328Orientation.signs 8 0x65a0b3706370a072b0526052a0517250))).map Grid.toRows)
private def box30328_24_gram227_run0 : Option (Grid 12) := box30328_24_gram227_run0Rows.map Grid.ofRows
private theorem box30328_24_gram227_run0_eq : (box30328_24_gram226_left.bind (run row30328Orientation.signs 8 0x65a0b3706370a072b0526052a0517250)) = box30328_24_gram227_run0 := by decide +kernel

private theorem box30328_24_gram227_run : box30328_24_gram226_left.bind (run row30328Orientation.signs 8 0x65a0b3706370a072b0526052a0517250) = box30328_24_gram227_run0 :=
  box30328_24_gram227_run0_eq

private def box30328_24_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram227_run0 0 0 5 7 (-198087219154788) false).map Grid.toRows)
private def box30328_24_gram227_left : Option (Grid 12) := box30328_24_gram227_leftRows.map Grid.ofRows
private theorem box30328_24_gram227_left_eq : splitChild? row30328Orientation.signs box30328_24_gram227_run0 0 0 5 7 (-198087219154788) false = box30328_24_gram227_left := by decide +kernel

private def box30328_24_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram227_run0 0 0 5 7 (-198087219154788) true).map Grid.toRows)
private def box30328_24_gram227_right : Option (Grid 12) := box30328_24_gram227_rightRows.map Grid.ofRows
private theorem box30328_24_gram227_right_eq : splitChild? row30328Orientation.signs box30328_24_gram227_run0 0 0 5 7 (-198087219154788) true = box30328_24_gram227_right := by decide +kernel

private def box30328_24_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram227_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram228_run0 : Option (Grid 12) := box30328_24_gram228_run0Rows.map Grid.ofRows
private theorem box30328_24_gram228_run0_eq : (box30328_24_gram227_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram228_run0 := by decide +kernel

private theorem box30328_24_gram228_run : box30328_24_gram227_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram228_run0 :=
  box30328_24_gram228_run0_eq

def box30328_24_gram228 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram228_checked : box30328_24_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram227_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram228_run (by decide +kernel)

private def box30328_24_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram227_right.bind (run row30328Orientation.signs 28 0x706360526370763063b86583607386536370652063b86073865363b8865365b086a063b886738073a853875363a26052a6b053b7ba756572))).map Grid.toRows)
private def box30328_24_gram229_run0 : Option (Grid 12) := box30328_24_gram229_run0Rows.map Grid.ofRows
private theorem box30328_24_gram229_run0_eq : (box30328_24_gram227_right.bind (run row30328Orientation.signs 28 0x706360526370763063b86583607386536370652063b86073865363b8865365b086a063b886738073a853875363a26052a6b053b7ba756572)) = box30328_24_gram229_run0 := by decide +kernel

private theorem box30328_24_gram229_run : box30328_24_gram227_right.bind (run row30328Orientation.signs 28 0x706360526370763063b86583607386536370652063b86073865363b8865365b086a063b886738073a853875363a26052a6b053b7ba756572) = box30328_24_gram229_run0 :=
  box30328_24_gram229_run0_eq

def box30328_24_gram229 : Tree 12 := .close 28 0x706360526370763063b86583607386536370652063b86073865363b8865365b086a063b886738073a853875363a26052a6b053b7ba756572
private theorem box30328_24_gram229_checked : box30328_24_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram227_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram229_run (by decide +kernel)

def box30328_24_gram227 : Tree 12 := .split 8 0x65a0b3706370a072b0526052a0517250 5 7 (-198087219154788) box30328_24_gram228 box30328_24_gram229
private theorem box30328_24_gram227_checked : box30328_24_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram226_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram227_run box30328_24_gram227_left_eq box30328_24_gram227_right_eq box30328_24_gram228_checked box30328_24_gram229_checked

private def box30328_24_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram226_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram230_run0 : Option (Grid 12) := box30328_24_gram230_run0Rows.map Grid.ofRows
private theorem box30328_24_gram230_run0_eq : (box30328_24_gram226_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram230_run0 := by decide +kernel

private theorem box30328_24_gram230_run : box30328_24_gram226_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram230_run0 :=
  box30328_24_gram230_run0_eq

def box30328_24_gram230 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram230_checked : box30328_24_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram226_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram230_run (by decide +kernel)

def box30328_24_gram226 : Tree 12 := .split 18 0xb073b370b073a172b052b3a0b2a071a5b073b3a26572a3726372a0723270725071507230 0 5 (128860601135484) box30328_24_gram227 box30328_24_gram230
private theorem box30328_24_gram226_checked : box30328_24_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram212_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram226_run box30328_24_gram226_left_eq box30328_24_gram226_right_eq box30328_24_gram227_checked box30328_24_gram230_checked

def box30328_24_gram212 : Tree 12 := .split 7 0xb052a051a8b572b5a1b5b2a5ba75 0 7 (106133392324145) box30328_24_gram213 box30328_24_gram226
theorem box30328_24_gram212_checked : box30328_24_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram211_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram212_run box30328_24_gram212_left_eq box30328_24_gram212_right_eq box30328_24_gram213_checked box30328_24_gram226_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

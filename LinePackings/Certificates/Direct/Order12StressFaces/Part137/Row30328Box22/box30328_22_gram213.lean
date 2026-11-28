module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram212_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_22_gram213_run0 : Option (Grid 12) := box30328_22_gram213_run0Rows.map Grid.ofRows
private theorem box30328_22_gram213_run0_eq : (box30328_22_gram212_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_22_gram213_run0 := by decide +kernel

private theorem box30328_22_gram213_run : box30328_22_gram212_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_22_gram213_run0 :=
  box30328_22_gram213_run0_eq

private def box30328_22_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram213_run0 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram213_left : Option (Grid 12) := box30328_22_gram213_leftRows.map Grid.ofRows
private theorem box30328_22_gram213_left_eq : splitChild? row30328Orientation.signs box30328_22_gram213_run0 0 0 5 7 (-187146056203559) false = box30328_22_gram213_left := by decide +kernel

private def box30328_22_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram213_run0 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram213_right : Option (Grid 12) := box30328_22_gram213_rightRows.map Grid.ofRows
private theorem box30328_22_gram213_right_eq : splitChild? row30328Orientation.signs box30328_22_gram213_run0 0 0 5 7 (-187146056203559) true = box30328_22_gram213_right := by decide +kernel

private def box30328_22_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram213_left.bind (run row30328Orientation.signs 6 0xb0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram214_run0 : Option (Grid 12) := box30328_22_gram214_run0Rows.map Grid.ofRows
private theorem box30328_22_gram214_run0_eq : (box30328_22_gram213_left.bind (run row30328Orientation.signs 6 0xb0a5b052a051a1b5b2a5ba75)) = box30328_22_gram214_run0 := by decide +kernel

private theorem box30328_22_gram214_run : box30328_22_gram213_left.bind (run row30328Orientation.signs 6 0xb0a5b052a051a1b5b2a5ba75) = box30328_22_gram214_run0 :=
  box30328_22_gram214_run0_eq

private def box30328_22_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram214_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram214_left : Option (Grid 12) := box30328_22_gram214_leftRows.map Grid.ofRows
private theorem box30328_22_gram214_left_eq : splitChild? row30328Orientation.signs box30328_22_gram214_run0 0 0 0 7 (105357406632722) false = box30328_22_gram214_left := by decide +kernel

private def box30328_22_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram214_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram214_right : Option (Grid 12) := box30328_22_gram214_rightRows.map Grid.ofRows
private theorem box30328_22_gram214_right_eq : splitChild? row30328Orientation.signs box30328_22_gram214_run0 0 0 0 7 (105357406632722) true = box30328_22_gram214_right := by decide +kernel

private def box30328_22_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram214_left.bind (run row30328Orientation.signs 32 0xb073b3a0b2a0b073a372a072b3a072a03270a051a1b072a0b073a372a072b052a051a1b0b3a0b2a072a071a5b073a372a072b3a072a03270a07272a0a370a07272a0))).map Grid.toRows)
private def box30328_22_gram215_run0 : Option (Grid 12) := box30328_22_gram215_run0Rows.map Grid.ofRows
private theorem box30328_22_gram215_run0_eq : (box30328_22_gram214_left.bind (run row30328Orientation.signs 32 0xb073b3a0b2a0b073a372a072b3a072a03270a051a1b072a0b073a372a072b052a051a1b0b3a0b2a072a071a5b073a372a072b3a072a03270a07272a0a370a07272a0)) = box30328_22_gram215_run0 := by decide +kernel

private def box30328_22_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram215_run0.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_22_gram215_run32 : Option (Grid 12) := box30328_22_gram215_run32Rows.map Grid.ofRows
private theorem box30328_22_gram215_run32_eq : (box30328_22_gram215_run0.bind (run row30328Orientation.signs 1 0xb073)) = box30328_22_gram215_run32 := by decide +kernel

private theorem box30328_22_gram215_run : box30328_22_gram214_left.bind (run row30328Orientation.signs 33 0xb073b3a0b2a0b073a372a072b3a072a03270a051a1b072a0b073a372a072b052a051a1b0b3a0b2a072a071a5b073a372a072b3a072a03270a07272a0a370a07272a0) = box30328_22_gram215_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xb073b3a0b2a0b073a372a072b3a072a03270a051a1b072a0b073a372a072b052a051a1b0b3a0b2a072a071a5b073a372a072b3a072a03270a07272a0a370a07272a0 box30328_22_gram215_run0_eq (box30328_22_gram215_run32_eq)

private def box30328_22_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram215_run32 0 0 0 5 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram215_left : Option (Grid 12) := box30328_22_gram215_leftRows.map Grid.ofRows
private theorem box30328_22_gram215_left_eq : splitChild? row30328Orientation.signs box30328_22_gram215_run32 0 0 0 5 (128174959840615) false = box30328_22_gram215_left := by decide +kernel

private def box30328_22_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram215_run32 0 0 0 5 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram215_right : Option (Grid 12) := box30328_22_gram215_rightRows.map Grid.ofRows
private theorem box30328_22_gram215_right_eq : splitChild? row30328Orientation.signs box30328_22_gram215_run32 0 0 0 5 (128174959840615) true = box30328_22_gram215_right := by decide +kernel

private def box30328_22_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram215_left.bind (run row30328Orientation.signs 15 0x87b3a1b071b0b370b25043b8b073b370b073b3a03120b052a051a1b02150))).map Grid.toRows)
private def box30328_22_gram216_run0 : Option (Grid 12) := box30328_22_gram216_run0Rows.map Grid.ofRows
private theorem box30328_22_gram216_run0_eq : (box30328_22_gram215_left.bind (run row30328Orientation.signs 15 0x87b3a1b071b0b370b25043b8b073b370b073b3a03120b052a051a1b02150)) = box30328_22_gram216_run0 := by decide +kernel

private theorem box30328_22_gram216_run : box30328_22_gram215_left.bind (run row30328Orientation.signs 15 0x87b3a1b071b0b370b25043b8b073b370b073b3a03120b052a051a1b02150) = box30328_22_gram216_run0 :=
  box30328_22_gram216_run0_eq

private def box30328_22_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram216_run0 0 0 5 7 (-197591226135900) false).map Grid.toRows)
private def box30328_22_gram216_left : Option (Grid 12) := box30328_22_gram216_leftRows.map Grid.ofRows
private theorem box30328_22_gram216_left_eq : splitChild? row30328Orientation.signs box30328_22_gram216_run0 0 0 5 7 (-197591226135900) false = box30328_22_gram216_left := by decide +kernel

private def box30328_22_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram216_run0 0 0 5 7 (-197591226135900) true).map Grid.toRows)
private def box30328_22_gram216_right : Option (Grid 12) := box30328_22_gram216_rightRows.map Grid.ofRows
private theorem box30328_22_gram216_right_eq : splitChild? row30328Orientation.signs box30328_22_gram216_run0 0 0 5 7 (-197591226135900) true = box30328_22_gram216_right := by decide +kernel

private def box30328_22_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram216_left.bind (run row30328Orientation.signs 20 0x86baa85365a2a372a6b032a0823031b771a580738753a3726072a1b032a053b7a8b572b5a0b5ba75))).map Grid.toRows)
private def box30328_22_gram217_run0 : Option (Grid 12) := box30328_22_gram217_run0Rows.map Grid.ofRows
private theorem box30328_22_gram217_run0_eq : (box30328_22_gram216_left.bind (run row30328Orientation.signs 20 0x86baa85365a2a372a6b032a0823031b771a580738753a3726072a1b032a053b7a8b572b5a0b5ba75)) = box30328_22_gram217_run0 := by decide +kernel

private theorem box30328_22_gram217_run : box30328_22_gram216_left.bind (run row30328Orientation.signs 20 0x86baa85365a2a372a6b032a0823031b771a580738753a3726072a1b032a053b7a8b572b5a0b5ba75) = box30328_22_gram217_run0 :=
  box30328_22_gram217_run0_eq

private def box30328_22_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram217_run0 0 0 0 5 (122470571538642) false).map Grid.toRows)
private def box30328_22_gram217_left : Option (Grid 12) := box30328_22_gram217_leftRows.map Grid.ofRows
private theorem box30328_22_gram217_left_eq : splitChild? row30328Orientation.signs box30328_22_gram217_run0 0 0 0 5 (122470571538642) false = box30328_22_gram217_left := by decide +kernel

private def box30328_22_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram217_run0 0 0 0 5 (122470571538642) true).map Grid.toRows)
private def box30328_22_gram217_right : Option (Grid 12) := box30328_22_gram217_rightRows.map Grid.ofRows
private theorem box30328_22_gram217_right_eq : splitChild? row30328Orientation.signs box30328_22_gram217_run0 0 0 0 5 (122470571538642) true = box30328_22_gram217_right := by decide +kernel

private def box30328_22_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram217_left.bind (run row30328Orientation.signs 32 0x63413150612064a963b86073a4825382438286726052a832a63263b88276658386728732a43282b68653a2538253a37263724231865031204210321063b872b5657265b03170b25071502150))).map Grid.toRows)
private def box30328_22_gram218_run0 : Option (Grid 12) := box30328_22_gram218_run0Rows.map Grid.ofRows
private theorem box30328_22_gram218_run0_eq : (box30328_22_gram217_left.bind (run row30328Orientation.signs 32 0x63413150612064a963b86073a4825382438286726052a832a63263b88276658386728732a43282b68653a2538253a37263724231865031204210321063b872b5657265b03170b25071502150)) = box30328_22_gram218_run0 := by decide +kernel

private def box30328_22_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram218_run0.bind (run row30328Orientation.signs 6 0x63413150612064a963b86073))).map Grid.toRows)
private def box30328_22_gram218_run32 : Option (Grid 12) := box30328_22_gram218_run32Rows.map Grid.ofRows
private theorem box30328_22_gram218_run32_eq : (box30328_22_gram218_run0.bind (run row30328Orientation.signs 6 0x63413150612064a963b86073)) = box30328_22_gram218_run32 := by decide +kernel

private theorem box30328_22_gram218_run : box30328_22_gram217_left.bind (run row30328Orientation.signs 38 0x63413150612064a963b86073a4825382438286726052a832a63263b88276658386728732a43282b68653a2538253a37263724231865031204210321063b872b5657265b03170b25071502150) = box30328_22_gram218_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x63413150612064a963b86073a4825382438286726052a832a63263b88276658386728732a43282b68653a2538253a37263724231865031204210321063b872b5657265b03170b25071502150 box30328_22_gram218_run0_eq (box30328_22_gram218_run32_eq)

def box30328_22_gram218 : Tree 12 := .close 38 0x63413150612064a963b86073a4825382438286726052a832a63263b88276658386728732a43282b68653a2538253a37263724231865031204210321063b872b5657265b03170b25071502150
private theorem box30328_22_gram218_checked : box30328_22_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram217_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram218_run (by decide +kernel)

private def box30328_22_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram217_right.bind (run row30328Orientation.signs 20 0x80738762805282768653825387326532321063b882b68653637265b0657053703170725071502150))).map Grid.toRows)
private def box30328_22_gram219_run0 : Option (Grid 12) := box30328_22_gram219_run0Rows.map Grid.ofRows
private theorem box30328_22_gram219_run0_eq : (box30328_22_gram217_right.bind (run row30328Orientation.signs 20 0x80738762805282768653825387326532321063b882b68653637265b0657053703170725071502150)) = box30328_22_gram219_run0 := by decide +kernel

private theorem box30328_22_gram219_run : box30328_22_gram217_right.bind (run row30328Orientation.signs 20 0x80738762805282768653825387326532321063b882b68653637265b0657053703170725071502150) = box30328_22_gram219_run0 :=
  box30328_22_gram219_run0_eq

def box30328_22_gram219 : Tree 12 := .close 20 0x80738762805282768653825387326532321063b882b68653637265b0657053703170725071502150
private theorem box30328_22_gram219_checked : box30328_22_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram217_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram219_run (by decide +kernel)

def box30328_22_gram217 : Tree 12 := .split 20 0x86baa85365a2a372a6b032a0823031b771a580738753a3726072a1b032a053b7a8b572b5a0b5ba75 0 5 (122470571538642) box30328_22_gram218 box30328_22_gram219
private theorem box30328_22_gram217_checked : box30328_22_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram216_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram217_run box30328_22_gram217_left_eq box30328_22_gram217_right_eq box30328_22_gram218_checked box30328_22_gram219_checked

private def box30328_22_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram216_right.bind (run row30328Orientation.signs 32 0x20a5a284a08442a342838073a853a253a05343a2a48253824382a37287628052a83276328532a43240814271748081508730812063b880b672868276817674838073607372638653a25382535382a37263726172876260528732653272a063b882b665838673a253a3726372a0728762403186a072a063b843b882b6a853a2538253a37286a0823071305320b410421032108073a8538753a672a372a072607274b140313170321053b731b7a8b572b571a5))).map Grid.toRows)
private def box30328_22_gram220_run0 : Option (Grid 12) := box30328_22_gram220_run0Rows.map Grid.ofRows
private theorem box30328_22_gram220_run0_eq : (box30328_22_gram216_right.bind (run row30328Orientation.signs 32 0x20a5a284a08442a342838073a853a253a05343a2a48253824382a37287628052a83276328532a43240814271748081508730812063b880b672868276817674838073607372638653a25382535382a37263726172876260528732653272a063b882b665838673a253a3726372a0728762403186a072a063b843b882b6a853a2538253a37286a0823071305320b410421032108073a8538753a672a372a072607274b140313170321053b731b7a8b572b571a5)) = box30328_22_gram220_run0 := by decide +kernel

private def box30328_22_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram220_run0.bind (run row30328Orientation.signs 32 0x20a5a284a08442a342838073a853a253a05343a2a48253824382a37287628052a83276328532a43240814271748081508730812063b880b672868276817674838073607372638653a25382535382a37263726172876260528732653272a063b882b665838673a253a3726372a07287624031))).map Grid.toRows)
private def box30328_22_gram220_run32 : Option (Grid 12) := box30328_22_gram220_run32Rows.map Grid.ofRows
private theorem box30328_22_gram220_run32_eq : (box30328_22_gram220_run0.bind (run row30328Orientation.signs 32 0x20a5a284a08442a342838073a853a253a05343a2a48253824382a37287628052a83276328532a43240814271748081508730812063b880b672868276817674838073607372638653a25382535382a37263726172876260528732653272a063b882b665838673a253a3726372a07287624031)) = box30328_22_gram220_run32 := by decide +kernel

private def box30328_22_gram220_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram220_run32.bind (run row30328Orientation.signs 25 0x20a5a284a08442a342838073a853a253a05343a2a48253824382a37287628052a83276328532a43240814271748081508730))).map Grid.toRows)
private def box30328_22_gram220_run64 : Option (Grid 12) := box30328_22_gram220_run64Rows.map Grid.ofRows
private theorem box30328_22_gram220_run64_eq : (box30328_22_gram220_run32.bind (run row30328Orientation.signs 25 0x20a5a284a08442a342838073a853a253a05343a2a48253824382a37287628052a83276328532a43240814271748081508730)) = box30328_22_gram220_run64 := by decide +kernel

private theorem box30328_22_gram220_run : box30328_22_gram216_right.bind (run row30328Orientation.signs 89 0x20a5a284a08442a342838073a853a253a05343a2a48253824382a37287628052a83276328532a43240814271748081508730812063b880b672868276817674838073607372638653a25382535382a37263726172876260528732653272a063b882b665838673a253a3726372a0728762403186a072a063b843b882b6a853a2538253a37286a0823071305320b410421032108073a8538753a672a372a072607274b140313170321053b731b7a8b572b571a5) = box30328_22_gram220_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x20a5a284a08442a342838073a853a253a05343a2a48253824382a37287628052a83276328532a43240814271748081508730812063b880b672868276817674838073607372638653a25382535382a37263726172876260528732653272a063b882b665838673a253a3726372a0728762403186a072a063b843b882b6a853a2538253a37286a0823071305320b410421032108073a8538753a672a372a072607274b140313170321053b731b7a8b572b571a5 box30328_22_gram220_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x20a5a284a08442a342838073a853a253a05343a2a48253824382a37287628052a83276328532a43240814271748081508730812063b880b672868276817674838073607372638653a25382535382a37263726172876260528732653272a063b882b665838673a253a3726372a07287624031 box30328_22_gram220_run32_eq (box30328_22_gram220_run64_eq))

def box30328_22_gram220 : Tree 12 := .close 89 0x20a5a284a08442a342838073a853a253a05343a2a48253824382a37287628052a83276328532a43240814271748081508730812063b880b672868276817674838073607372638653a25382535382a37263726172876260528732653272a063b882b665838673a253a3726372a0728762403186a072a063b843b882b6a853a2538253a37286a0823071305320b410421032108073a8538753a672a372a072607274b140313170321053b731b7a8b572b571a5
private theorem box30328_22_gram220_checked : box30328_22_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram216_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram220_run (by decide +kernel)

def box30328_22_gram216 : Tree 12 := .split 15 0x87b3a1b071b0b370b25043b8b073b370b073b3a03120b052a051a1b02150 5 7 (-197591226135900) box30328_22_gram217 box30328_22_gram220
private theorem box30328_22_gram216_checked : box30328_22_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram215_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram216_run box30328_22_gram216_left_eq box30328_22_gram216_right_eq box30328_22_gram217_checked box30328_22_gram220_checked

private def box30328_22_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram215_right.bind (run row30328Orientation.signs 10 0x71b0b370b073b3a03120a0b5b052a051a1b02150))).map Grid.toRows)
private def box30328_22_gram221_run0 : Option (Grid 12) := box30328_22_gram221_run0Rows.map Grid.ofRows
private theorem box30328_22_gram221_run0_eq : (box30328_22_gram215_right.bind (run row30328Orientation.signs 10 0x71b0b370b073b3a03120a0b5b052a051a1b02150)) = box30328_22_gram221_run0 := by decide +kernel

private theorem box30328_22_gram221_run : box30328_22_gram215_right.bind (run row30328Orientation.signs 10 0x71b0b370b073b3a03120a0b5b052a051a1b02150) = box30328_22_gram221_run0 :=
  box30328_22_gram221_run0_eq

private def box30328_22_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram221_run0 0 0 5 7 (-197591226135900) false).map Grid.toRows)
private def box30328_22_gram221_left : Option (Grid 12) := box30328_22_gram221_leftRows.map Grid.ofRows
private theorem box30328_22_gram221_left_eq : splitChild? row30328Orientation.signs box30328_22_gram221_run0 0 0 5 7 (-197591226135900) false = box30328_22_gram221_left := by decide +kernel

private def box30328_22_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram221_run0 0 0 5 7 (-197591226135900) true).map Grid.toRows)
private def box30328_22_gram221_right : Option (Grid 12) := box30328_22_gram221_rightRows.map Grid.ofRows
private theorem box30328_22_gram221_right_eq : splitChild? row30328Orientation.signs box30328_22_gram221_run0 0 0 5 7 (-197591226135900) true = box30328_22_gram221_right := by decide +kernel

private def box30328_22_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram221_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram222_run0 : Option (Grid 12) := box30328_22_gram222_run0Rows.map Grid.ofRows
private theorem box30328_22_gram222_run0_eq : (box30328_22_gram221_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram222_run0 := by decide +kernel

private theorem box30328_22_gram222_run : box30328_22_gram221_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram222_run0 :=
  box30328_22_gram222_run0_eq

def box30328_22_gram222 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram222_checked : box30328_22_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram221_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram222_run (by decide +kernel)

private def box30328_22_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram221_right.bind (run row30328Orientation.signs 32 0x70636052763263b8658787658653538287328532653263b8658782768672873282b6865365a2a6b086a063b88073a8538753a2538253a3726372607286a08230321053b772b58073a8538753a672a3726072b2a072a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_22_gram223_run0 : Option (Grid 12) := box30328_22_gram223_run0Rows.map Grid.ofRows
private theorem box30328_22_gram223_run0_eq : (box30328_22_gram221_right.bind (run row30328Orientation.signs 32 0x70636052763263b8658787658653538287328532653263b8658782768672873282b6865365a2a6b086a063b88073a8538753a2538253a3726372607286a08230321053b772b58073a8538753a672a3726072b2a072a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75)) = box30328_22_gram223_run0 := by decide +kernel

private def box30328_22_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram223_run0.bind (run row30328Orientation.signs 23 0x70636052763263b8658787658653538287328532653263b8658782768672873282b6865365a2a6b086a063b88073))).map Grid.toRows)
private def box30328_22_gram223_run32 : Option (Grid 12) := box30328_22_gram223_run32Rows.map Grid.ofRows
private theorem box30328_22_gram223_run32_eq : (box30328_22_gram223_run0.bind (run row30328Orientation.signs 23 0x70636052763263b8658787658653538287328532653263b8658782768672873282b6865365a2a6b086a063b88073)) = box30328_22_gram223_run32 := by decide +kernel

private theorem box30328_22_gram223_run : box30328_22_gram221_right.bind (run row30328Orientation.signs 55 0x70636052763263b8658787658653538287328532653263b8658782768672873282b6865365a2a6b086a063b88073a8538753a2538253a3726372607286a08230321053b772b58073a8538753a672a3726072b2a072a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75) = box30328_22_gram223_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x70636052763263b8658787658653538287328532653263b8658782768672873282b6865365a2a6b086a063b88073a8538753a2538253a3726372607286a08230321053b772b58073a8538753a672a3726072b2a072a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75 box30328_22_gram223_run0_eq (box30328_22_gram223_run32_eq)

def box30328_22_gram223 : Tree 12 := .close 55 0x70636052763263b8658787658653538287328532653263b8658782768672873282b6865365a2a6b086a063b88073a8538753a2538253a3726372607286a08230321053b772b58073a8538753a672a3726072b2a072a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75
private theorem box30328_22_gram223_checked : box30328_22_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram221_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram223_run (by decide +kernel)

def box30328_22_gram221 : Tree 12 := .split 10 0x71b0b370b073b3a03120a0b5b052a051a1b02150 5 7 (-197591226135900) box30328_22_gram222 box30328_22_gram223
private theorem box30328_22_gram221_checked : box30328_22_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram215_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram221_run box30328_22_gram221_left_eq box30328_22_gram221_right_eq box30328_22_gram222_checked box30328_22_gram223_checked

def box30328_22_gram215 : Tree 12 := .split 33 0xb073b3a0b2a0b073a372a072b3a072a03270a051a1b072a0b073a372a072b052a051a1b0b3a0b2a072a071a5b073a372a072b3a072a03270a07272a0a370a07272a0 0 5 (128174959840615) box30328_22_gram216 box30328_22_gram221
private theorem box30328_22_gram215_checked : box30328_22_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram214_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram215_run box30328_22_gram215_left_eq box30328_22_gram215_right_eq box30328_22_gram216_checked box30328_22_gram221_checked

private def box30328_22_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram214_right.bind (run row30328Orientation.signs 8 0xb2a0b073b3a0a372a072327072507230))).map Grid.toRows)
private def box30328_22_gram224_run0 : Option (Grid 12) := box30328_22_gram224_run0Rows.map Grid.ofRows
private theorem box30328_22_gram224_run0_eq : (box30328_22_gram214_right.bind (run row30328Orientation.signs 8 0xb2a0b073b3a0a372a072327072507230)) = box30328_22_gram224_run0 := by decide +kernel

private theorem box30328_22_gram224_run : box30328_22_gram214_right.bind (run row30328Orientation.signs 8 0xb2a0b073b3a0a372a072327072507230) = box30328_22_gram224_run0 :=
  box30328_22_gram224_run0_eq

private def box30328_22_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram224_run0 0 0 0 5 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram224_left : Option (Grid 12) := box30328_22_gram224_leftRows.map Grid.ofRows
private theorem box30328_22_gram224_left_eq : splitChild? row30328Orientation.signs box30328_22_gram224_run0 0 0 0 5 (128174959840615) false = box30328_22_gram224_left := by decide +kernel

private def box30328_22_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram224_run0 0 0 0 5 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram224_right : Option (Grid 12) := box30328_22_gram224_rightRows.map Grid.ofRows
private theorem box30328_22_gram224_right_eq : splitChild? row30328Orientation.signs box30328_22_gram224_run0 0 0 0 5 (128174959840615) true = box30328_22_gram224_right := by decide +kernel

private def box30328_22_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram224_left.bind (run row30328Orientation.signs 18 0xa37232a0a37232a0a372a072605272b532a0b370b250a6726572a372b052a05172502150))).map Grid.toRows)
private def box30328_22_gram225_run0 : Option (Grid 12) := box30328_22_gram225_run0Rows.map Grid.ofRows
private theorem box30328_22_gram225_run0_eq : (box30328_22_gram224_left.bind (run row30328Orientation.signs 18 0xa37232a0a37232a0a372a072605272b532a0b370b250a6726572a372b052a05172502150)) = box30328_22_gram225_run0 := by decide +kernel

private theorem box30328_22_gram225_run : box30328_22_gram224_left.bind (run row30328Orientation.signs 18 0xa37232a0a37232a0a372a072605272b532a0b370b250a6726572a372b052a05172502150) = box30328_22_gram225_run0 :=
  box30328_22_gram225_run0_eq

private def box30328_22_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram225_run0 0 0 5 7 (-197591226135900) false).map Grid.toRows)
private def box30328_22_gram225_left : Option (Grid 12) := box30328_22_gram225_leftRows.map Grid.ofRows
private theorem box30328_22_gram225_left_eq : splitChild? row30328Orientation.signs box30328_22_gram225_run0 0 0 5 7 (-197591226135900) false = box30328_22_gram225_left := by decide +kernel

private def box30328_22_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram225_run0 0 0 5 7 (-197591226135900) true).map Grid.toRows)
private def box30328_22_gram225_right : Option (Grid 12) := box30328_22_gram225_rightRows.map Grid.ofRows
private theorem box30328_22_gram225_right_eq : splitChild? row30328Orientation.signs box30328_22_gram225_run0 0 0 5 7 (-197591226135900) true = box30328_22_gram225_right := by decide +kernel

private def box30328_22_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram225_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram226_run0 : Option (Grid 12) := box30328_22_gram226_run0Rows.map Grid.ofRows
private theorem box30328_22_gram226_run0_eq : (box30328_22_gram225_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram226_run0 := by decide +kernel

private theorem box30328_22_gram226_run : box30328_22_gram225_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram226_run0 :=
  box30328_22_gram226_run0_eq

def box30328_22_gram226 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram226_checked : box30328_22_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram225_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram226_run (by decide +kernel)

private def box30328_22_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram225_right.bind (run row30328Orientation.signs 23 0x7063605263b86583865363726532321063b865b086a0317071a531a58073a853875365a2a6b0a1b053b7a8b5ba75))).map Grid.toRows)
private def box30328_22_gram227_run0 : Option (Grid 12) := box30328_22_gram227_run0Rows.map Grid.ofRows
private theorem box30328_22_gram227_run0_eq : (box30328_22_gram225_right.bind (run row30328Orientation.signs 23 0x7063605263b86583865363726532321063b865b086a0317071a531a58073a853875365a2a6b0a1b053b7a8b5ba75)) = box30328_22_gram227_run0 := by decide +kernel

private theorem box30328_22_gram227_run : box30328_22_gram225_right.bind (run row30328Orientation.signs 23 0x7063605263b86583865363726532321063b865b086a0317071a531a58073a853875365a2a6b0a1b053b7a8b5ba75) = box30328_22_gram227_run0 :=
  box30328_22_gram227_run0_eq

def box30328_22_gram227 : Tree 12 := .close 23 0x7063605263b86583865363726532321063b865b086a0317071a531a58073a853875365a2a6b0a1b053b7a8b5ba75
private theorem box30328_22_gram227_checked : box30328_22_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram225_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram227_run (by decide +kernel)

def box30328_22_gram225 : Tree 12 := .split 18 0xa37232a0a37232a0a372a072605272b532a0b370b250a6726572a372b052a05172502150 5 7 (-197591226135900) box30328_22_gram226 box30328_22_gram227
private theorem box30328_22_gram225_checked : box30328_22_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram224_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram225_run box30328_22_gram225_left_eq box30328_22_gram225_right_eq box30328_22_gram226_checked box30328_22_gram227_checked

private def box30328_22_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram224_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram228_run0 : Option (Grid 12) := box30328_22_gram228_run0Rows.map Grid.ofRows
private theorem box30328_22_gram228_run0_eq : (box30328_22_gram224_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram228_run0 := by decide +kernel

private theorem box30328_22_gram228_run : box30328_22_gram224_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram228_run0 :=
  box30328_22_gram228_run0_eq

def box30328_22_gram228 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram228_checked : box30328_22_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram224_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram228_run (by decide +kernel)

def box30328_22_gram224 : Tree 12 := .split 8 0xb2a0b073b3a0a372a072327072507230 0 5 (128174959840615) box30328_22_gram225 box30328_22_gram228
private theorem box30328_22_gram224_checked : box30328_22_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram214_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram224_run box30328_22_gram224_left_eq box30328_22_gram224_right_eq box30328_22_gram225_checked box30328_22_gram228_checked

def box30328_22_gram214 : Tree 12 := .split 6 0xb0a5b052a051a1b5b2a5ba75 0 7 (105357406632722) box30328_22_gram215 box30328_22_gram224
private theorem box30328_22_gram214_checked : box30328_22_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram213_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram214_run box30328_22_gram214_left_eq box30328_22_gram214_right_eq box30328_22_gram215_checked box30328_22_gram224_checked

private def box30328_22_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram213_right.bind (run row30328Orientation.signs 8 0x72a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram229_run0 : Option (Grid 12) := box30328_22_gram229_run0Rows.map Grid.ofRows
private theorem box30328_22_gram229_run0_eq : (box30328_22_gram213_right.bind (run row30328Orientation.signs 8 0x72a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_22_gram229_run0 := by decide +kernel

private theorem box30328_22_gram229_run : box30328_22_gram213_right.bind (run row30328Orientation.signs 8 0x72a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_22_gram229_run0 :=
  box30328_22_gram229_run0_eq

private def box30328_22_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram229_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram229_left : Option (Grid 12) := box30328_22_gram229_leftRows.map Grid.ofRows
private theorem box30328_22_gram229_left_eq : splitChild? row30328Orientation.signs box30328_22_gram229_run0 0 0 0 7 (105357406632722) false = box30328_22_gram229_left := by decide +kernel

private def box30328_22_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram229_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram229_right : Option (Grid 12) := box30328_22_gram229_rightRows.map Grid.ofRows
private theorem box30328_22_gram229_right_eq : splitChild? row30328Orientation.signs box30328_22_gram229_run0 0 0 0 7 (105357406632722) true = box30328_22_gram229_right := by decide +kernel

private def box30328_22_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram229_left.bind (run row30328Orientation.signs 2 0xa07272a0))).map Grid.toRows)
private def box30328_22_gram230_run0 : Option (Grid 12) := box30328_22_gram230_run0Rows.map Grid.ofRows
private theorem box30328_22_gram230_run0_eq : (box30328_22_gram229_left.bind (run row30328Orientation.signs 2 0xa07272a0)) = box30328_22_gram230_run0 := by decide +kernel

private theorem box30328_22_gram230_run : box30328_22_gram229_left.bind (run row30328Orientation.signs 2 0xa07272a0) = box30328_22_gram230_run0 :=
  box30328_22_gram230_run0_eq

private def box30328_22_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram230_run0 0 0 0 5 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram230_left : Option (Grid 12) := box30328_22_gram230_leftRows.map Grid.ofRows
private theorem box30328_22_gram230_left_eq : splitChild? row30328Orientation.signs box30328_22_gram230_run0 0 0 0 5 (128174959840615) false = box30328_22_gram230_left := by decide +kernel

private def box30328_22_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram230_run0 0 0 0 5 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram230_right : Option (Grid 12) := box30328_22_gram230_rightRows.map Grid.ofRows
private theorem box30328_22_gram230_right_eq : splitChild? row30328Orientation.signs box30328_22_gram230_run0 0 0 0 5 (128174959840615) true = box30328_22_gram230_right := by decide +kernel

private def box30328_22_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram230_left.bind (run row30328Orientation.signs 32 0x856086508520652060b882b680b66085658386738073607287628732653263b882b6867363a26372873272a087a3a853a2538253a372823053203210a8b787b380738753b3703170532053b731b7b073a072a051b3a072b571a5a372a172a072b052b271b071a05132703120721071a5a1727120721071a5b0a5a0512150))).map Grid.toRows)
private def box30328_22_gram231_run0 : Option (Grid 12) := box30328_22_gram231_run0Rows.map Grid.ofRows
private theorem box30328_22_gram231_run0_eq : (box30328_22_gram230_left.bind (run row30328Orientation.signs 32 0x856086508520652060b882b680b66085658386738073607287628732653263b882b6867363a26372873272a087a3a853a2538253a372823053203210a8b787b380738753b3703170532053b731b7b073a072a051b3a072b571a5a372a172a072b052b271b071a05132703120721071a5a1727120721071a5b0a5a0512150)) = box30328_22_gram231_run0 := by decide +kernel

private def box30328_22_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram231_run0.bind (run row30328Orientation.signs 31 0x856086508520652060b882b680b66085658386738073607287628732653263b882b6867363a26372873272a087a3a853a2538253a372823053203210a8b7))).map Grid.toRows)
private def box30328_22_gram231_run32 : Option (Grid 12) := box30328_22_gram231_run32Rows.map Grid.ofRows
private theorem box30328_22_gram231_run32_eq : (box30328_22_gram231_run0.bind (run row30328Orientation.signs 31 0x856086508520652060b882b680b66085658386738073607287628732653263b882b6867363a26372873272a087a3a853a2538253a372823053203210a8b7)) = box30328_22_gram231_run32 := by decide +kernel

private theorem box30328_22_gram231_run : box30328_22_gram230_left.bind (run row30328Orientation.signs 63 0x856086508520652060b882b680b66085658386738073607287628732653263b882b6867363a26372873272a087a3a853a2538253a372823053203210a8b787b380738753b3703170532053b731b7b073a072a051b3a072b571a5a372a172a072b052b271b071a05132703120721071a5a1727120721071a5b0a5a0512150) = box30328_22_gram231_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x856086508520652060b882b680b66085658386738073607287628732653263b882b6867363a26372873272a087a3a853a2538253a372823053203210a8b787b380738753b3703170532053b731b7b073a072a051b3a072b571a5a372a172a072b052b271b071a05132703120721071a5a1727120721071a5b0a5a0512150 box30328_22_gram231_run0_eq (box30328_22_gram231_run32_eq)

def box30328_22_gram231 : Tree 12 := .close 63 0x856086508520652060b882b680b66085658386738073607287628732653263b882b6867363a26372873272a087a3a853a2538253a372823053203210a8b787b380738753b3703170532053b731b7b073a072a051b3a072b571a5a372a172a072b052b271b071a05132703120721071a5a1727120721071a5b0a5a0512150
private theorem box30328_22_gram231_checked : box30328_22_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram230_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram231_run (by decide +kernel)

private def box30328_22_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram230_right.bind (run row30328Orientation.signs 32 0x53103210317031b7b3a0a372a072a05171b03270721072b571a5a172b052b271b07171b072a0a0b571a5b0a5a172b052b271a051a1b072a07120312071a5b0a5a0512150))).map Grid.toRows)
private def box30328_22_gram232_run0 : Option (Grid 12) := box30328_22_gram232_run0Rows.map Grid.ofRows
private theorem box30328_22_gram232_run0_eq : (box30328_22_gram230_right.bind (run row30328Orientation.signs 32 0x53103210317031b7b3a0a372a072a05171b03270721072b571a5a172b052b271b07171b072a0a0b571a5b0a5a172b052b271a051a1b072a07120312071a5b0a5a0512150)) = box30328_22_gram232_run0 := by decide +kernel

private def box30328_22_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram232_run0.bind (run row30328Orientation.signs 2 0x53103210))).map Grid.toRows)
private def box30328_22_gram232_run32 : Option (Grid 12) := box30328_22_gram232_run32Rows.map Grid.ofRows
private theorem box30328_22_gram232_run32_eq : (box30328_22_gram232_run0.bind (run row30328Orientation.signs 2 0x53103210)) = box30328_22_gram232_run32 := by decide +kernel

private theorem box30328_22_gram232_run : box30328_22_gram230_right.bind (run row30328Orientation.signs 34 0x53103210317031b7b3a0a372a072a05171b03270721072b571a5a172b052b271b07171b072a0a0b571a5b0a5a172b052b271a051a1b072a07120312071a5b0a5a0512150) = box30328_22_gram232_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x53103210317031b7b3a0a372a072a05171b03270721072b571a5a172b052b271b07171b072a0a0b571a5b0a5a172b052b271a051a1b072a07120312071a5b0a5a0512150 box30328_22_gram232_run0_eq (box30328_22_gram232_run32_eq)

private def box30328_22_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram232_run32 0 0 5 7 (-176700886271219) false).map Grid.toRows)
private def box30328_22_gram232_left : Option (Grid 12) := box30328_22_gram232_leftRows.map Grid.ofRows
private theorem box30328_22_gram232_left_eq : splitChild? row30328Orientation.signs box30328_22_gram232_run32 0 0 5 7 (-176700886271219) false = box30328_22_gram232_left := by decide +kernel

private def box30328_22_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram232_run32 0 0 5 7 (-176700886271219) true).map Grid.toRows)
private def box30328_22_gram232_right : Option (Grid 12) := box30328_22_gram232_rightRows.map Grid.ofRows
private theorem box30328_22_gram232_right_eq : splitChild? row30328Orientation.signs box30328_22_gram232_run32 0 0 5 7 (-176700886271219) true = box30328_22_gram232_right := by decide +kernel

private def box30328_22_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram232_left.bind (run row30328Orientation.signs 32 0x80767685876565838073538287626052873286b072a0652060b882b680b6658386738073a2538253a3726372a0726072876286a072a05310321063b853b782b686738073a8538753a253825363a2a672a3726372a0726072b07171b072a0b370317053b7a8b572b571a5b0a5ba7582738753a253a372a172b27172a0))).map Grid.toRows)
private def box30328_22_gram233_run0 : Option (Grid 12) := box30328_22_gram233_run0Rows.map Grid.ofRows
private theorem box30328_22_gram233_run0_eq : (box30328_22_gram232_left.bind (run row30328Orientation.signs 32 0x80767685876565838073538287626052873286b072a0652060b882b680b6658386738073a2538253a3726372a0726072876286a072a05310321063b853b782b686738073a8538753a253825363a2a672a3726372a0726072b07171b072a0b370317053b7a8b572b571a5b0a5ba7582738753a253a372a172b27172a0)) = box30328_22_gram233_run0 := by decide +kernel

private def box30328_22_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram233_run0.bind (run row30328Orientation.signs 30 0x80767685876565838073538287626052873286b072a0652060b882b680b6658386738073a2538253a3726372a0726072876286a072a05310321063b8))).map Grid.toRows)
private def box30328_22_gram233_run32 : Option (Grid 12) := box30328_22_gram233_run32Rows.map Grid.ofRows
private theorem box30328_22_gram233_run32_eq : (box30328_22_gram233_run0.bind (run row30328Orientation.signs 30 0x80767685876565838073538287626052873286b072a0652060b882b680b6658386738073a2538253a3726372a0726072876286a072a05310321063b8)) = box30328_22_gram233_run32 := by decide +kernel

private theorem box30328_22_gram233_run : box30328_22_gram232_left.bind (run row30328Orientation.signs 62 0x80767685876565838073538287626052873286b072a0652060b882b680b6658386738073a2538253a3726372a0726072876286a072a05310321063b853b782b686738073a8538753a253825363a2a672a3726372a0726072b07171b072a0b370317053b7a8b572b571a5b0a5ba7582738753a253a372a172b27172a0) = box30328_22_gram233_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x80767685876565838073538287626052873286b072a0652060b882b680b6658386738073a2538253a3726372a0726072876286a072a05310321063b853b782b686738073a8538753a253825363a2a672a3726372a0726072b07171b072a0b370317053b7a8b572b571a5b0a5ba7582738753a253a372a172b27172a0 box30328_22_gram233_run0_eq (box30328_22_gram233_run32_eq)

def box30328_22_gram233 : Tree 12 := .close 62 0x80767685876565838073538287626052873286b072a0652060b882b680b6658386738073a2538253a3726372a0726072876286a072a05310321063b853b782b686738073a8538753a253825363a2a672a3726372a0726072b07171b072a0b370317053b7a8b572b571a5b0a5ba7582738753a253a372a172b27172a0
private theorem box30328_22_gram233_checked : box30328_22_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram232_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram233_run (by decide +kernel)

private def box30328_22_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram232_right.bind (run row30328Orientation.signs 28 0x8562853282b6658386538253637265b0b2a072a05310321063b8867382738753a253a3726372a0726072b07131707120721053b772b571a5))).map Grid.toRows)
private def box30328_22_gram234_run0 : Option (Grid 12) := box30328_22_gram234_run0Rows.map Grid.ofRows
private theorem box30328_22_gram234_run0_eq : (box30328_22_gram232_right.bind (run row30328Orientation.signs 28 0x8562853282b6658386538253637265b0b2a072a05310321063b8867382738753a253a3726372a0726072b07131707120721053b772b571a5)) = box30328_22_gram234_run0 := by decide +kernel

private theorem box30328_22_gram234_run : box30328_22_gram232_right.bind (run row30328Orientation.signs 28 0x8562853282b6658386538253637265b0b2a072a05310321063b8867382738753a253a3726372a0726072b07131707120721053b772b571a5) = box30328_22_gram234_run0 :=
  box30328_22_gram234_run0_eq

def box30328_22_gram234 : Tree 12 := .close 28 0x8562853282b6658386538253637265b0b2a072a05310321063b8867382738753a253a3726372a0726072b07131707120721053b772b571a5
private theorem box30328_22_gram234_checked : box30328_22_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram232_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram234_run (by decide +kernel)

def box30328_22_gram232 : Tree 12 := .split 34 0x53103210317031b7b3a0a372a072a05171b03270721072b571a5a172b052b271b07171b072a0a0b571a5b0a5a172b052b271a051a1b072a07120312071a5b0a5a0512150 5 7 (-176700886271219) box30328_22_gram233 box30328_22_gram234
private theorem box30328_22_gram232_checked : box30328_22_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram230_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram232_run box30328_22_gram232_left_eq box30328_22_gram232_right_eq box30328_22_gram233_checked box30328_22_gram234_checked

def box30328_22_gram230 : Tree 12 := .split 2 0xa07272a0 0 5 (128174959840615) box30328_22_gram231 box30328_22_gram232
private theorem box30328_22_gram230_checked : box30328_22_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram229_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram230_run box30328_22_gram230_left_eq box30328_22_gram230_right_eq box30328_22_gram231_checked box30328_22_gram232_checked

private def box30328_22_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram229_right.bind (run row30328Orientation.signs 32 0xb073b370b073b052b3a0b2a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a071a5b073a372a072b052a051a1b0b3a0b2a072a0b073a372a072a051b3a072a03270a120b073a372a072b3a072a0a3726372a07232707230))).map Grid.toRows)
private def box30328_22_gram235_run0 : Option (Grid 12) := box30328_22_gram235_run0Rows.map Grid.ofRows
private theorem box30328_22_gram235_run0_eq : (box30328_22_gram229_right.bind (run row30328Orientation.signs 32 0xb073b370b073b052b3a0b2a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a071a5b073a372a072b052a051a1b0b3a0b2a072a0b073a372a072a051b3a072a03270a120b073a372a072b3a072a0a3726372a07232707230)) = box30328_22_gram235_run0 := by decide +kernel

private def box30328_22_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram235_run0.bind (run row30328Orientation.signs 31 0xb073b370b073b052b3a0b2a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051))).map Grid.toRows)
private def box30328_22_gram235_run32 : Option (Grid 12) := box30328_22_gram235_run32Rows.map Grid.ofRows
private theorem box30328_22_gram235_run32_eq : (box30328_22_gram235_run0.bind (run row30328Orientation.signs 31 0xb073b370b073b052b3a0b2a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051)) = box30328_22_gram235_run32 := by decide +kernel

private theorem box30328_22_gram235_run : box30328_22_gram229_right.bind (run row30328Orientation.signs 63 0xb073b370b073b052b3a0b2a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a071a5b073a372a072b052a051a1b0b3a0b2a072a0b073a372a072a051b3a072a03270a120b073a372a072b3a072a0a3726372a07232707230) = box30328_22_gram235_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0xb073b370b073b052b3a0b2a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a071a5b073a372a072b052a051a1b0b3a0b2a072a0b073a372a072a051b3a072a03270a120b073a372a072b3a072a0a3726372a07232707230 box30328_22_gram235_run0_eq (box30328_22_gram235_run32_eq)

private def box30328_22_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram235_run32 0 0 0 5 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram235_left : Option (Grid 12) := box30328_22_gram235_leftRows.map Grid.ofRows
private theorem box30328_22_gram235_left_eq : splitChild? row30328Orientation.signs box30328_22_gram235_run32 0 0 0 5 (128174959840615) false = box30328_22_gram235_left := by decide +kernel

private def box30328_22_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram235_run32 0 0 0 5 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram235_right : Option (Grid 12) := box30328_22_gram235_rightRows.map Grid.ofRows
private theorem box30328_22_gram235_right_eq : splitChild? row30328Orientation.signs box30328_22_gram235_run32 0 0 0 5 (128174959840615) true = box30328_22_gram235_right := by decide +kernel

private def box30328_22_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram235_left.bind (run row30328Orientation.signs 11 0x72a053b7a172b370b250712031206072b052a0512150))).map Grid.toRows)
private def box30328_22_gram236_run0 : Option (Grid 12) := box30328_22_gram236_run0Rows.map Grid.ofRows
private theorem box30328_22_gram236_run0_eq : (box30328_22_gram235_left.bind (run row30328Orientation.signs 11 0x72a053b7a172b370b250712031206072b052a0512150)) = box30328_22_gram236_run0 := by decide +kernel

private theorem box30328_22_gram236_run : box30328_22_gram235_left.bind (run row30328Orientation.signs 11 0x72a053b7a172b370b250712031206072b052a0512150) = box30328_22_gram236_run0 :=
  box30328_22_gram236_run0_eq

private def box30328_22_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram236_run0 0 0 5 7 (-176700886271219) false).map Grid.toRows)
private def box30328_22_gram236_left : Option (Grid 12) := box30328_22_gram236_leftRows.map Grid.ofRows
private theorem box30328_22_gram236_left_eq : splitChild? row30328Orientation.signs box30328_22_gram236_run0 0 0 5 7 (-176700886271219) false = box30328_22_gram236_left := by decide +kernel

private def box30328_22_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram236_run0 0 0 5 7 (-176700886271219) true).map Grid.toRows)
private def box30328_22_gram236_right : Option (Grid 12) := box30328_22_gram236_rightRows.map Grid.ofRows
private theorem box30328_22_gram236_right_eq : splitChild? row30328Orientation.signs box30328_22_gram236_run0 0 0 5 7 (-176700886271219) true = box30328_22_gram236_right := by decide +kernel

private def box30328_22_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram236_left.bind (run row30328Orientation.signs 32 0x8653856253626352653263b882b665838653825365a26372a6b086a05320321063b88073a8538753a672a372a0726072317086508230321053b731b7a8b572b571a5ba75807387536572))).map Grid.toRows)
private def box30328_22_gram237_run0 : Option (Grid 12) := box30328_22_gram237_run0Rows.map Grid.ofRows
private theorem box30328_22_gram237_run0_eq : (box30328_22_gram236_left.bind (run row30328Orientation.signs 32 0x8653856253626352653263b882b665838653825365a26372a6b086a05320321063b88073a8538753a672a372a0726072317086508230321053b731b7a8b572b571a5ba75807387536572)) = box30328_22_gram237_run0 := by decide +kernel

private def box30328_22_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram237_run0.bind (run row30328Orientation.signs 5 0x86538562536263526532))).map Grid.toRows)
private def box30328_22_gram237_run32 : Option (Grid 12) := box30328_22_gram237_run32Rows.map Grid.ofRows
private theorem box30328_22_gram237_run32_eq : (box30328_22_gram237_run0.bind (run row30328Orientation.signs 5 0x86538562536263526532)) = box30328_22_gram237_run32 := by decide +kernel

private theorem box30328_22_gram237_run : box30328_22_gram236_left.bind (run row30328Orientation.signs 37 0x8653856253626352653263b882b665838653825365a26372a6b086a05320321063b88073a8538753a672a372a0726072317086508230321053b731b7a8b572b571a5ba75807387536572) = box30328_22_gram237_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x8653856253626352653263b882b665838653825365a26372a6b086a05320321063b88073a8538753a672a372a0726072317086508230321053b731b7a8b572b571a5ba75807387536572 box30328_22_gram237_run0_eq (box30328_22_gram237_run32_eq)

def box30328_22_gram237 : Tree 12 := .close 37 0x8653856253626352653263b882b665838653825365a26372a6b086a05320321063b88073a8538753a672a372a0726072317086508230321053b731b7a8b572b571a5ba75807387536572
private theorem box30328_22_gram237_checked : box30328_22_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram236_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram237_run (by decide +kernel)

private def box30328_22_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram236_right.bind (run row30328Orientation.signs 28 0x8562853265b082b665a365838253a372637286a08230532032108073a8538753a672a0726072317053107210a3b753b731b7a8b571a5ba75))).map Grid.toRows)
private def box30328_22_gram238_run0 : Option (Grid 12) := box30328_22_gram238_run0Rows.map Grid.ofRows
private theorem box30328_22_gram238_run0_eq : (box30328_22_gram236_right.bind (run row30328Orientation.signs 28 0x8562853265b082b665a365838253a372637286a08230532032108073a8538753a672a0726072317053107210a3b753b731b7a8b571a5ba75)) = box30328_22_gram238_run0 := by decide +kernel

private theorem box30328_22_gram238_run : box30328_22_gram236_right.bind (run row30328Orientation.signs 28 0x8562853265b082b665a365838253a372637286a08230532032108073a8538753a672a0726072317053107210a3b753b731b7a8b571a5ba75) = box30328_22_gram238_run0 :=
  box30328_22_gram238_run0_eq

def box30328_22_gram238 : Tree 12 := .close 28 0x8562853265b082b665a365838253a372637286a08230532032108073a8538753a672a0726072317053107210a3b753b731b7a8b571a5ba75
private theorem box30328_22_gram238_checked : box30328_22_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram236_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram238_run (by decide +kernel)

def box30328_22_gram236 : Tree 12 := .split 11 0x72a053b7a172b370b250712031206072b052a0512150 5 7 (-176700886271219) box30328_22_gram237 box30328_22_gram238
private theorem box30328_22_gram236_checked : box30328_22_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram235_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram236_run box30328_22_gram236_left_eq box30328_22_gram236_right_eq box30328_22_gram237_checked box30328_22_gram238_checked

private def box30328_22_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram235_right.bind (run row30328Orientation.signs 10 0x6370607271b072a0b3703120b052a051a1b02150))).map Grid.toRows)
private def box30328_22_gram239_run0 : Option (Grid 12) := box30328_22_gram239_run0Rows.map Grid.ofRows
private theorem box30328_22_gram239_run0_eq : (box30328_22_gram235_right.bind (run row30328Orientation.signs 10 0x6370607271b072a0b3703120b052a051a1b02150)) = box30328_22_gram239_run0 := by decide +kernel

private theorem box30328_22_gram239_run : box30328_22_gram235_right.bind (run row30328Orientation.signs 10 0x6370607271b072a0b3703120b052a051a1b02150) = box30328_22_gram239_run0 :=
  box30328_22_gram239_run0_eq

private def box30328_22_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram239_run0 0 0 5 7 (-176700886271219) false).map Grid.toRows)
private def box30328_22_gram239_left : Option (Grid 12) := box30328_22_gram239_leftRows.map Grid.ofRows
private theorem box30328_22_gram239_left_eq : splitChild? row30328Orientation.signs box30328_22_gram239_run0 0 0 5 7 (-176700886271219) false = box30328_22_gram239_left := by decide +kernel

private def box30328_22_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram239_run0 0 0 5 7 (-176700886271219) true).map Grid.toRows)
private def box30328_22_gram239_right : Option (Grid 12) := box30328_22_gram239_rightRows.map Grid.ofRows
private theorem box30328_22_gram239_right_eq : splitChild? row30328Orientation.signs box30328_22_gram239_run0 0 0 5 7 (-176700886271219) true = box30328_22_gram239_right := by decide +kernel

private def box30328_22_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram239_left.bind (run row30328Orientation.signs 23 0x7063605263b86583865363726532321063b886a031708073a8538753a672317232a0a3b753b7a8b5a0b571a5ba75))).map Grid.toRows)
private def box30328_22_gram240_run0 : Option (Grid 12) := box30328_22_gram240_run0Rows.map Grid.ofRows
private theorem box30328_22_gram240_run0_eq : (box30328_22_gram239_left.bind (run row30328Orientation.signs 23 0x7063605263b86583865363726532321063b886a031708073a8538753a672317232a0a3b753b7a8b5a0b571a5ba75)) = box30328_22_gram240_run0 := by decide +kernel

private theorem box30328_22_gram240_run : box30328_22_gram239_left.bind (run row30328Orientation.signs 23 0x7063605263b86583865363726532321063b886a031708073a8538753a672317232a0a3b753b7a8b5a0b571a5ba75) = box30328_22_gram240_run0 :=
  box30328_22_gram240_run0_eq

def box30328_22_gram240 : Tree 12 := .close 23 0x7063605263b86583865363726532321063b886a031708073a8538753a672317232a0a3b753b7a8b5a0b571a5ba75
private theorem box30328_22_gram240_checked : box30328_22_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram239_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram240_run (by decide +kernel)

private def box30328_22_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram239_right.bind (run row30328Orientation.signs 32 0x80656583807360735382637287626052653272a063b882b66583a2538253a372637286a082305310321063b886738073a8538753a67265723170a3b753b731b7a8b5a0b571a5ba75))).map Grid.toRows)
private def box30328_22_gram241_run0 : Option (Grid 12) := box30328_22_gram241_run0Rows.map Grid.ofRows
private theorem box30328_22_gram241_run0_eq : (box30328_22_gram239_right.bind (run row30328Orientation.signs 32 0x80656583807360735382637287626052653272a063b882b66583a2538253a372637286a082305310321063b886738073a8538753a67265723170a3b753b731b7a8b5a0b571a5ba75)) = box30328_22_gram241_run0 := by decide +kernel

private def box30328_22_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram241_run0.bind (run row30328Orientation.signs 4 0x8065658380736073))).map Grid.toRows)
private def box30328_22_gram241_run32 : Option (Grid 12) := box30328_22_gram241_run32Rows.map Grid.ofRows
private theorem box30328_22_gram241_run32_eq : (box30328_22_gram241_run0.bind (run row30328Orientation.signs 4 0x8065658380736073)) = box30328_22_gram241_run32 := by decide +kernel

private theorem box30328_22_gram241_run : box30328_22_gram239_right.bind (run row30328Orientation.signs 36 0x80656583807360735382637287626052653272a063b882b66583a2538253a372637286a082305310321063b886738073a8538753a67265723170a3b753b731b7a8b5a0b571a5ba75) = box30328_22_gram241_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x80656583807360735382637287626052653272a063b882b66583a2538253a372637286a082305310321063b886738073a8538753a67265723170a3b753b731b7a8b5a0b571a5ba75 box30328_22_gram241_run0_eq (box30328_22_gram241_run32_eq)

def box30328_22_gram241 : Tree 12 := .close 36 0x80656583807360735382637287626052653272a063b882b66583a2538253a372637286a082305310321063b886738073a8538753a67265723170a3b753b731b7a8b5a0b571a5ba75
private theorem box30328_22_gram241_checked : box30328_22_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram239_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram241_run (by decide +kernel)

def box30328_22_gram239 : Tree 12 := .split 10 0x6370607271b072a0b3703120b052a051a1b02150 5 7 (-176700886271219) box30328_22_gram240 box30328_22_gram241
private theorem box30328_22_gram239_checked : box30328_22_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram235_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram239_run box30328_22_gram239_left_eq box30328_22_gram239_right_eq box30328_22_gram240_checked box30328_22_gram241_checked

def box30328_22_gram235 : Tree 12 := .split 63 0xb073b370b073b052b3a0b2a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a071a5b073a372a072b052a051a1b0b3a0b2a072a0b073a372a072a051b3a072a03270a120b073a372a072b3a072a0a3726372a07232707230 0 5 (128174959840615) box30328_22_gram236 box30328_22_gram239
private theorem box30328_22_gram235_checked : box30328_22_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram229_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram235_run box30328_22_gram235_left_eq box30328_22_gram235_right_eq box30328_22_gram236_checked box30328_22_gram239_checked

def box30328_22_gram229 : Tree 12 := .split 8 0x72a0a0b5b0a5b052a051a1b5b2a5ba75 0 7 (105357406632722) box30328_22_gram230 box30328_22_gram235
private theorem box30328_22_gram229_checked : box30328_22_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram213_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram229_run box30328_22_gram229_left_eq box30328_22_gram229_right_eq box30328_22_gram230_checked box30328_22_gram235_checked

def box30328_22_gram213 : Tree 12 := .split 1 0x2150 5 7 (-187146056203559) box30328_22_gram214 box30328_22_gram229
theorem box30328_22_gram213_checked : box30328_22_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram212_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram213_run box30328_22_gram213_left_eq box30328_22_gram213_right_eq box30328_22_gram214_checked box30328_22_gram229_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

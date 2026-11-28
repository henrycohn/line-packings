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
private def box30328_22_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram34_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_22_gram44_run0 : Option (Grid 12) := box30328_22_gram44_run0Rows.map Grid.ofRows
private theorem box30328_22_gram44_run0_eq : (box30328_22_gram34_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_22_gram44_run0 := by decide +kernel

private theorem box30328_22_gram44_run : box30328_22_gram34_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_22_gram44_run0 :=
  box30328_22_gram44_run0_eq

private def box30328_22_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram44_run0 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram44_left : Option (Grid 12) := box30328_22_gram44_leftRows.map Grid.ofRows
private theorem box30328_22_gram44_left_eq : splitChild? row30328Orientation.signs box30328_22_gram44_run0 0 0 5 7 (-187146056203559) false = box30328_22_gram44_left := by decide +kernel

private def box30328_22_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram44_run0 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram44_right : Option (Grid 12) := box30328_22_gram44_rightRows.map Grid.ofRows
private theorem box30328_22_gram44_right_eq : splitChild? row30328Orientation.signs box30328_22_gram44_run0 0 0 5 7 (-187146056203559) true = box30328_22_gram44_right := by decide +kernel

private def box30328_22_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram44_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram45_run0 : Option (Grid 12) := box30328_22_gram45_run0Rows.map Grid.ofRows
private theorem box30328_22_gram45_run0_eq : (box30328_22_gram44_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75)) = box30328_22_gram45_run0 := by decide +kernel

private theorem box30328_22_gram45_run : box30328_22_gram44_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75) = box30328_22_gram45_run0 :=
  box30328_22_gram45_run0_eq

private def box30328_22_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram45_run0 0 0 0 5 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram45_left : Option (Grid 12) := box30328_22_gram45_leftRows.map Grid.ofRows
private theorem box30328_22_gram45_left_eq : splitChild? row30328Orientation.signs box30328_22_gram45_run0 0 0 0 5 (105357406632722) false = box30328_22_gram45_left := by decide +kernel

private def box30328_22_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram45_run0 0 0 0 5 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram45_right : Option (Grid 12) := box30328_22_gram45_rightRows.map Grid.ofRows
private theorem box30328_22_gram45_right_eq : splitChild? row30328Orientation.signs box30328_22_gram45_run0 0 0 0 5 (105357406632722) true = box30328_22_gram45_right := by decide +kernel

private def box30328_22_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram45_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150))).map Grid.toRows)
private def box30328_22_gram46_run0 : Option (Grid 12) := box30328_22_gram46_run0Rows.map Grid.ofRows
private theorem box30328_22_gram46_run0_eq : (box30328_22_gram45_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150)) = box30328_22_gram46_run0 := by decide +kernel

private theorem box30328_22_gram46_run : box30328_22_gram45_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150) = box30328_22_gram46_run0 :=
  box30328_22_gram46_run0_eq

private def box30328_22_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram46_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram46_left : Option (Grid 12) := box30328_22_gram46_leftRows.map Grid.ofRows
private theorem box30328_22_gram46_left_eq : splitChild? row30328Orientation.signs box30328_22_gram46_run0 0 0 0 7 (105357406632722) false = box30328_22_gram46_left := by decide +kernel

private def box30328_22_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram46_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram46_right : Option (Grid 12) := box30328_22_gram46_rightRows.map Grid.ofRows
private theorem box30328_22_gram46_right_eq : splitChild? row30328Orientation.signs box30328_22_gram46_run0 0 0 0 7 (105357406632722) true = box30328_22_gram46_right := by decide +kernel

private def box30328_22_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram46_left.bind (run row30328Orientation.signs 30 0x632043b8a853a372605265b0b370b2505320321053b731b7b073b3a0a372a0726072b052b271a0513120721071a5b073b3a2a372a172327071207210))).map Grid.toRows)
private def box30328_22_gram47_run0 : Option (Grid 12) := box30328_22_gram47_run0Rows.map Grid.ofRows
private theorem box30328_22_gram47_run0_eq : (box30328_22_gram46_left.bind (run row30328Orientation.signs 30 0x632043b8a853a372605265b0b370b2505320321053b731b7b073b3a0a372a0726072b052b271a0513120721071a5b073b3a2a372a172327071207210)) = box30328_22_gram47_run0 := by decide +kernel

private theorem box30328_22_gram47_run : box30328_22_gram46_left.bind (run row30328Orientation.signs 30 0x632043b8a853a372605265b0b370b2505320321053b731b7b073b3a0a372a0726072b052b271a0513120721071a5b073b3a2a372a172327071207210) = box30328_22_gram47_run0 :=
  box30328_22_gram47_run0_eq

private def box30328_22_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram47_run0 0 0 5 7 (-197591226135900) false).map Grid.toRows)
private def box30328_22_gram47_left : Option (Grid 12) := box30328_22_gram47_leftRows.map Grid.ofRows
private theorem box30328_22_gram47_left_eq : splitChild? row30328Orientation.signs box30328_22_gram47_run0 0 0 5 7 (-197591226135900) false = box30328_22_gram47_left := by decide +kernel

private def box30328_22_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram47_run0 0 0 5 7 (-197591226135900) true).map Grid.toRows)
private def box30328_22_gram47_right : Option (Grid 12) := box30328_22_gram47_rightRows.map Grid.ofRows
private theorem box30328_22_gram47_right_eq : splitChild? row30328Orientation.signs box30328_22_gram47_run0 0 0 5 7 (-197591226135900) true = box30328_22_gram47_right := by decide +kernel

private def box30328_22_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram47_left.bind (run row30328Orientation.signs 32 0x6431612064a9638565836073865343a2a482538243826072a832a632763285326532a43242714231713063b843b882767483a8538653a2538253a37263728732653253203120b410321063b882b68653657263724031315053203120321086ba53b731b772b571a5ba75))).map Grid.toRows)
private def box30328_22_gram48_run0 : Option (Grid 12) := box30328_22_gram48_run0Rows.map Grid.ofRows
private theorem box30328_22_gram48_run0_eq : (box30328_22_gram47_left.bind (run row30328Orientation.signs 32 0x6431612064a9638565836073865343a2a482538243826072a832a632763285326532a43242714231713063b843b882767483a8538653a2538253a37263728732653253203120b410321063b882b68653657263724031315053203120321086ba53b731b772b571a5ba75)) = box30328_22_gram48_run0 := by decide +kernel

private def box30328_22_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram48_run0.bind (run row30328Orientation.signs 21 0x6431612064a9638565836073865343a2a482538243826072a832a632763285326532a432427142317130))).map Grid.toRows)
private def box30328_22_gram48_run32 : Option (Grid 12) := box30328_22_gram48_run32Rows.map Grid.ofRows
private theorem box30328_22_gram48_run32_eq : (box30328_22_gram48_run0.bind (run row30328Orientation.signs 21 0x6431612064a9638565836073865343a2a482538243826072a832a632763285326532a432427142317130)) = box30328_22_gram48_run32 := by decide +kernel

private theorem box30328_22_gram48_run : box30328_22_gram47_left.bind (run row30328Orientation.signs 53 0x6431612064a9638565836073865343a2a482538243826072a832a632763285326532a43242714231713063b843b882767483a8538653a2538253a37263728732653253203120b410321063b882b68653657263724031315053203120321086ba53b731b772b571a5ba75) = box30328_22_gram48_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x6431612064a9638565836073865343a2a482538243826072a832a632763285326532a43242714231713063b843b882767483a8538653a2538253a37263728732653253203120b410321063b882b68653657263724031315053203120321086ba53b731b772b571a5ba75 box30328_22_gram48_run0_eq (box30328_22_gram48_run32_eq)

def box30328_22_gram48 : Tree 12 := .close 53 0x6431612064a9638565836073865343a2a482538243826072a832a632763285326532a43242714231713063b843b882767483a8538653a2538253a37263728732653253203120b410321063b882b68653657263724031315053203120321086ba53b731b772b571a5ba75
private theorem box30328_22_gram48_checked : box30328_22_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram47_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram48_run (by decide +kernel)

private def box30328_22_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram47_right.bind (run row30328Orientation.signs 24 0x327676b572b56385b265658385636372763265325320321063b886536372315053107210321086ba53b731b772b571a5))).map Grid.toRows)
private def box30328_22_gram49_run0 : Option (Grid 12) := box30328_22_gram49_run0Rows.map Grid.ofRows
private theorem box30328_22_gram49_run0_eq : (box30328_22_gram47_right.bind (run row30328Orientation.signs 24 0x327676b572b56385b265658385636372763265325320321063b886536372315053107210321086ba53b731b772b571a5)) = box30328_22_gram49_run0 := by decide +kernel

private theorem box30328_22_gram49_run : box30328_22_gram47_right.bind (run row30328Orientation.signs 24 0x327676b572b56385b265658385636372763265325320321063b886536372315053107210321086ba53b731b772b571a5) = box30328_22_gram49_run0 :=
  box30328_22_gram49_run0_eq

def box30328_22_gram49 : Tree 12 := .close 24 0x327676b572b56385b265658385636372763265325320321063b886536372315053107210321086ba53b731b772b571a5
private theorem box30328_22_gram49_checked : box30328_22_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram47_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram49_run (by decide +kernel)

def box30328_22_gram47 : Tree 12 := .split 30 0x632043b8a853a372605265b0b370b2505320321053b731b7b073b3a0a372a0726072b052b271a0513120721071a5b073b3a2a372a172327071207210 5 7 (-197591226135900) box30328_22_gram48 box30328_22_gram49
private theorem box30328_22_gram47_checked : box30328_22_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram46_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram47_run box30328_22_gram47_left_eq box30328_22_gram47_right_eq box30328_22_gram48_checked box30328_22_gram49_checked

private def box30328_22_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram46_right.bind (run row30328Orientation.signs 32 0x7063605263b8658386536372763265325320321063b8865363708650315072b531a5a372637260726352605265b05320b210321053b731b772b571a5b0736072b3a0b250a12071203120b210b0738073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_22_gram50_run0 : Option (Grid 12) := box30328_22_gram50_run0Rows.map Grid.ofRows
private theorem box30328_22_gram50_run0_eq : (box30328_22_gram46_right.bind (run row30328Orientation.signs 32 0x7063605263b8658386536372763265325320321063b8865363708650315072b531a5a372637260726352605265b05320b210321053b731b772b571a5b0736072b3a0b250a12071203120b210b0738073b3a2a372a07232707230)) = box30328_22_gram50_run0 := by decide +kernel

private def box30328_22_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram50_run0.bind (run row30328Orientation.signs 13 0x7063605263b8658386536372763265325320321063b886536370))).map Grid.toRows)
private def box30328_22_gram50_run32 : Option (Grid 12) := box30328_22_gram50_run32Rows.map Grid.ofRows
private theorem box30328_22_gram50_run32_eq : (box30328_22_gram50_run0.bind (run row30328Orientation.signs 13 0x7063605263b8658386536372763265325320321063b886536370)) = box30328_22_gram50_run32 := by decide +kernel

private theorem box30328_22_gram50_run : box30328_22_gram46_right.bind (run row30328Orientation.signs 45 0x7063605263b8658386536372763265325320321063b8865363708650315072b531a5a372637260726352605265b05320b210321053b731b772b571a5b0736072b3a0b250a12071203120b210b0738073b3a2a372a07232707230) = box30328_22_gram50_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x7063605263b8658386536372763265325320321063b8865363708650315072b531a5a372637260726352605265b05320b210321053b731b772b571a5b0736072b3a0b250a12071203120b210b0738073b3a2a372a07232707230 box30328_22_gram50_run0_eq (box30328_22_gram50_run32_eq)

def box30328_22_gram50 : Tree 12 := .close 45 0x7063605263b8658386536372763265325320321063b8865363708650315072b531a5a372637260726352605265b05320b210321053b731b772b571a5b0736072b3a0b250a12071203120b210b0738073b3a2a372a07232707230
private theorem box30328_22_gram50_checked : box30328_22_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram46_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram50_run (by decide +kernel)

def box30328_22_gram46 : Tree 12 := .split 4 0xb0524251a0512150 0 7 (105357406632722) box30328_22_gram47 box30328_22_gram50
private theorem box30328_22_gram46_checked : box30328_22_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram45_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram46_run box30328_22_gram46_left_eq box30328_22_gram46_right_eq box30328_22_gram47_checked box30328_22_gram50_checked

private def box30328_22_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram45_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_22_gram51_run0 : Option (Grid 12) := box30328_22_gram51_run0Rows.map Grid.ofRows
private theorem box30328_22_gram51_run0_eq : (box30328_22_gram45_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_22_gram51_run0 := by decide +kernel

private theorem box30328_22_gram51_run : box30328_22_gram45_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_22_gram51_run0 :=
  box30328_22_gram51_run0_eq

private def box30328_22_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram51_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram51_left : Option (Grid 12) := box30328_22_gram51_leftRows.map Grid.ofRows
private theorem box30328_22_gram51_left_eq : splitChild? row30328Orientation.signs box30328_22_gram51_run0 0 0 0 7 (105357406632722) false = box30328_22_gram51_left := by decide +kernel

private def box30328_22_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram51_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram51_right : Option (Grid 12) := box30328_22_gram51_rightRows.map Grid.ofRows
private theorem box30328_22_gram51_right_eq : splitChild? row30328Orientation.signs box30328_22_gram51_run0 0 0 0 7 (105357406632722) true = box30328_22_gram51_right := by decide +kernel

private def box30328_22_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram51_left.bind (run row30328Orientation.signs 30 0x65b06072b370b250a15043b872b5b073b370b250b073b052b3a0a370b210b073a072b052b271a051b3a07210b3a771a5a372a172a072327072507120))).map Grid.toRows)
private def box30328_22_gram52_run0 : Option (Grid 12) := box30328_22_gram52_run0Rows.map Grid.ofRows
private theorem box30328_22_gram52_run0_eq : (box30328_22_gram51_left.bind (run row30328Orientation.signs 30 0x65b06072b370b250a15043b872b5b073b370b250b073b052b3a0a370b210b073a072b052b271a051b3a07210b3a771a5a372a172a072327072507120)) = box30328_22_gram52_run0 := by decide +kernel

private theorem box30328_22_gram52_run : box30328_22_gram51_left.bind (run row30328Orientation.signs 30 0x65b06072b370b250a15043b872b5b073b370b250b073b052b3a0a370b210b073a072b052b271a051b3a07210b3a771a5a372a172a072327072507120) = box30328_22_gram52_run0 :=
  box30328_22_gram52_run0_eq

private def box30328_22_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram52_run0 0 0 5 7 (-197591226135900) false).map Grid.toRows)
private def box30328_22_gram52_left : Option (Grid 12) := box30328_22_gram52_leftRows.map Grid.ofRows
private theorem box30328_22_gram52_left_eq : splitChild? row30328Orientation.signs box30328_22_gram52_run0 0 0 5 7 (-197591226135900) false = box30328_22_gram52_left := by decide +kernel

private def box30328_22_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram52_run0 0 0 5 7 (-197591226135900) true).map Grid.toRows)
private def box30328_22_gram52_right : Option (Grid 12) := box30328_22_gram52_rightRows.map Grid.ofRows
private theorem box30328_22_gram52_right_eq : splitChild? row30328Orientation.signs box30328_22_gram52_run0 0 0 5 7 (-197591226135900) true = box30328_22_gram52_right := by decide +kernel

private def box30328_22_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram52_left.bind (run row30328Orientation.signs 32 0x63b882767685876574838073867280523170825087306520827631768765807360738052825087306520612063b8658782768765807360738653805263708730652063b882b6876580736073865380526370652063b882b6876560738653825363706520321063b882b63176607386536370652063b8607386536370652063b86073865365326370321063b831a560738653637063b871a58653a3726372605265b063708650a150321080738753657263726172a072607274b153b731b772b571a5))).map Grid.toRows)
private def box30328_22_gram53_run0 : Option (Grid 12) := box30328_22_gram53_run0Rows.map Grid.ofRows
private theorem box30328_22_gram53_run0_eq : (box30328_22_gram52_left.bind (run row30328Orientation.signs 32 0x63b882767685876574838073867280523170825087306520827631768765807360738052825087306520612063b8658782768765807360738653805263708730652063b882b6876580736073865380526370652063b882b6876560738653825363706520321063b882b63176607386536370652063b8607386536370652063b86073865365326370321063b831a560738653637063b871a58653a3726372605265b063708650a150321080738753657263726172a072607274b153b731b772b571a5)) = box30328_22_gram53_run0 := by decide +kernel

private def box30328_22_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram53_run0.bind (run row30328Orientation.signs 32 0x63b882767685876574838073867280523170825087306520827631768765807360738052825087306520612063b8658782768765807360738653805263708730652063b882b6876580736073865380526370652063b882b6876560738653825363706520321063b882b63176607386536370652063b8607386536370652063b86073))).map Grid.toRows)
private def box30328_22_gram53_run32 : Option (Grid 12) := box30328_22_gram53_run32Rows.map Grid.ofRows
private theorem box30328_22_gram53_run32_eq : (box30328_22_gram53_run0.bind (run row30328Orientation.signs 32 0x63b882767685876574838073867280523170825087306520827631768765807360738052825087306520612063b8658782768765807360738653805263708730652063b882b6876580736073865380526370652063b882b6876560738653825363706520321063b882b63176607386536370652063b8607386536370652063b86073)) = box30328_22_gram53_run32 := by decide +kernel

private def box30328_22_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram53_run32.bind (run row30328Orientation.signs 32 0x63b882767685876574838073867280523170825087306520827631768765807360738052825087306520612063b86587827687658073607386538052637087306520))).map Grid.toRows)
private def box30328_22_gram53_run64 : Option (Grid 12) := box30328_22_gram53_run64Rows.map Grid.ofRows
private theorem box30328_22_gram53_run64_eq : (box30328_22_gram53_run32.bind (run row30328Orientation.signs 32 0x63b882767685876574838073867280523170825087306520827631768765807360738052825087306520612063b86587827687658073607386538052637087306520)) = box30328_22_gram53_run64 := by decide +kernel

private def box30328_22_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram53_run64.bind (run row30328Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30328_22_gram53_run96 : Option (Grid 12) := box30328_22_gram53_run96Rows.map Grid.ofRows
private theorem box30328_22_gram53_run96_eq : (box30328_22_gram53_run64.bind (run row30328Orientation.signs 1 0x63b8)) = box30328_22_gram53_run96 := by decide +kernel

private theorem box30328_22_gram53_run : box30328_22_gram52_left.bind (run row30328Orientation.signs 97 0x63b882767685876574838073867280523170825087306520827631768765807360738052825087306520612063b8658782768765807360738653805263708730652063b882b6876580736073865380526370652063b882b6876560738653825363706520321063b882b63176607386536370652063b8607386536370652063b86073865365326370321063b831a560738653637063b871a58653a3726372605265b063708650a150321080738753657263726172a072607274b153b731b772b571a5) = box30328_22_gram53_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x63b882767685876574838073867280523170825087306520827631768765807360738052825087306520612063b8658782768765807360738653805263708730652063b882b6876580736073865380526370652063b882b6876560738653825363706520321063b882b63176607386536370652063b8607386536370652063b86073865365326370321063b831a560738653637063b871a58653a3726372605265b063708650a150321080738753657263726172a072607274b153b731b772b571a5 box30328_22_gram53_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x63b882767685876574838073867280523170825087306520827631768765807360738052825087306520612063b8658782768765807360738653805263708730652063b882b6876580736073865380526370652063b882b6876560738653825363706520321063b882b63176607386536370652063b8607386536370652063b86073 box30328_22_gram53_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x63b882767685876574838073867280523170825087306520827631768765807360738052825087306520612063b86587827687658073607386538052637087306520 box30328_22_gram53_run64_eq (box30328_22_gram53_run96_eq)))

private def box30328_22_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram53_run96 0 0 0 5 (111061794934695) false).map Grid.toRows)
private def box30328_22_gram53_left : Option (Grid 12) := box30328_22_gram53_leftRows.map Grid.ofRows
private theorem box30328_22_gram53_left_eq : splitChild? row30328Orientation.signs box30328_22_gram53_run96 0 0 0 5 (111061794934695) false = box30328_22_gram53_left := by decide +kernel

private def box30328_22_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram53_run96 0 0 0 5 (111061794934695) true).map Grid.toRows)
private def box30328_22_gram53_right : Option (Grid 12) := box30328_22_gram53_rightRows.map Grid.ofRows
private theorem box30328_22_gram53_right_eq : splitChild? row30328Orientation.signs box30328_22_gram53_run96 0 0 0 5 (111061794934695) true = box30328_22_gram53_right := by decide +kernel

private def box30328_22_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram53_left.bind (run row30328Orientation.signs 21 0xa28442a34283a853a25343a2a48253824382a872a3728532a432427142517480a8502150873071303210))).map Grid.toRows)
private def box30328_22_gram54_run0 : Option (Grid 12) := box30328_22_gram54_run0Rows.map Grid.ofRows
private theorem box30328_22_gram54_run0_eq : (box30328_22_gram53_left.bind (run row30328Orientation.signs 21 0xa28442a34283a853a25343a2a48253824382a872a3728532a432427142517480a8502150873071303210)) = box30328_22_gram54_run0 := by decide +kernel

private theorem box30328_22_gram54_run : box30328_22_gram53_left.bind (run row30328Orientation.signs 21 0xa28442a34283a853a25343a2a48253824382a872a3728532a432427142517480a8502150873071303210) = box30328_22_gram54_run0 :=
  box30328_22_gram54_run0_eq

def box30328_22_gram54 : Tree 12 := .close 21 0xa28442a34283a853a25343a2a48253824382a872a3728532a432427142517480a8502150873071303210
private theorem box30328_22_gram54_checked : box30328_22_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram53_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram54_run (by decide +kernel)

private def box30328_22_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram53_right.bind (run row30328Orientation.signs 7 0x8073876280527632825085203210))).map Grid.toRows)
private def box30328_22_gram55_run0 : Option (Grid 12) := box30328_22_gram55_run0Rows.map Grid.ofRows
private theorem box30328_22_gram55_run0_eq : (box30328_22_gram53_right.bind (run row30328Orientation.signs 7 0x8073876280527632825085203210)) = box30328_22_gram55_run0 := by decide +kernel

private theorem box30328_22_gram55_run : box30328_22_gram53_right.bind (run row30328Orientation.signs 7 0x8073876280527632825085203210) = box30328_22_gram55_run0 :=
  box30328_22_gram55_run0_eq

def box30328_22_gram55 : Tree 12 := .close 7 0x8073876280527632825085203210
private theorem box30328_22_gram55_checked : box30328_22_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram53_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram55_run (by decide +kernel)

def box30328_22_gram53 : Tree 12 := .split 97 0x63b882767685876574838073867280523170825087306520827631768765807360738052825087306520612063b8658782768765807360738653805263708730652063b882b6876580736073865380526370652063b882b6876560738653825363706520321063b882b63176607386536370652063b8607386536370652063b86073865365326370321063b831a560738653637063b871a58653a3726372605265b063708650a150321080738753657263726172a072607274b153b731b772b571a5 0 5 (111061794934695) box30328_22_gram54 box30328_22_gram55
private theorem box30328_22_gram53_checked : box30328_22_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram52_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram53_run box30328_22_gram53_left_eq box30328_22_gram53_right_eq box30328_22_gram54_checked box30328_22_gram55_checked

private def box30328_22_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram52_right.bind (run row30328Orientation.signs 30 0x80656583807385638762635260527632653263b8658386538253637265b082305320321086baa853a372607231707210321053b731b772b571a5ba75))).map Grid.toRows)
private def box30328_22_gram56_run0 : Option (Grid 12) := box30328_22_gram56_run0Rows.map Grid.ofRows
private theorem box30328_22_gram56_run0_eq : (box30328_22_gram52_right.bind (run row30328Orientation.signs 30 0x80656583807385638762635260527632653263b8658386538253637265b082305320321086baa853a372607231707210321053b731b772b571a5ba75)) = box30328_22_gram56_run0 := by decide +kernel

private theorem box30328_22_gram56_run : box30328_22_gram52_right.bind (run row30328Orientation.signs 30 0x80656583807385638762635260527632653263b8658386538253637265b082305320321086baa853a372607231707210321053b731b772b571a5ba75) = box30328_22_gram56_run0 :=
  box30328_22_gram56_run0_eq

def box30328_22_gram56 : Tree 12 := .close 30 0x80656583807385638762635260527632653263b8658386538253637265b082305320321086baa853a372607231707210321053b731b772b571a5ba75
private theorem box30328_22_gram56_checked : box30328_22_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram52_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram56_run (by decide +kernel)

def box30328_22_gram52 : Tree 12 := .split 30 0x65b06072b370b250a15043b872b5b073b370b250b073b052b3a0a370b210b073a072b052b271a051b3a07210b3a771a5a372a172a072327072507120 5 7 (-197591226135900) box30328_22_gram53 box30328_22_gram56
private theorem box30328_22_gram52_checked : box30328_22_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram51_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram52_run box30328_22_gram52_left_eq box30328_22_gram52_right_eq box30328_22_gram53_checked box30328_22_gram56_checked

private def box30328_22_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram51_right.bind (run row30328Orientation.signs 32 0x852082768073805287328276876586538253873232a0652082b6827660738653a372873232a0873063b882b680b68653a37265b032a0637063b8a07260726052865053b772b565b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_22_gram57_run0 : Option (Grid 12) := box30328_22_gram57_run0Rows.map Grid.ofRows
private theorem box30328_22_gram57_run0_eq : (box30328_22_gram51_right.bind (run row30328Orientation.signs 32 0x852082768073805287328276876586538253873232a0652082b6827660738653a372873232a0873063b882b680b68653a37265b032a0637063b8a07260726052865053b772b565b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a3726372a0726072327072507230)) = box30328_22_gram57_run0 := by decide +kernel

private def box30328_22_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram57_run0.bind (run row30328Orientation.signs 23 0x852082768073805287328276876586538253873232a0652082b6827660738653a372873232a0873063b882b680b6))).map Grid.toRows)
private def box30328_22_gram57_run32 : Option (Grid 12) := box30328_22_gram57_run32Rows.map Grid.ofRows
private theorem box30328_22_gram57_run32_eq : (box30328_22_gram57_run0.bind (run row30328Orientation.signs 23 0x852082768073805287328276876586538253873232a0652082b6827660738653a372873232a0873063b882b680b6)) = box30328_22_gram57_run32 := by decide +kernel

private theorem box30328_22_gram57_run : box30328_22_gram51_right.bind (run row30328Orientation.signs 55 0x852082768073805287328276876586538253873232a0652082b6827660738653a372873232a0873063b882b680b68653a37265b032a0637063b8a07260726052865053b772b565b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a3726372a0726072327072507230) = box30328_22_gram57_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x852082768073805287328276876586538253873232a0652082b6827660738653a372873232a0873063b882b680b68653a37265b032a0637063b8a07260726052865053b772b565b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a3726372a0726072327072507230 box30328_22_gram57_run0_eq (box30328_22_gram57_run32_eq)

def box30328_22_gram57 : Tree 12 := .close 55 0x852082768073805287328276876586538253873232a0652082b6827660738653a372873232a0873063b882b680b68653a37265b032a0637063b8a07260726052865053b772b565b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a3726372a0726072327072507230
private theorem box30328_22_gram57_checked : box30328_22_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram51_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram57_run (by decide +kernel)

def box30328_22_gram51 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (105357406632722) box30328_22_gram52 box30328_22_gram57
private theorem box30328_22_gram51_checked : box30328_22_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram45_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram51_run box30328_22_gram51_left_eq box30328_22_gram51_right_eq box30328_22_gram52_checked box30328_22_gram57_checked

def box30328_22_gram45 : Tree 12 := .split 6 0x71a5a8b572b5a1b5b2a5ba75 0 5 (105357406632722) box30328_22_gram46 box30328_22_gram51
private theorem box30328_22_gram45_checked : box30328_22_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram44_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram45_run box30328_22_gram45_left_eq box30328_22_gram45_right_eq box30328_22_gram46_checked box30328_22_gram51_checked

private def box30328_22_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram44_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram58_run0 : Option (Grid 12) := box30328_22_gram58_run0Rows.map Grid.ofRows
private theorem box30328_22_gram58_run0_eq : (box30328_22_gram44_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_22_gram58_run0 := by decide +kernel

private theorem box30328_22_gram58_run : box30328_22_gram44_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_22_gram58_run0 :=
  box30328_22_gram58_run0_eq

private def box30328_22_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram58_run0 0 0 0 5 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram58_left : Option (Grid 12) := box30328_22_gram58_leftRows.map Grid.ofRows
private theorem box30328_22_gram58_left_eq : splitChild? row30328Orientation.signs box30328_22_gram58_run0 0 0 0 5 (105357406632722) false = box30328_22_gram58_left := by decide +kernel

private def box30328_22_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram58_run0 0 0 0 5 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram58_right : Option (Grid 12) := box30328_22_gram58_rightRows.map Grid.ofRows
private theorem box30328_22_gram58_right_eq : splitChild? row30328Orientation.signs box30328_22_gram58_run0 0 0 0 5 (105357406632722) true = box30328_22_gram58_right := by decide +kernel

private def box30328_22_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram58_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_22_gram59_run0 : Option (Grid 12) := box30328_22_gram59_run0Rows.map Grid.ofRows
private theorem box30328_22_gram59_run0_eq : (box30328_22_gram58_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_22_gram59_run0 := by decide +kernel

private theorem box30328_22_gram59_run : box30328_22_gram58_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_22_gram59_run0 :=
  box30328_22_gram59_run0_eq

private def box30328_22_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram59_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram59_left : Option (Grid 12) := box30328_22_gram59_leftRows.map Grid.ofRows
private theorem box30328_22_gram59_left_eq : splitChild? row30328Orientation.signs box30328_22_gram59_run0 0 0 0 7 (105357406632722) false = box30328_22_gram59_left := by decide +kernel

private def box30328_22_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram59_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram59_right : Option (Grid 12) := box30328_22_gram59_rightRows.map Grid.ofRows
private theorem box30328_22_gram59_right_eq : splitChild? row30328Orientation.signs box30328_22_gram59_run0 0 0 0 7 (105357406632722) true = box30328_22_gram59_right := by decide +kernel

private def box30328_22_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram59_left.bind (run row30328Orientation.signs 11 0x50b770b5b075b073b3a2a372b052b271327071207210))).map Grid.toRows)
private def box30328_22_gram60_run0 : Option (Grid 12) := box30328_22_gram60_run0Rows.map Grid.ofRows
private theorem box30328_22_gram60_run0_eq : (box30328_22_gram59_left.bind (run row30328Orientation.signs 11 0x50b770b5b075b073b3a2a372b052b271327071207210)) = box30328_22_gram60_run0 := by decide +kernel

private theorem box30328_22_gram60_run : box30328_22_gram59_left.bind (run row30328Orientation.signs 11 0x50b770b5b075b073b3a2a372b052b271327071207210) = box30328_22_gram60_run0 :=
  box30328_22_gram60_run0_eq

def box30328_22_gram60 : Tree 12 := .close 11 0x50b770b5b075b073b3a2a372b052b271327071207210
private theorem box30328_22_gram60_checked : box30328_22_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram59_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram60_run (by decide +kernel)

private def box30328_22_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram59_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583b27386536372725165b0537071507130532031207210321053b7b073b3703170b31031b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a0723270723071207210))).map Grid.toRows)
private def box30328_22_gram61_run0 : Option (Grid 12) := box30328_22_gram61_run0Rows.map Grid.ofRows
private theorem box30328_22_gram61_run0_eq : (box30328_22_gram59_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583b27386536372725165b0537071507130532031207210321053b7b073b3703170b31031b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a0723270723071207210)) = box30328_22_gram61_run0 := by decide +kernel

private def box30328_22_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram61_run0.bind (run row30328Orientation.signs 12 0x327676b572b56385b2656583b27386536372725165b05370))).map Grid.toRows)
private def box30328_22_gram61_run32 : Option (Grid 12) := box30328_22_gram61_run32Rows.map Grid.ofRows
private theorem box30328_22_gram61_run32_eq : (box30328_22_gram61_run0.bind (run row30328Orientation.signs 12 0x327676b572b56385b2656583b27386536372725165b05370)) = box30328_22_gram61_run32 := by decide +kernel

private theorem box30328_22_gram61_run : box30328_22_gram59_right.bind (run row30328Orientation.signs 44 0x327676b572b56385b2656583b27386536372725165b0537071507130532031207210321053b7b073b3703170b31031b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a0723270723071207210) = box30328_22_gram61_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x327676b572b56385b2656583b27386536372725165b0537071507130532031207210321053b7b073b3703170b31031b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a0723270723071207210 box30328_22_gram61_run0_eq (box30328_22_gram61_run32_eq)

def box30328_22_gram61 : Tree 12 := .close 44 0x327676b572b56385b2656583b27386536372725165b0537071507130532031207210321053b7b073b3703170b31031b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a0723270723071207210
private theorem box30328_22_gram61_checked : box30328_22_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram59_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram61_run (by decide +kernel)

def box30328_22_gram59 : Tree 12 := .split 3 0xb052a0512150 0 7 (105357406632722) box30328_22_gram60 box30328_22_gram61
private theorem box30328_22_gram59_checked : box30328_22_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram58_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram59_run box30328_22_gram59_left_eq box30328_22_gram59_right_eq box30328_22_gram60_checked box30328_22_gram61_checked

private def box30328_22_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram58_right.bind (run row30328Orientation.signs 5 0x31207210b052a0512150))).map Grid.toRows)
private def box30328_22_gram62_run0 : Option (Grid 12) := box30328_22_gram62_run0Rows.map Grid.ofRows
private theorem box30328_22_gram62_run0_eq : (box30328_22_gram58_right.bind (run row30328Orientation.signs 5 0x31207210b052a0512150)) = box30328_22_gram62_run0 := by decide +kernel

private theorem box30328_22_gram62_run : box30328_22_gram58_right.bind (run row30328Orientation.signs 5 0x31207210b052a0512150) = box30328_22_gram62_run0 :=
  box30328_22_gram62_run0_eq

private def box30328_22_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram62_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram62_left : Option (Grid 12) := box30328_22_gram62_leftRows.map Grid.ofRows
private theorem box30328_22_gram62_left_eq : splitChild? row30328Orientation.signs box30328_22_gram62_run0 0 0 0 7 (105357406632722) false = box30328_22_gram62_left := by decide +kernel

private def box30328_22_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram62_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram62_right : Option (Grid 12) := box30328_22_gram62_rightRows.map Grid.ofRows
private theorem box30328_22_gram62_right_eq : splitChild? row30328Orientation.signs box30328_22_gram62_run0 0 0 0 7 (105357406632722) true = box30328_22_gram62_right := by decide +kernel

private def box30328_22_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram62_left.bind (run row30328Orientation.signs 32 0x207676b572b56085b265768365838673857380738753876265b0865063b882b687a380a3658386738073a8538253a3726372b0718230713053203210a8b753b7876565b0b3703170657231726072b271b071a051b3a0721072b571a5b073b3a2a372a172a072b052b271327071207210))).map Grid.toRows)
private def box30328_22_gram63_run0 : Option (Grid 12) := box30328_22_gram63_run0Rows.map Grid.ofRows
private theorem box30328_22_gram63_run0_eq : (box30328_22_gram62_left.bind (run row30328Orientation.signs 32 0x207676b572b56085b265768365838673857380738753876265b0865063b882b687a380a3658386738073a8538253a3726372b0718230713053203210a8b753b7876565b0b3703170657231726072b271b071a051b3a0721072b571a5b073b3a2a372a172a072b052b271327071207210)) = box30328_22_gram63_run0 := by decide +kernel

private def box30328_22_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram63_run0.bind (run row30328Orientation.signs 24 0x207676b572b56085b265768365838673857380738753876265b0865063b882b687a380a3658386738073a8538253a372))).map Grid.toRows)
private def box30328_22_gram63_run32 : Option (Grid 12) := box30328_22_gram63_run32Rows.map Grid.ofRows
private theorem box30328_22_gram63_run32_eq : (box30328_22_gram63_run0.bind (run row30328Orientation.signs 24 0x207676b572b56085b265768365838673857380738753876265b0865063b882b687a380a3658386738073a8538253a372)) = box30328_22_gram63_run32 := by decide +kernel

private theorem box30328_22_gram63_run : box30328_22_gram62_left.bind (run row30328Orientation.signs 56 0x207676b572b56085b265768365838673857380738753876265b0865063b882b687a380a3658386738073a8538253a3726372b0718230713053203210a8b753b7876565b0b3703170657231726072b271b071a051b3a0721072b571a5b073b3a2a372a172a072b052b271327071207210) = box30328_22_gram63_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x207676b572b56085b265768365838673857380738753876265b0865063b882b687a380a3658386738073a8538253a3726372b0718230713053203210a8b753b7876565b0b3703170657231726072b271b071a051b3a0721072b571a5b073b3a2a372a172a072b052b271327071207210 box30328_22_gram63_run0_eq (box30328_22_gram63_run32_eq)

def box30328_22_gram63 : Tree 12 := .close 56 0x207676b572b56085b265768365838673857380738753876265b0865063b882b687a380a3658386738073a8538253a3726372b0718230713053203210a8b753b7876565b0b3703170657231726072b271b071a051b3a0721072b571a5b073b3a2a372a172a072b052b271327071207210
private theorem box30328_22_gram63_checked : box30328_22_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram63_run (by decide +kernel)

private def box30328_22_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram62_right.bind (run row30328Orientation.signs 32 0x8652853282b6b265658386538253637265b0865082305320321053b7b073807365b0b370317031b7b07365726072b052b3a0b210721071a5b073a372a072b052a051b3a072a0a1207120b210b073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_22_gram64_run0 : Option (Grid 12) := box30328_22_gram64_run0Rows.map Grid.ofRows
private theorem box30328_22_gram64_run0_eq : (box30328_22_gram62_right.bind (run row30328Orientation.signs 32 0x8652853282b6b265658386538253637265b0865082305320321053b7b073807365b0b370317031b7b07365726072b052b3a0b210721071a5b073a372a072b052a051b3a072a0a1207120b210b073b3a2a372a07232707230)) = box30328_22_gram64_run0 := by decide +kernel

private def box30328_22_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram64_run0.bind (run row30328Orientation.signs 12 0x8652853282b6b265658386538253637265b0865082305320))).map Grid.toRows)
private def box30328_22_gram64_run32 : Option (Grid 12) := box30328_22_gram64_run32Rows.map Grid.ofRows
private theorem box30328_22_gram64_run32_eq : (box30328_22_gram64_run0.bind (run row30328Orientation.signs 12 0x8652853282b6b265658386538253637265b0865082305320)) = box30328_22_gram64_run32 := by decide +kernel

private theorem box30328_22_gram64_run : box30328_22_gram62_right.bind (run row30328Orientation.signs 44 0x8652853282b6b265658386538253637265b0865082305320321053b7b073807365b0b370317031b7b07365726072b052b3a0b210721071a5b073a372a072b052a051b3a072a0a1207120b210b073b3a2a372a07232707230) = box30328_22_gram64_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x8652853282b6b265658386538253637265b0865082305320321053b7b073807365b0b370317031b7b07365726072b052b3a0b210721071a5b073a372a072b052a051b3a072a0a1207120b210b073b3a2a372a07232707230 box30328_22_gram64_run0_eq (box30328_22_gram64_run32_eq)

def box30328_22_gram64 : Tree 12 := .close 44 0x8652853282b6b265658386538253637265b0865082305320321053b7b073807365b0b370317031b7b07365726072b052b3a0b210721071a5b073a372a072b052a051b3a072a0a1207120b210b073b3a2a372a07232707230
private theorem box30328_22_gram64_checked : box30328_22_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram62_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram64_run (by decide +kernel)

def box30328_22_gram62 : Tree 12 := .split 5 0x31207210b052a0512150 0 7 (105357406632722) box30328_22_gram63 box30328_22_gram64
private theorem box30328_22_gram62_checked : box30328_22_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram58_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram62_run box30328_22_gram62_left_eq box30328_22_gram62_right_eq box30328_22_gram63_checked box30328_22_gram64_checked

def box30328_22_gram58 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (105357406632722) box30328_22_gram59 box30328_22_gram62
private theorem box30328_22_gram58_checked : box30328_22_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram44_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram58_run box30328_22_gram58_left_eq box30328_22_gram58_right_eq box30328_22_gram59_checked box30328_22_gram62_checked

def box30328_22_gram44 : Tree 12 := .split 2 0x80737230 5 7 (-187146056203559) box30328_22_gram45 box30328_22_gram58
theorem box30328_22_gram44_checked : box30328_22_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram34_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram44_run box30328_22_gram44_left_eq box30328_22_gram44_right_eq box30328_22_gram45_checked box30328_22_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

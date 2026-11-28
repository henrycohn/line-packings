module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram12_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_21_gram13_run0 : Option (Grid 12) := box30328_21_gram13_run0Rows.map Grid.ofRows
private theorem box30328_21_gram13_run0_eq : (box30328_21_gram12_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_21_gram13_run0 := by decide +kernel

private theorem box30328_21_gram13_run : box30328_21_gram12_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_21_gram13_run0 :=
  box30328_21_gram13_run0_eq

private def box30328_21_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram13_run0 0 0 0 7 (93538505663265) false).map Grid.toRows)
private def box30328_21_gram13_left : Option (Grid 12) := box30328_21_gram13_leftRows.map Grid.ofRows
private theorem box30328_21_gram13_left_eq : splitChild? row30328Orientation.signs box30328_21_gram13_run0 0 0 0 7 (93538505663265) false = box30328_21_gram13_left := by decide +kernel

private def box30328_21_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram13_run0 0 0 0 7 (93538505663265) true).map Grid.toRows)
private def box30328_21_gram13_right : Option (Grid 12) := box30328_21_gram13_rightRows.map Grid.ofRows
private theorem box30328_21_gram13_right_eq : splitChild? row30328Orientation.signs box30328_21_gram13_run0 0 0 0 7 (93538505663265) true = box30328_21_gram13_right := by decide +kernel

private theorem box30328_21_gram14_run : box30328_21_gram13_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram13_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram13_left

private def box30328_21_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram13_left 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram14_left : Option (Grid 12) := box30328_21_gram14_leftRows.map Grid.ofRows
private theorem box30328_21_gram14_left_eq : splitChild? row30328Orientation.signs box30328_21_gram13_left 0 0 5 7 (-186837611313986) false = box30328_21_gram14_left := by decide +kernel

private def box30328_21_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram13_left 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram14_right : Option (Grid 12) := box30328_21_gram14_rightRows.map Grid.ofRows
private theorem box30328_21_gram14_right_eq : splitChild? row30328Orientation.signs box30328_21_gram13_left 0 0 5 7 (-186837611313986) true = box30328_21_gram14_right := by decide +kernel

private def box30328_21_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram14_left.bind (run row30328Orientation.signs 32 0x4361634164313120321064a963b8865343a24382a6326532a43242714231748031502150321063b850a7827670a587657483428380738653a2538253a0538053a37263726172a07287326532403131507210321063b843b850a782b670a5b37580738653a253a053a37263726520532071203120321063b853b7876586536372a072b35265b031705320321031b7b310721053b731b76072b071b3a021707120312072b5a372a072b052b271b071327021707120721072b571a5b271a051a120721071a5b073b3a2a372a172a07232707120721071a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram15_run0 : Option (Grid 12) := box30328_21_gram15_run0Rows.map Grid.ofRows
private theorem box30328_21_gram15_run0_eq : (box30328_21_gram14_left.bind (run row30328Orientation.signs 32 0x4361634164313120321064a963b8865343a24382a6326532a43242714231748031502150321063b850a7827670a587657483428380738653a2538253a0538053a37263726172a07287326532403131507210321063b843b850a782b670a5b37580738653a253a053a37263726520532071203120321063b853b7876586536372a072b35265b031705320321031b7b310721053b731b76072b071b3a021707120312072b5a372a072b052b271b071327021707120721072b571a5b271a051a120721071a5b073b3a2a372a172a07232707120721071a5a051712072b5a1b5b2a5ba75)) = box30328_21_gram15_run0 := by decide +kernel

private def box30328_21_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram15_run0.bind (run row30328Orientation.signs 32 0x4361634164313120321064a963b8865343a24382a6326532a43242714231748031502150321063b850a7827670a587657483428380738653a2538253a0538053a37263726172a07287326532403131507210321063b843b850a782b670a5b37580738653a253a053a37263726520532071203120321063b853b7876586536372a072b35265b031705320321031b7b310721053b731b76072b071b3a0217071203120))).map Grid.toRows)
private def box30328_21_gram15_run32 : Option (Grid 12) := box30328_21_gram15_run32Rows.map Grid.ofRows
private theorem box30328_21_gram15_run32_eq : (box30328_21_gram15_run0.bind (run row30328Orientation.signs 32 0x4361634164313120321064a963b8865343a24382a6326532a43242714231748031502150321063b850a7827670a587657483428380738653a2538253a0538053a37263726172a07287326532403131507210321063b843b850a782b670a5b37580738653a253a053a37263726520532071203120321063b853b7876586536372a072b35265b031705320321031b7b310721053b731b76072b071b3a0217071203120)) = box30328_21_gram15_run32 := by decide +kernel

private def box30328_21_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram15_run32.bind (run row30328Orientation.signs 32 0x4361634164313120321064a963b8865343a24382a6326532a43242714231748031502150321063b850a7827670a587657483428380738653a2538253a0538053a37263726172a07287326532403131507210321063b843b850a782b670a5b3758073))).map Grid.toRows)
private def box30328_21_gram15_run64 : Option (Grid 12) := box30328_21_gram15_run64Rows.map Grid.ofRows
private theorem box30328_21_gram15_run64_eq : (box30328_21_gram15_run32.bind (run row30328Orientation.signs 32 0x4361634164313120321064a963b8865343a24382a6326532a43242714231748031502150321063b850a7827670a587657483428380738653a2538253a0538053a37263726172a07287326532403131507210321063b843b850a782b670a5b3758073)) = box30328_21_gram15_run64 := by decide +kernel

private def box30328_21_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram15_run64.bind (run row30328Orientation.signs 17 0x4361634164313120321064a963b8865343a24382a6326532a4324271423174803150))).map Grid.toRows)
private def box30328_21_gram15_run96 : Option (Grid 12) := box30328_21_gram15_run96Rows.map Grid.ofRows
private theorem box30328_21_gram15_run96_eq : (box30328_21_gram15_run64.bind (run row30328Orientation.signs 17 0x4361634164313120321064a963b8865343a24382a6326532a4324271423174803150)) = box30328_21_gram15_run96 := by decide +kernel

private theorem box30328_21_gram15_run : box30328_21_gram14_left.bind (run row30328Orientation.signs 113 0x4361634164313120321064a963b8865343a24382a6326532a43242714231748031502150321063b850a7827670a587657483428380738653a2538253a0538053a37263726172a07287326532403131507210321063b843b850a782b670a5b37580738653a253a053a37263726520532071203120321063b853b7876586536372a072b35265b031705320321031b7b310721053b731b76072b071b3a021707120312072b5a372a072b052b271b071327021707120721072b571a5b271a051a120721071a5b073b3a2a372a172a07232707120721071a5a051712072b5a1b5b2a5ba75) = box30328_21_gram15_run96 :=
  run_from_eq row30328Orientation.signs 32 81 0x4361634164313120321064a963b8865343a24382a6326532a43242714231748031502150321063b850a7827670a587657483428380738653a2538253a0538053a37263726172a07287326532403131507210321063b843b850a782b670a5b37580738653a253a053a37263726520532071203120321063b853b7876586536372a072b35265b031705320321031b7b310721053b731b76072b071b3a021707120312072b5a372a072b052b271b071327021707120721072b571a5b271a051a120721071a5b073b3a2a372a172a07232707120721071a5a051712072b5a1b5b2a5ba75 box30328_21_gram15_run0_eq (run_from_eq row30328Orientation.signs 32 49 0x4361634164313120321064a963b8865343a24382a6326532a43242714231748031502150321063b850a7827670a587657483428380738653a2538253a0538053a37263726172a07287326532403131507210321063b843b850a782b670a5b37580738653a253a053a37263726520532071203120321063b853b7876586536372a072b35265b031705320321031b7b310721053b731b76072b071b3a0217071203120 box30328_21_gram15_run32_eq (run_from_eq row30328Orientation.signs 32 17 0x4361634164313120321064a963b8865343a24382a6326532a43242714231748031502150321063b850a7827670a587657483428380738653a2538253a0538053a37263726172a07287326532403131507210321063b843b850a782b670a5b3758073 box30328_21_gram15_run64_eq (box30328_21_gram15_run96_eq)))

def box30328_21_gram15 : Tree 12 := .close 113 0x4361634164313120321064a963b8865343a24382a6326532a43242714231748031502150321063b850a7827670a587657483428380738653a2538253a0538053a37263726172a07287326532403131507210321063b843b850a782b670a5b37580738653a253a053a37263726520532071203120321063b853b7876586536372a072b35265b031705320321031b7b310721053b731b76072b071b3a021707120312072b5a372a072b052b271b071327021707120721072b571a5b271a051a120721071a5b073b3a2a372a172a07232707120721071a5a051712072b5a1b5b2a5ba75
private theorem box30328_21_gram15_checked : box30328_21_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram14_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram15_run (by decide +kernel)

private def box30328_21_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram14_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_21_gram16_run0 : Option (Grid 12) := box30328_21_gram16_run0Rows.map Grid.ofRows
private theorem box30328_21_gram16_run0_eq : (box30328_21_gram14_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75)) = box30328_21_gram16_run0 := by decide +kernel

private theorem box30328_21_gram16_run : box30328_21_gram14_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75) = box30328_21_gram16_run0 :=
  box30328_21_gram16_run0_eq

def box30328_21_gram16 : Tree 12 := .close 9 0xa075a072a051721072b5a1b5b2a571a5ba75
private theorem box30328_21_gram16_checked : box30328_21_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram14_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram16_run (by decide +kernel)

def box30328_21_gram14 : Tree 12 := .split 0 0x0 5 7 (-186837611313986) box30328_21_gram15 box30328_21_gram16
private theorem box30328_21_gram14_checked : box30328_21_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram13_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram14_run box30328_21_gram14_left_eq box30328_21_gram14_right_eq box30328_21_gram15_checked box30328_21_gram16_checked

private def box30328_21_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram13_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_21_gram17_run0 : Option (Grid 12) := box30328_21_gram17_run0Rows.map Grid.ofRows
private theorem box30328_21_gram17_run0_eq : (box30328_21_gram13_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_21_gram17_run0 := by decide +kernel

private theorem box30328_21_gram17_run : box30328_21_gram13_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_21_gram17_run0 :=
  box30328_21_gram17_run0_eq

private def box30328_21_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram17_run0 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram17_left : Option (Grid 12) := box30328_21_gram17_leftRows.map Grid.ofRows
private theorem box30328_21_gram17_left_eq : splitChild? row30328Orientation.signs box30328_21_gram17_run0 0 0 5 7 (-186837611313986) false = box30328_21_gram17_left := by decide +kernel

private def box30328_21_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram17_run0 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram17_right : Option (Grid 12) := box30328_21_gram17_rightRows.map Grid.ofRows
private theorem box30328_21_gram17_right_eq : splitChild? row30328Orientation.signs box30328_21_gram17_run0 0 0 5 7 (-186837611313986) true = box30328_21_gram17_right := by decide +kernel

private def box30328_21_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram18_run0 : Option (Grid 12) := box30328_21_gram18_run0Rows.map Grid.ofRows
private theorem box30328_21_gram18_run0_eq : (box30328_21_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_21_gram18_run0 := by decide +kernel

private theorem box30328_21_gram18_run : box30328_21_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_21_gram18_run0 :=
  box30328_21_gram18_run0_eq

private def box30328_21_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram18_run0 0 0 0 5 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram18_left : Option (Grid 12) := box30328_21_gram18_leftRows.map Grid.ofRows
private theorem box30328_21_gram18_left_eq : splitChild? row30328Orientation.signs box30328_21_gram18_run0 0 0 0 5 (82107188418114) false = box30328_21_gram18_left := by decide +kernel

private def box30328_21_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram18_run0 0 0 0 5 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram18_right : Option (Grid 12) := box30328_21_gram18_rightRows.map Grid.ofRows
private theorem box30328_21_gram18_right_eq : splitChild? row30328Orientation.signs box30328_21_gram18_run0 0 0 0 5 (82107188418114) true = box30328_21_gram18_right := by decide +kernel

private def box30328_21_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram18_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_21_gram19_run0 : Option (Grid 12) := box30328_21_gram19_run0Rows.map Grid.ofRows
private theorem box30328_21_gram19_run0_eq : (box30328_21_gram18_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_21_gram19_run0 := by decide +kernel

private theorem box30328_21_gram19_run : box30328_21_gram18_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_21_gram19_run0 :=
  box30328_21_gram19_run0_eq

private def box30328_21_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram19_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram19_left : Option (Grid 12) := box30328_21_gram19_leftRows.map Grid.ofRows
private theorem box30328_21_gram19_left_eq : splitChild? row30328Orientation.signs box30328_21_gram19_run0 0 0 0 7 (104969822908416) false = box30328_21_gram19_left := by decide +kernel

private def box30328_21_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram19_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram19_right : Option (Grid 12) := box30328_21_gram19_rightRows.map Grid.ofRows
private theorem box30328_21_gram19_right_eq : splitChild? row30328Orientation.signs box30328_21_gram19_run0 0 0 0 7 (104969822908416) true = box30328_21_gram19_right := by decide +kernel

private def box30328_21_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram19_left.bind (run row30328Orientation.signs 12 0x70b5b075b073b052b3a0b210b073b3a2a372a07232707210))).map Grid.toRows)
private def box30328_21_gram20_run0 : Option (Grid 12) := box30328_21_gram20_run0Rows.map Grid.ofRows
private theorem box30328_21_gram20_run0_eq : (box30328_21_gram19_left.bind (run row30328Orientation.signs 12 0x70b5b075b073b052b3a0b210b073b3a2a372a07232707210)) = box30328_21_gram20_run0 := by decide +kernel

private theorem box30328_21_gram20_run : box30328_21_gram19_left.bind (run row30328Orientation.signs 12 0x70b5b075b073b052b3a0b210b073b3a2a372a07232707210) = box30328_21_gram20_run0 :=
  box30328_21_gram20_run0_eq

def box30328_21_gram20 : Tree 12 := .close 12 0x70b5b075b073b052b3a0b210b073b3a2a372a07232707210
private theorem box30328_21_gram20_checked : box30328_21_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram19_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram20_run (by decide +kernel)

private def box30328_21_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram19_right.bind (run row30328Orientation.signs 32 0x876363728762873276328230321063b882b672b5865380536372635265b0b370b250315053203120b210321053b731b771a5b073b3a0a12071203120b073b3a2a372a072607232707230))).map Grid.toRows)
private def box30328_21_gram21_run0 : Option (Grid 12) := box30328_21_gram21_run0Rows.map Grid.ofRows
private theorem box30328_21_gram21_run0_eq : (box30328_21_gram19_right.bind (run row30328Orientation.signs 32 0x876363728762873276328230321063b882b672b5865380536372635265b0b370b250315053203120b210321053b731b771a5b073b3a0a12071203120b073b3a2a372a072607232707230)) = box30328_21_gram21_run0 := by decide +kernel

private def box30328_21_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram21_run0.bind (run row30328Orientation.signs 5 0x87636372876287327632))).map Grid.toRows)
private def box30328_21_gram21_run32 : Option (Grid 12) := box30328_21_gram21_run32Rows.map Grid.ofRows
private theorem box30328_21_gram21_run32_eq : (box30328_21_gram21_run0.bind (run row30328Orientation.signs 5 0x87636372876287327632)) = box30328_21_gram21_run32 := by decide +kernel

private theorem box30328_21_gram21_run : box30328_21_gram19_right.bind (run row30328Orientation.signs 37 0x876363728762873276328230321063b882b672b5865380536372635265b0b370b250315053203120b210321053b731b771a5b073b3a0a12071203120b073b3a2a372a072607232707230) = box30328_21_gram21_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x876363728762873276328230321063b882b672b5865380536372635265b0b370b250315053203120b210321053b731b771a5b073b3a0a12071203120b073b3a2a372a072607232707230 box30328_21_gram21_run0_eq (box30328_21_gram21_run32_eq)

def box30328_21_gram21 : Tree 12 := .close 37 0x876363728762873276328230321063b882b672b5865380536372635265b0b370b250315053203120b210321053b731b771a5b073b3a0a12071203120b073b3a2a372a072607232707230
private theorem box30328_21_gram21_checked : box30328_21_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram19_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram21_run (by decide +kernel)

def box30328_21_gram19 : Tree 12 := .split 3 0xb052a0512150 0 7 (104969822908416) box30328_21_gram20 box30328_21_gram21
private theorem box30328_21_gram19_checked : box30328_21_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram18_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram19_run box30328_21_gram19_left_eq box30328_21_gram19_right_eq box30328_21_gram20_checked box30328_21_gram21_checked

private def box30328_21_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram18_right.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150))).map Grid.toRows)
private def box30328_21_gram22_run0 : Option (Grid 12) := box30328_21_gram22_run0Rows.map Grid.ofRows
private theorem box30328_21_gram22_run0_eq : (box30328_21_gram18_right.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150)) = box30328_21_gram22_run0 := by decide +kernel

private theorem box30328_21_gram22_run : box30328_21_gram18_right.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150) = box30328_21_gram22_run0 :=
  box30328_21_gram22_run0_eq

private def box30328_21_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram22_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram22_left : Option (Grid 12) := box30328_21_gram22_leftRows.map Grid.ofRows
private theorem box30328_21_gram22_left_eq : splitChild? row30328Orientation.signs box30328_21_gram22_run0 0 0 0 7 (104969822908416) false = box30328_21_gram22_left := by decide +kernel

private def box30328_21_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram22_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram22_right : Option (Grid 12) := box30328_21_gram22_rightRows.map Grid.ofRows
private theorem box30328_21_gram22_right_eq : splitChild? row30328Orientation.signs box30328_21_gram22_run0 0 0 0 7 (104969822908416) true = box30328_21_gram22_right := by decide +kernel

private def box30328_21_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram22_left.bind (run row30328Orientation.signs 32 0x643164a963b8865343a24382a37263726172a63276326532a4324271423171305320312074107210321063b843b882b6b4838653a25343a2a372637265324231403165b0b3706370315071306320532031207210321043b853b7b073605265b0b3703150532071203120b3107210321053b731b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a072327071207210))).map Grid.toRows)
private def box30328_21_gram23_run0 : Option (Grid 12) := box30328_21_gram23_run0Rows.map Grid.ofRows
private theorem box30328_21_gram23_run0_eq : (box30328_21_gram22_left.bind (run row30328Orientation.signs 32 0x643164a963b8865343a24382a37263726172a63276326532a4324271423171305320312074107210321063b843b882b6b4838653a25343a2a372637265324231403165b0b3706370315071306320532031207210321043b853b7b073605265b0b3703150532071203120b3107210321053b731b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a072327071207210)) = box30328_21_gram23_run0 := by decide +kernel

private def box30328_21_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram23_run0.bind (run row30328Orientation.signs 32 0x643164a963b8865343a24382a37263726172a63276326532a4324271423171305320312074107210321063b843b882b6b4838653a25343a2a372637265324231403165b0b3706370315071306320532031207210321043b853b7))).map Grid.toRows)
private def box30328_21_gram23_run32 : Option (Grid 12) := box30328_21_gram23_run32Rows.map Grid.ofRows
private theorem box30328_21_gram23_run32_eq : (box30328_21_gram23_run0.bind (run row30328Orientation.signs 32 0x643164a963b8865343a24382a37263726172a63276326532a4324271423171305320312074107210321063b843b882b6b4838653a25343a2a372637265324231403165b0b3706370315071306320532031207210321043b853b7)) = box30328_21_gram23_run32 := by decide +kernel

private def box30328_21_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram23_run32.bind (run row30328Orientation.signs 13 0x643164a963b8865343a24382a37263726172a63276326532a432))).map Grid.toRows)
private def box30328_21_gram23_run64 : Option (Grid 12) := box30328_21_gram23_run64Rows.map Grid.ofRows
private theorem box30328_21_gram23_run64_eq : (box30328_21_gram23_run32.bind (run row30328Orientation.signs 13 0x643164a963b8865343a24382a37263726172a63276326532a432)) = box30328_21_gram23_run64 := by decide +kernel

private theorem box30328_21_gram23_run : box30328_21_gram22_left.bind (run row30328Orientation.signs 77 0x643164a963b8865343a24382a37263726172a63276326532a4324271423171305320312074107210321063b843b882b6b4838653a25343a2a372637265324231403165b0b3706370315071306320532031207210321043b853b7b073605265b0b3703150532071203120b3107210321053b731b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a072327071207210) = box30328_21_gram23_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x643164a963b8865343a24382a37263726172a63276326532a4324271423171305320312074107210321063b843b882b6b4838653a25343a2a372637265324231403165b0b3706370315071306320532031207210321043b853b7b073605265b0b3703150532071203120b3107210321053b731b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a072327071207210 box30328_21_gram23_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x643164a963b8865343a24382a37263726172a63276326532a4324271423171305320312074107210321063b843b882b6b4838653a25343a2a372637265324231403165b0b3706370315071306320532031207210321043b853b7 box30328_21_gram23_run32_eq (box30328_21_gram23_run64_eq))

def box30328_21_gram23 : Tree 12 := .close 77 0x643164a963b8865343a24382a37263726172a63276326532a4324271423171305320312074107210321063b843b882b6b4838653a25343a2a372637265324231403165b0b3706370315071306320532031207210321043b853b7b073605265b0b3703150532071203120b3107210321053b731b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a072327071207210
private theorem box30328_21_gram23_checked : box30328_21_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram22_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram23_run (by decide +kernel)

private def box30328_21_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram22_right.bind (run row30328Orientation.signs 32 0x72307286327672b56385b2656583876385638653825363728732763265325320321063b882b672b58653635265b06370b250315053203120b210321053b731b771a5b0736072b3a0a12071203120b073b3a26572a3726372a07232707230))).map Grid.toRows)
private def box30328_21_gram24_run0 : Option (Grid 12) := box30328_21_gram24_run0Rows.map Grid.ofRows
private theorem box30328_21_gram24_run0_eq : (box30328_21_gram22_right.bind (run row30328Orientation.signs 32 0x72307286327672b56385b2656583876385638653825363728732763265325320321063b882b672b58653635265b06370b250315053203120b210321053b731b771a5b0736072b3a0a12071203120b073b3a26572a3726372a07232707230)) = box30328_21_gram24_run0 := by decide +kernel

private def box30328_21_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram24_run0.bind (run row30328Orientation.signs 15 0x72307286327672b56385b265658387638563865382536372873276326532))).map Grid.toRows)
private def box30328_21_gram24_run32 : Option (Grid 12) := box30328_21_gram24_run32Rows.map Grid.ofRows
private theorem box30328_21_gram24_run32_eq : (box30328_21_gram24_run0.bind (run row30328Orientation.signs 15 0x72307286327672b56385b265658387638563865382536372873276326532)) = box30328_21_gram24_run32 := by decide +kernel

private theorem box30328_21_gram24_run : box30328_21_gram22_right.bind (run row30328Orientation.signs 47 0x72307286327672b56385b2656583876385638653825363728732763265325320321063b882b672b58653635265b06370b250315053203120b210321053b731b771a5b0736072b3a0a12071203120b073b3a26572a3726372a07232707230) = box30328_21_gram24_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x72307286327672b56385b2656583876385638653825363728732763265325320321063b882b672b58653635265b06370b250315053203120b210321053b731b771a5b0736072b3a0a12071203120b073b3a26572a3726372a07232707230 box30328_21_gram24_run0_eq (box30328_21_gram24_run32_eq)

def box30328_21_gram24 : Tree 12 := .close 47 0x72307286327672b56385b2656583876385638653825363728732763265325320321063b882b672b58653635265b06370b250315053203120b210321053b731b771a5b0736072b3a0a12071203120b073b3a26572a3726372a07232707230
private theorem box30328_21_gram24_checked : box30328_21_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram22_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram24_run (by decide +kernel)

def box30328_21_gram22 : Tree 12 := .split 5 0x7120b0524251a0512150 0 7 (104969822908416) box30328_21_gram23 box30328_21_gram24
private theorem box30328_21_gram22_checked : box30328_21_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram18_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram22_run box30328_21_gram22_left_eq box30328_21_gram22_right_eq box30328_21_gram23_checked box30328_21_gram24_checked

def box30328_21_gram18 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (82107188418114) box30328_21_gram19 box30328_21_gram22
private theorem box30328_21_gram18_checked : box30328_21_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram17_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram18_run box30328_21_gram18_left_eq box30328_21_gram18_right_eq box30328_21_gram19_checked box30328_21_gram22_checked

private def box30328_21_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_21_gram25_run0 : Option (Grid 12) := box30328_21_gram25_run0Rows.map Grid.ofRows
private theorem box30328_21_gram25_run0_eq : (box30328_21_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_21_gram25_run0 := by decide +kernel

private theorem box30328_21_gram25_run : box30328_21_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_21_gram25_run0 :=
  box30328_21_gram25_run0_eq

private def box30328_21_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram25_run0 0 0 0 5 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram25_left : Option (Grid 12) := box30328_21_gram25_leftRows.map Grid.ofRows
private theorem box30328_21_gram25_left_eq : splitChild? row30328Orientation.signs box30328_21_gram25_run0 0 0 0 5 (82107188418114) false = box30328_21_gram25_left := by decide +kernel

private def box30328_21_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram25_run0 0 0 0 5 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram25_right : Option (Grid 12) := box30328_21_gram25_rightRows.map Grid.ofRows
private theorem box30328_21_gram25_right_eq : splitChild? row30328Orientation.signs box30328_21_gram25_run0 0 0 0 5 (82107188418114) true = box30328_21_gram25_right := by decide +kernel

private theorem box30328_21_gram26_run : box30328_21_gram25_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram25_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram25_left

private def box30328_21_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram25_left 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram26_left : Option (Grid 12) := box30328_21_gram26_leftRows.map Grid.ofRows
private theorem box30328_21_gram26_left_eq : splitChild? row30328Orientation.signs box30328_21_gram25_left 0 0 0 7 (104969822908416) false = box30328_21_gram26_left := by decide +kernel

private def box30328_21_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram25_left 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram26_right : Option (Grid 12) := box30328_21_gram26_rightRows.map Grid.ofRows
private theorem box30328_21_gram26_right_eq : splitChild? row30328Orientation.signs box30328_21_gram25_left 0 0 0 7 (104969822908416) true = box30328_21_gram26_right := by decide +kernel

private def box30328_21_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram26_left.bind (run row30328Orientation.signs 3 0x217072507120))).map Grid.toRows)
private def box30328_21_gram27_run0 : Option (Grid 12) := box30328_21_gram27_run0Rows.map Grid.ofRows
private theorem box30328_21_gram27_run0_eq : (box30328_21_gram26_left.bind (run row30328Orientation.signs 3 0x217072507120)) = box30328_21_gram27_run0 := by decide +kernel

private theorem box30328_21_gram27_run : box30328_21_gram26_left.bind (run row30328Orientation.signs 3 0x217072507120) = box30328_21_gram27_run0 :=
  box30328_21_gram27_run0_eq

def box30328_21_gram27 : Tree 12 := .close 3 0x217072507120
private theorem box30328_21_gram27_checked : box30328_21_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram26_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram27_run (by decide +kernel)

private def box30328_21_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram26_right.bind (run row30328Orientation.signs 5 0x70a5a075a072a0527230))).map Grid.toRows)
private def box30328_21_gram28_run0 : Option (Grid 12) := box30328_21_gram28_run0Rows.map Grid.ofRows
private theorem box30328_21_gram28_run0_eq : (box30328_21_gram26_right.bind (run row30328Orientation.signs 5 0x70a5a075a072a0527230)) = box30328_21_gram28_run0 := by decide +kernel

private theorem box30328_21_gram28_run : box30328_21_gram26_right.bind (run row30328Orientation.signs 5 0x70a5a075a072a0527230) = box30328_21_gram28_run0 :=
  box30328_21_gram28_run0_eq

def box30328_21_gram28 : Tree 12 := .close 5 0x70a5a075a072a0527230
private theorem box30328_21_gram28_checked : box30328_21_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram26_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram28_run (by decide +kernel)

def box30328_21_gram26 : Tree 12 := .split 0 0x0 0 7 (104969822908416) box30328_21_gram27 box30328_21_gram28
private theorem box30328_21_gram26_checked : box30328_21_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram25_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram26_run box30328_21_gram26_left_eq box30328_21_gram26_right_eq box30328_21_gram27_checked box30328_21_gram28_checked

private def box30328_21_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram25_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_21_gram29_run0 : Option (Grid 12) := box30328_21_gram29_run0Rows.map Grid.ofRows
private theorem box30328_21_gram29_run0_eq : (box30328_21_gram25_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_21_gram29_run0 := by decide +kernel

private theorem box30328_21_gram29_run : box30328_21_gram25_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_21_gram29_run0 :=
  box30328_21_gram29_run0_eq

private def box30328_21_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram29_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram29_left : Option (Grid 12) := box30328_21_gram29_leftRows.map Grid.ofRows
private theorem box30328_21_gram29_left_eq : splitChild? row30328Orientation.signs box30328_21_gram29_run0 0 0 0 7 (104969822908416) false = box30328_21_gram29_left := by decide +kernel

private def box30328_21_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram29_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram29_right : Option (Grid 12) := box30328_21_gram29_rightRows.map Grid.ofRows
private theorem box30328_21_gram29_right_eq : splitChild? row30328Orientation.signs box30328_21_gram29_run0 0 0 0 7 (104969822908416) true = box30328_21_gram29_right := by decide +kernel

private def box30328_21_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram29_left.bind (run row30328Orientation.signs 4 0x5071715071207210))).map Grid.toRows)
private def box30328_21_gram30_run0 : Option (Grid 12) := box30328_21_gram30_run0Rows.map Grid.ofRows
private theorem box30328_21_gram30_run0_eq : (box30328_21_gram29_left.bind (run row30328Orientation.signs 4 0x5071715071207210)) = box30328_21_gram30_run0 := by decide +kernel

private theorem box30328_21_gram30_run : box30328_21_gram29_left.bind (run row30328Orientation.signs 4 0x5071715071207210) = box30328_21_gram30_run0 :=
  box30328_21_gram30_run0_eq

def box30328_21_gram30 : Tree 12 := .close 4 0x5071715071207210
private theorem box30328_21_gram30_checked : box30328_21_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram29_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram30_run (by decide +kernel)

private def box30328_21_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram29_right.bind (run row30328Orientation.signs 10 0xb0a5b075b073b3a2a372a0723270725072307210))).map Grid.toRows)
private def box30328_21_gram31_run0 : Option (Grid 12) := box30328_21_gram31_run0Rows.map Grid.ofRows
private theorem box30328_21_gram31_run0_eq : (box30328_21_gram29_right.bind (run row30328Orientation.signs 10 0xb0a5b075b073b3a2a372a0723270725072307210)) = box30328_21_gram31_run0 := by decide +kernel

private theorem box30328_21_gram31_run : box30328_21_gram29_right.bind (run row30328Orientation.signs 10 0xb0a5b075b073b3a2a372a0723270725072307210) = box30328_21_gram31_run0 :=
  box30328_21_gram31_run0_eq

def box30328_21_gram31 : Tree 12 := .close 10 0xb0a5b075b073b3a2a372a0723270725072307210
private theorem box30328_21_gram31_checked : box30328_21_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram29_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram31_run (by decide +kernel)

def box30328_21_gram29 : Tree 12 := .split 1 0x2150 0 7 (104969822908416) box30328_21_gram30 box30328_21_gram31
private theorem box30328_21_gram29_checked : box30328_21_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram25_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram29_run box30328_21_gram29_left_eq box30328_21_gram29_right_eq box30328_21_gram30_checked box30328_21_gram31_checked

def box30328_21_gram25 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (82107188418114) box30328_21_gram26 box30328_21_gram29
private theorem box30328_21_gram25_checked : box30328_21_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram17_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram25_run box30328_21_gram25_left_eq box30328_21_gram25_right_eq box30328_21_gram26_checked box30328_21_gram29_checked

def box30328_21_gram17 : Tree 12 := .split 1 0x7230 5 7 (-186837611313986) box30328_21_gram18 box30328_21_gram25
private theorem box30328_21_gram17_checked : box30328_21_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram17_run box30328_21_gram17_left_eq box30328_21_gram17_right_eq box30328_21_gram18_checked box30328_21_gram25_checked

def box30328_21_gram13 : Tree 12 := .split 1 0x2150 0 7 (93538505663265) box30328_21_gram14 box30328_21_gram17
theorem box30328_21_gram13_checked : box30328_21_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram12_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram13_run box30328_21_gram13_left_eq box30328_21_gram13_right_eq box30328_21_gram14_checked box30328_21_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

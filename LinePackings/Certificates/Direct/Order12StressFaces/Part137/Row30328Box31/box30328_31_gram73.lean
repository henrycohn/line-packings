module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram72_left.bind (run row30328Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box30328_31_gram73_run0 : Option (Grid 12) := box30328_31_gram73_run0Rows.map Grid.ofRows
private theorem box30328_31_gram73_run0_eq : (box30328_31_gram72_left.bind (run row30328Orientation.signs 2 0x42512150)) = box30328_31_gram73_run0 := by decide +kernel

private theorem box30328_31_gram73_run : box30328_31_gram72_left.bind (run row30328Orientation.signs 2 0x42512150) = box30328_31_gram73_run0 :=
  box30328_31_gram73_run0_eq

private def box30328_31_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram73_run0 0 0 0 7 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram73_left : Option (Grid 12) := box30328_31_gram73_leftRows.map Grid.ofRows
private theorem box30328_31_gram73_left_eq : splitChild? row30328Orientation.signs box30328_31_gram73_run0 0 0 0 7 (86448839603442) false = box30328_31_gram73_left := by decide +kernel

private def box30328_31_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram73_run0 0 0 0 7 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram73_right : Option (Grid 12) := box30328_31_gram73_rightRows.map Grid.ofRows
private theorem box30328_31_gram73_right_eq : splitChild? row30328Orientation.signs box30328_31_gram73_run0 0 0 0 7 (86448839603442) true = box30328_31_gram73_right := by decide +kernel

private def box30328_31_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram73_left.bind (run row30328Orientation.signs 18 0xb3a0a372a072a05132707120721072b571a5b073b3a2a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_31_gram74_run0 : Option (Grid 12) := box30328_31_gram74_run0Rows.map Grid.ofRows
private theorem box30328_31_gram74_run0_eq : (box30328_31_gram73_left.bind (run row30328Orientation.signs 18 0xb3a0a372a072a05132707120721072b571a5b073b3a2a372a172b052b271327071207210)) = box30328_31_gram74_run0 := by decide +kernel

private theorem box30328_31_gram74_run : box30328_31_gram73_left.bind (run row30328Orientation.signs 18 0xb3a0a372a072a05132707120721072b571a5b073b3a2a372a172b052b271327071207210) = box30328_31_gram74_run0 :=
  box30328_31_gram74_run0_eq

private def box30328_31_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram74_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram74_left : Option (Grid 12) := box30328_31_gram74_leftRows.map Grid.ofRows
private theorem box30328_31_gram74_left_eq : splitChild? row30328Orientation.signs box30328_31_gram74_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram74_left := by decide +kernel

private def box30328_31_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram74_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram74_right : Option (Grid 12) := box30328_31_gram74_rightRows.map Grid.ofRows
private theorem box30328_31_gram74_right_eq : splitChild? row30328Orientation.signs box30328_31_gram74_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram74_right := by decide +kernel

private def box30328_31_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram74_left.bind (run row30328Orientation.signs 32 0x82b674838672873282b68672873282b686728732321043b882b68653825353b782b6b2758653637265b0b37053203120b410b310531072103210607274b1b071403131707120312031b772b571a5ba75))).map Grid.toRows)
private def box30328_31_gram75_run0 : Option (Grid 12) := box30328_31_gram75_run0Rows.map Grid.ofRows
private theorem box30328_31_gram75_run0_eq : (box30328_31_gram74_left.bind (run row30328Orientation.signs 32 0x82b674838672873282b68672873282b686728732321043b882b68653825353b782b6b2758653637265b0b37053203120b410b310531072103210607274b1b071403131707120312031b772b571a5ba75)) = box30328_31_gram75_run0 := by decide +kernel

private def box30328_31_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram75_run0.bind (run row30328Orientation.signs 8 0x82b674838672873282b68672873282b6))).map Grid.toRows)
private def box30328_31_gram75_run32 : Option (Grid 12) := box30328_31_gram75_run32Rows.map Grid.ofRows
private theorem box30328_31_gram75_run32_eq : (box30328_31_gram75_run0.bind (run row30328Orientation.signs 8 0x82b674838672873282b68672873282b6)) = box30328_31_gram75_run32 := by decide +kernel

private theorem box30328_31_gram75_run : box30328_31_gram74_left.bind (run row30328Orientation.signs 40 0x82b674838672873282b68672873282b686728732321043b882b68653825353b782b6b2758653637265b0b37053203120b410b310531072103210607274b1b071403131707120312031b772b571a5ba75) = box30328_31_gram75_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x82b674838672873282b68672873282b686728732321043b882b68653825353b782b6b2758653637265b0b37053203120b410b310531072103210607274b1b071403131707120312031b772b571a5ba75 box30328_31_gram75_run0_eq (box30328_31_gram75_run32_eq)

private def box30328_31_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram75_run32 0 0 0 5 (103255660246078) false).map Grid.toRows)
private def box30328_31_gram75_left : Option (Grid 12) := box30328_31_gram75_leftRows.map Grid.ofRows
private theorem box30328_31_gram75_left_eq : splitChild? row30328Orientation.signs box30328_31_gram75_run32 0 0 0 5 (103255660246078) false = box30328_31_gram75_left := by decide +kernel

private def box30328_31_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram75_run32 0 0 0 5 (103255660246078) true).map Grid.toRows)
private def box30328_31_gram75_right : Option (Grid 12) := box30328_31_gram75_rightRows.map Grid.ofRows
private theorem box30328_31_gram75_right_eq : splitChild? row30328Orientation.signs box30328_31_gram75_run32 0 0 0 5 (103255660246078) true = box30328_31_gram75_right := by decide +kernel

private def box30328_31_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram75_left.bind (run row30328Orientation.signs 3 0x217072507150))).map Grid.toRows)
private def box30328_31_gram76_run0 : Option (Grid 12) := box30328_31_gram76_run0Rows.map Grid.ofRows
private theorem box30328_31_gram76_run0_eq : (box30328_31_gram75_left.bind (run row30328Orientation.signs 3 0x217072507150)) = box30328_31_gram76_run0 := by decide +kernel

private theorem box30328_31_gram76_run : box30328_31_gram75_left.bind (run row30328Orientation.signs 3 0x217072507150) = box30328_31_gram76_run0 :=
  box30328_31_gram76_run0_eq

def box30328_31_gram76 : Tree 12 := .close 3 0x217072507150
private theorem box30328_31_gram76_checked : box30328_31_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram75_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram76_run (by decide +kernel)

private def box30328_31_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram75_right.bind (run row30328Orientation.signs 31 0x7641746064a974a2a43242714031a6b0a25374824382a3726172a072607274324271b0714231532071203120721032107483438287324271a05142312150))).map Grid.toRows)
private def box30328_31_gram77_run0 : Option (Grid 12) := box30328_31_gram77_run0Rows.map Grid.ofRows
private theorem box30328_31_gram77_run0_eq : (box30328_31_gram75_right.bind (run row30328Orientation.signs 31 0x7641746064a974a2a43242714031a6b0a25374824382a3726172a072607274324271b0714231532071203120721032107483438287324271a05142312150)) = box30328_31_gram77_run0 := by decide +kernel

private theorem box30328_31_gram77_run : box30328_31_gram75_right.bind (run row30328Orientation.signs 31 0x7641746064a974a2a43242714031a6b0a25374824382a3726172a072607274324271b0714231532071203120721032107483438287324271a05142312150) = box30328_31_gram77_run0 :=
  box30328_31_gram77_run0_eq

def box30328_31_gram77 : Tree 12 := .close 31 0x7641746064a974a2a43242714031a6b0a25374824382a3726172a072607274324271b0714231532071203120721032107483438287324271a05142312150
private theorem box30328_31_gram77_checked : box30328_31_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram75_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram77_run (by decide +kernel)

def box30328_31_gram75 : Tree 12 := .split 40 0x82b674838672873282b68672873282b686728732321043b882b68653825353b782b6b2758653637265b0b37053203120b410b310531072103210607274b1b071403131707120312031b772b571a5ba75 0 5 (103255660246078) box30328_31_gram76 box30328_31_gram77
private theorem box30328_31_gram75_checked : box30328_31_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram74_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram75_run box30328_31_gram75_left_eq box30328_31_gram75_right_eq box30328_31_gram76_checked box30328_31_gram77_checked

private def box30328_31_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram74_right.bind (run row30328Orientation.signs 1 0xa075))).map Grid.toRows)
private def box30328_31_gram78_run0 : Option (Grid 12) := box30328_31_gram78_run0Rows.map Grid.ofRows
private theorem box30328_31_gram78_run0_eq : (box30328_31_gram74_right.bind (run row30328Orientation.signs 1 0xa075)) = box30328_31_gram78_run0 := by decide +kernel

private theorem box30328_31_gram78_run : box30328_31_gram74_right.bind (run row30328Orientation.signs 1 0xa075) = box30328_31_gram78_run0 :=
  box30328_31_gram78_run0_eq

def box30328_31_gram78 : Tree 12 := .close 1 0xa075
private theorem box30328_31_gram78_checked : box30328_31_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram74_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram78_run (by decide +kernel)

def box30328_31_gram74 : Tree 12 := .split 18 0xb3a0a372a072a05132707120721072b571a5b073b3a2a372a172b052b271327071207210 5 7 (-199853574764677) box30328_31_gram75 box30328_31_gram78
private theorem box30328_31_gram74_checked : box30328_31_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram73_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram74_run box30328_31_gram74_left_eq box30328_31_gram74_right_eq box30328_31_gram75_checked box30328_31_gram78_checked

private def box30328_31_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram73_right.bind (run row30328Orientation.signs 9 0xa072721071a5a120a072a051723071207210))).map Grid.toRows)
private def box30328_31_gram79_run0 : Option (Grid 12) := box30328_31_gram79_run0Rows.map Grid.ofRows
private theorem box30328_31_gram79_run0_eq : (box30328_31_gram73_right.bind (run row30328Orientation.signs 9 0xa072721071a5a120a072a051723071207210)) = box30328_31_gram79_run0 := by decide +kernel

private theorem box30328_31_gram79_run : box30328_31_gram73_right.bind (run row30328Orientation.signs 9 0xa072721071a5a120a072a051723071207210) = box30328_31_gram79_run0 :=
  box30328_31_gram79_run0_eq

private def box30328_31_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram79_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram79_left : Option (Grid 12) := box30328_31_gram79_leftRows.map Grid.ofRows
private theorem box30328_31_gram79_left_eq : splitChild? row30328Orientation.signs box30328_31_gram79_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram79_left := by decide +kernel

private def box30328_31_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram79_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram79_right : Option (Grid 12) := box30328_31_gram79_rightRows.map Grid.ofRows
private theorem box30328_31_gram79_right_eq : splitChild? row30328Orientation.signs box30328_31_gram79_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram79_right := by decide +kernel

private def box30328_31_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram79_left.bind (run row30328Orientation.signs 13 0xb073b3a771a5b05274b1a051a370a8b572b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_31_gram80_run0 : Option (Grid 12) := box30328_31_gram80_run0Rows.map Grid.ofRows
private theorem box30328_31_gram80_run0_eq : (box30328_31_gram79_left.bind (run row30328Orientation.signs 13 0xb073b3a771a5b05274b1a051a370a8b572b5a1b5b2a571a5ba75)) = box30328_31_gram80_run0 := by decide +kernel

private theorem box30328_31_gram80_run : box30328_31_gram79_left.bind (run row30328Orientation.signs 13 0xb073b3a771a5b05274b1a051a370a8b572b5a1b5b2a571a5ba75) = box30328_31_gram80_run0 :=
  box30328_31_gram80_run0_eq

private def box30328_31_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram80_run0 0 0 0 7 (92051113150987) false).map Grid.toRows)
private def box30328_31_gram80_left : Option (Grid 12) := box30328_31_gram80_leftRows.map Grid.ofRows
private theorem box30328_31_gram80_left_eq : splitChild? row30328Orientation.signs box30328_31_gram80_run0 0 0 0 7 (92051113150987) false = box30328_31_gram80_left := by decide +kernel

private def box30328_31_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram80_run0 0 0 0 7 (92051113150987) true).map Grid.toRows)
private def box30328_31_gram80_right : Option (Grid 12) := box30328_31_gram80_rightRows.map Grid.ofRows
private theorem box30328_31_gram80_right_eq : splitChild? row30328Orientation.signs box30328_31_gram80_run0 0 0 0 7 (92051113150987) true = box30328_31_gram80_right := by decide +kernel

private def box30328_31_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram80_left.bind (run row30328Orientation.signs 32 0x63b882b6748386538732653263b843b886536532b41063b882b68653403163b843b8865371305320312086baa8538253a3726372b3708230531072103210807387533170312053b731b765b0b3a0a372a0726072b071327071207210))).map Grid.toRows)
private def box30328_31_gram81_run0 : Option (Grid 12) := box30328_31_gram81_run0Rows.map Grid.ofRows
private theorem box30328_31_gram81_run0_eq : (box30328_31_gram80_left.bind (run row30328Orientation.signs 32 0x63b882b6748386538732653263b843b886536532b41063b882b68653403163b843b8865371305320312086baa8538253a3726372b3708230531072103210807387533170312053b731b765b0b3a0a372a0726072b071327071207210)) = box30328_31_gram81_run0 := by decide +kernel

private def box30328_31_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram81_run0.bind (run row30328Orientation.signs 14 0x63b882b6748386538732653263b843b886536532b41063b882b68653))).map Grid.toRows)
private def box30328_31_gram81_run32 : Option (Grid 12) := box30328_31_gram81_run32Rows.map Grid.ofRows
private theorem box30328_31_gram81_run32_eq : (box30328_31_gram81_run0.bind (run row30328Orientation.signs 14 0x63b882b6748386538732653263b843b886536532b41063b882b68653)) = box30328_31_gram81_run32 := by decide +kernel

private theorem box30328_31_gram81_run : box30328_31_gram80_left.bind (run row30328Orientation.signs 46 0x63b882b6748386538732653263b843b886536532b41063b882b68653403163b843b8865371305320312086baa8538253a3726372b3708230531072103210807387533170312053b731b765b0b3a0a372a0726072b071327071207210) = box30328_31_gram81_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x63b882b6748386538732653263b843b886536532b41063b882b68653403163b843b8865371305320312086baa8538253a3726372b3708230531072103210807387533170312053b731b765b0b3a0a372a0726072b071327071207210 box30328_31_gram81_run0_eq (box30328_31_gram81_run32_eq)

private def box30328_31_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram81_run32 0 0 0 5 (103255660246078) false).map Grid.toRows)
private def box30328_31_gram81_left : Option (Grid 12) := box30328_31_gram81_leftRows.map Grid.ofRows
private theorem box30328_31_gram81_left_eq : splitChild? row30328Orientation.signs box30328_31_gram81_run32 0 0 0 5 (103255660246078) false = box30328_31_gram81_left := by decide +kernel

private def box30328_31_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram81_run32 0 0 0 5 (103255660246078) true).map Grid.toRows)
private def box30328_31_gram81_right : Option (Grid 12) := box30328_31_gram81_rightRows.map Grid.ofRows
private theorem box30328_31_gram81_right_eq : splitChild? row30328Orientation.signs box30328_31_gram81_run32 0 0 0 5 (103255660246078) true = box30328_31_gram81_right := by decide +kernel

private def box30328_31_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram81_left.bind (run row30328Orientation.signs 32 0x764164a9617474a2748261728732a632a432427164a963b882b68653a25374a274824382a37263728732a6326532a4324271423174807130532031207210321063b882b674838653a2538253805343a24382a3726372805287326532423140317130532031207210321063b882b68653a25321505320))).map Grid.toRows)
private def box30328_31_gram82_run0 : Option (Grid 12) := box30328_31_gram82_run0Rows.map Grid.ofRows
private theorem box30328_31_gram82_run0_eq : (box30328_31_gram81_left.bind (run row30328Orientation.signs 32 0x764164a9617474a2748261728732a632a432427164a963b882b68653a25374a274824382a37263728732a6326532a4324271423174807130532031207210321063b882b674838653a2538253805343a24382a3726372805287326532423140317130532031207210321063b882b68653a25321505320)) = box30328_31_gram82_run0 := by decide +kernel

private def box30328_31_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram82_run0.bind (run row30328Orientation.signs 27 0x764164a9617474a2748261728732a632a432427164a963b882b68653a25374a274824382a37263728732a6326532a432427142317480))).map Grid.toRows)
private def box30328_31_gram82_run32 : Option (Grid 12) := box30328_31_gram82_run32Rows.map Grid.ofRows
private theorem box30328_31_gram82_run32_eq : (box30328_31_gram82_run0.bind (run row30328Orientation.signs 27 0x764164a9617474a2748261728732a632a432427164a963b882b68653a25374a274824382a37263728732a6326532a432427142317480)) = box30328_31_gram82_run32 := by decide +kernel

private theorem box30328_31_gram82_run : box30328_31_gram81_left.bind (run row30328Orientation.signs 59 0x764164a9617474a2748261728732a632a432427164a963b882b68653a25374a274824382a37263728732a6326532a4324271423174807130532031207210321063b882b674838653a2538253805343a24382a3726372805287326532423140317130532031207210321063b882b68653a25321505320) = box30328_31_gram82_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x764164a9617474a2748261728732a632a432427164a963b882b68653a25374a274824382a37263728732a6326532a4324271423174807130532031207210321063b882b674838653a2538253805343a24382a3726372805287326532423140317130532031207210321063b882b68653a25321505320 box30328_31_gram82_run0_eq (box30328_31_gram82_run32_eq)

def box30328_31_gram82 : Tree 12 := .close 59 0x764164a9617474a2748261728732a632a432427164a963b882b68653a25374a274824382a37263728732a6326532a4324271423174807130532031207210321063b882b674838653a2538253805343a24382a3726372805287326532423140317130532031207210321063b882b68653a25321505320
private theorem box30328_31_gram82_checked : box30328_31_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram81_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram82_run (by decide +kernel)

private def box30328_31_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram81_right.bind (run row30328Orientation.signs 32 0x43a243624271746164a963b84276a6948653a25374a26532a4326471427164a9427674a274824382a37261728732a432427164a963b882b68653a253825374a24382a37263726532a4327432427142317130532031207210321063b882b68653a25374824382a3726372873265327432427142317130532031207210321063b882b674838653438287326532427142312150))).map Grid.toRows)
private def box30328_31_gram83_run0 : Option (Grid 12) := box30328_31_gram83_run0Rows.map Grid.ofRows
private theorem box30328_31_gram83_run0_eq : (box30328_31_gram81_right.bind (run row30328Orientation.signs 32 0x43a243624271746164a963b84276a6948653a25374a26532a4326471427164a9427674a274824382a37261728732a432427164a963b882b68653a253825374a24382a37263726532a4327432427142317130532031207210321063b882b68653a25374824382a3726372873265327432427142317130532031207210321063b882b674838653438287326532427142312150)) = box30328_31_gram83_run0 := by decide +kernel

private def box30328_31_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram83_run0.bind (run row30328Orientation.signs 32 0x43a243624271746164a963b84276a6948653a25374a26532a4326471427164a9427674a274824382a37261728732a432427164a963b882b68653a253825374a24382a37263726532a4327432427142317130))).map Grid.toRows)
private def box30328_31_gram83_run32 : Option (Grid 12) := box30328_31_gram83_run32Rows.map Grid.ofRows
private theorem box30328_31_gram83_run32_eq : (box30328_31_gram83_run0.bind (run row30328Orientation.signs 32 0x43a243624271746164a963b84276a6948653a25374a26532a4326471427164a9427674a274824382a37261728732a432427164a963b882b68653a253825374a24382a37263726532a4327432427142317130)) = box30328_31_gram83_run32 := by decide +kernel

private def box30328_31_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram83_run32.bind (run row30328Orientation.signs 9 0x43a243624271746164a963b84276a6948653))).map Grid.toRows)
private def box30328_31_gram83_run64 : Option (Grid 12) := box30328_31_gram83_run64Rows.map Grid.ofRows
private theorem box30328_31_gram83_run64_eq : (box30328_31_gram83_run32.bind (run row30328Orientation.signs 9 0x43a243624271746164a963b84276a6948653)) = box30328_31_gram83_run64 := by decide +kernel

private theorem box30328_31_gram83_run : box30328_31_gram81_right.bind (run row30328Orientation.signs 73 0x43a243624271746164a963b84276a6948653a25374a26532a4326471427164a9427674a274824382a37261728732a432427164a963b882b68653a253825374a24382a37263726532a4327432427142317130532031207210321063b882b68653a25374824382a3726372873265327432427142317130532031207210321063b882b674838653438287326532427142312150) = box30328_31_gram83_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x43a243624271746164a963b84276a6948653a25374a26532a4326471427164a9427674a274824382a37261728732a432427164a963b882b68653a253825374a24382a37263726532a4327432427142317130532031207210321063b882b68653a25374824382a3726372873265327432427142317130532031207210321063b882b674838653438287326532427142312150 box30328_31_gram83_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x43a243624271746164a963b84276a6948653a25374a26532a4326471427164a9427674a274824382a37261728732a432427164a963b882b68653a253825374a24382a37263726532a4327432427142317130 box30328_31_gram83_run32_eq (box30328_31_gram83_run64_eq))

def box30328_31_gram83 : Tree 12 := .close 73 0x43a243624271746164a963b84276a6948653a25374a26532a4326471427164a9427674a274824382a37261728732a432427164a963b882b68653a253825374a24382a37263726532a4327432427142317130532031207210321063b882b68653a25374824382a3726372873265327432427142317130532031207210321063b882b674838653438287326532427142312150
private theorem box30328_31_gram83_checked : box30328_31_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram81_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram83_run (by decide +kernel)

def box30328_31_gram81 : Tree 12 := .split 46 0x63b882b6748386538732653263b843b886536532b41063b882b68653403163b843b8865371305320312086baa8538253a3726372b3708230531072103210807387533170312053b731b765b0b3a0a372a0726072b071327071207210 0 5 (103255660246078) box30328_31_gram82 box30328_31_gram83
private theorem box30328_31_gram81_checked : box30328_31_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram80_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram81_run box30328_31_gram81_left_eq box30328_31_gram81_right_eq box30328_31_gram82_checked box30328_31_gram83_checked

private def box30328_31_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram80_right.bind (run row30328Orientation.signs 32 0x827643a2748243828672873242714231827643a274824382867287324271423174808276438286728052873242314031827674834382867287324271423143b882768732b4108276748386728732403143b8827680538672a372873282b680738653825387326532321063b886538253637265b0865082307130632053203120321072b5807387536072605265b0b3703170b25053207210321053b731b7b0736072b3a0712031206572a372a072327072307210))).map Grid.toRows)
private def box30328_31_gram84_run0 : Option (Grid 12) := box30328_31_gram84_run0Rows.map Grid.ofRows
private theorem box30328_31_gram84_run0_eq : (box30328_31_gram80_right.bind (run row30328Orientation.signs 32 0x827643a2748243828672873242714231827643a274824382867287324271423174808276438286728052873242314031827674834382867287324271423143b882768732b4108276748386728732403143b8827680538672a372873282b680738653825387326532321063b886538253637265b0865082307130632053203120321072b5807387536072605265b0b3703170b25053207210321053b731b7b0736072b3a0712031206572a372a072327072307210)) = box30328_31_gram84_run0 := by decide +kernel

private def box30328_31_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram84_run0.bind (run row30328Orientation.signs 32 0x827643a2748243828672873242714231827643a274824382867287324271423174808276438286728052873242314031827674834382867287324271423143b882768732b4108276748386728732403143b8827680538672a372873282b680738653825387326532321063b886538253637265b0))).map Grid.toRows)
private def box30328_31_gram84_run32 : Option (Grid 12) := box30328_31_gram84_run32Rows.map Grid.ofRows
private theorem box30328_31_gram84_run32_eq : (box30328_31_gram84_run0.bind (run row30328Orientation.signs 32 0x827643a2748243828672873242714231827643a274824382867287324271423174808276438286728052873242314031827674834382867287324271423143b882768732b4108276748386728732403143b8827680538672a372873282b680738653825387326532321063b886538253637265b0)) = box30328_31_gram84_run32 := by decide +kernel

private def box30328_31_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram84_run32.bind (run row30328Orientation.signs 26 0x827643a2748243828672873242714231827643a27482438286728732427142317480827643828672805287324231403182767483))).map Grid.toRows)
private def box30328_31_gram84_run64 : Option (Grid 12) := box30328_31_gram84_run64Rows.map Grid.ofRows
private theorem box30328_31_gram84_run64_eq : (box30328_31_gram84_run32.bind (run row30328Orientation.signs 26 0x827643a2748243828672873242714231827643a27482438286728732427142317480827643828672805287324231403182767483)) = box30328_31_gram84_run64 := by decide +kernel

private theorem box30328_31_gram84_run : box30328_31_gram80_right.bind (run row30328Orientation.signs 90 0x827643a2748243828672873242714231827643a274824382867287324271423174808276438286728052873242314031827674834382867287324271423143b882768732b4108276748386728732403143b8827680538672a372873282b680738653825387326532321063b886538253637265b0865082307130632053203120321072b5807387536072605265b0b3703170b25053207210321053b731b7b0736072b3a0712031206572a372a072327072307210) = box30328_31_gram84_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x827643a2748243828672873242714231827643a274824382867287324271423174808276438286728052873242314031827674834382867287324271423143b882768732b4108276748386728732403143b8827680538672a372873282b680738653825387326532321063b886538253637265b0865082307130632053203120321072b5807387536072605265b0b3703170b25053207210321053b731b7b0736072b3a0712031206572a372a072327072307210 box30328_31_gram84_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x827643a2748243828672873242714231827643a274824382867287324271423174808276438286728052873242314031827674834382867287324271423143b882768732b4108276748386728732403143b8827680538672a372873282b680738653825387326532321063b886538253637265b0 box30328_31_gram84_run32_eq (box30328_31_gram84_run64_eq))

private def box30328_31_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram84_run64 0 0 0 5 (103255660246078) false).map Grid.toRows)
private def box30328_31_gram84_left : Option (Grid 12) := box30328_31_gram84_leftRows.map Grid.ofRows
private theorem box30328_31_gram84_left_eq : splitChild? row30328Orientation.signs box30328_31_gram84_run64 0 0 0 5 (103255660246078) false = box30328_31_gram84_left := by decide +kernel

private def box30328_31_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram84_run64 0 0 0 5 (103255660246078) true).map Grid.toRows)
private def box30328_31_gram84_right : Option (Grid 12) := box30328_31_gram84_rightRows.map Grid.ofRows
private theorem box30328_31_gram84_right_eq : splitChild? row30328Orientation.signs box30328_31_gram84_run64 0 0 0 5 (103255660246078) true = box30328_31_gram84_right := by decide +kernel

private def box30328_31_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram84_left.bind (run row30328Orientation.signs 32 0x704374a243a2a372436240317210321064a963b84276a69442a3a25374a243a2438286726472a3728732a43242717130532031207210321064a98276a253825374a27482438286728732a4324271423121505320))).map Grid.toRows)
private def box30328_31_gram85_run0 : Option (Grid 12) := box30328_31_gram85_run0Rows.map Grid.ofRows
private theorem box30328_31_gram85_run0_eq : (box30328_31_gram84_left.bind (run row30328Orientation.signs 32 0x704374a243a2a372436240317210321064a963b84276a69442a3a25374a243a2438286726472a3728732a43242717130532031207210321064a98276a253825374a27482438286728732a4324271423121505320)) = box30328_31_gram85_run0 := by decide +kernel

private def box30328_31_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram85_run0.bind (run row30328Orientation.signs 10 0x704374a243a2a372436240317210321064a963b8))).map Grid.toRows)
private def box30328_31_gram85_run32 : Option (Grid 12) := box30328_31_gram85_run32Rows.map Grid.ofRows
private theorem box30328_31_gram85_run32_eq : (box30328_31_gram85_run0.bind (run row30328Orientation.signs 10 0x704374a243a2a372436240317210321064a963b8)) = box30328_31_gram85_run32 := by decide +kernel

private theorem box30328_31_gram85_run : box30328_31_gram84_left.bind (run row30328Orientation.signs 42 0x704374a243a2a372436240317210321064a963b84276a69442a3a25374a243a2438286726472a3728732a43242717130532031207210321064a98276a253825374a27482438286728732a4324271423121505320) = box30328_31_gram85_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x704374a243a2a372436240317210321064a963b84276a69442a3a25374a243a2438286726472a3728732a43242717130532031207210321064a98276a253825374a27482438286728732a4324271423121505320 box30328_31_gram85_run0_eq (box30328_31_gram85_run32_eq)

def box30328_31_gram85 : Tree 12 := .close 42 0x704374a243a2a372436240317210321064a963b84276a69442a3a25374a243a2438286726472a3728732a43242717130532031207210321064a98276a253825374a27482438286728732a4324271423121505320
private theorem box30328_31_gram85_checked : box30328_31_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram84_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram85_run (by decide +kernel)

private def box30328_31_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram84_right.bind (run row30328Orientation.signs 32 0x704374a243a2a372436264a963b8a69442a34263a25343a243828672a37263728732a43264324271713053203120321064a963b8827672b574a243a27482438286728732a432427142314031b2502150))).map Grid.toRows)
private def box30328_31_gram86_run0 : Option (Grid 12) := box30328_31_gram86_run0Rows.map Grid.ofRows
private theorem box30328_31_gram86_run0_eq : (box30328_31_gram84_right.bind (run row30328Orientation.signs 32 0x704374a243a2a372436264a963b8a69442a34263a25343a243828672a37263728732a43264324271713053203120321064a963b8827672b574a243a27482438286728732a432427142314031b2502150)) = box30328_31_gram86_run0 := by decide +kernel

private def box30328_31_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram86_run0.bind (run row30328Orientation.signs 8 0x704374a243a2a372436264a963b8a694))).map Grid.toRows)
private def box30328_31_gram86_run32 : Option (Grid 12) := box30328_31_gram86_run32Rows.map Grid.ofRows
private theorem box30328_31_gram86_run32_eq : (box30328_31_gram86_run0.bind (run row30328Orientation.signs 8 0x704374a243a2a372436264a963b8a694)) = box30328_31_gram86_run32 := by decide +kernel

private theorem box30328_31_gram86_run : box30328_31_gram84_right.bind (run row30328Orientation.signs 40 0x704374a243a2a372436264a963b8a69442a34263a25343a243828672a37263728732a43264324271713053203120321064a963b8827672b574a243a27482438286728732a432427142314031b2502150) = box30328_31_gram86_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x704374a243a2a372436264a963b8a69442a34263a25343a243828672a37263728732a43264324271713053203120321064a963b8827672b574a243a27482438286728732a432427142314031b2502150 box30328_31_gram86_run0_eq (box30328_31_gram86_run32_eq)

def box30328_31_gram86 : Tree 12 := .close 40 0x704374a243a2a372436264a963b8a69442a34263a25343a243828672a37263728732a43264324271713053203120321064a963b8827672b574a243a27482438286728732a432427142314031b2502150
private theorem box30328_31_gram86_checked : box30328_31_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram84_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram86_run (by decide +kernel)

def box30328_31_gram84 : Tree 12 := .split 90 0x827643a2748243828672873242714231827643a274824382867287324271423174808276438286728052873242314031827674834382867287324271423143b882768732b4108276748386728732403143b8827680538672a372873282b680738653825387326532321063b886538253637265b0865082307130632053203120321072b5807387536072605265b0b3703170b25053207210321053b731b7b0736072b3a0712031206572a372a072327072307210 0 5 (103255660246078) box30328_31_gram85 box30328_31_gram86
private theorem box30328_31_gram84_checked : box30328_31_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram80_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram84_run box30328_31_gram84_left_eq box30328_31_gram84_right_eq box30328_31_gram85_checked box30328_31_gram86_checked

def box30328_31_gram80 : Tree 12 := .split 13 0xb073b3a771a5b05274b1a051a370a8b572b5a1b5b2a571a5ba75 0 7 (92051113150987) box30328_31_gram81 box30328_31_gram84
private theorem box30328_31_gram80_checked : box30328_31_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram79_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram80_run box30328_31_gram80_left_eq box30328_31_gram80_right_eq box30328_31_gram81_checked box30328_31_gram84_checked

private def box30328_31_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram79_right.bind (run row30328Orientation.signs 32 0xa28442a342634382a842a832a432427164a9827674a27482438286728732a632a4324271748063b8827674838073a8538653a2538253805343a2a37287326532427142314031823053207210321063b843b882b6b375807387538653a253a372637265b0713053203120b4107410321053b7607274b1b0714031b3a0317071203120721031b7b3a772b571a56572a372a172a072b052b271a051327071207210b0a7a8b572b5b2a571a5ba75a1207120))).map Grid.toRows)
private def box30328_31_gram87_run0 : Option (Grid 12) := box30328_31_gram87_run0Rows.map Grid.ofRows
private theorem box30328_31_gram87_run0_eq : (box30328_31_gram79_right.bind (run row30328Orientation.signs 32 0xa28442a342634382a842a832a432427164a9827674a27482438286728732a632a4324271748063b8827674838073a8538653a2538253805343a2a37287326532427142314031823053207210321063b843b882b6b375807387538653a253a372637265b0713053203120b4107410321053b7607274b1b0714031b3a0317071203120721031b7b3a772b571a56572a372a172a072b052b271a051327071207210b0a7a8b572b5b2a571a5ba75a1207120)) = box30328_31_gram87_run0 := by decide +kernel

private def box30328_31_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram87_run0.bind (run row30328Orientation.signs 32 0xa28442a342634382a842a832a432427164a9827674a27482438286728732a632a4324271748063b8827674838073a8538653a2538253805343a2a37287326532427142314031823053207210321063b843b882b6b375807387538653a253a372637265b0713053203120b41074103210))).map Grid.toRows)
private def box30328_31_gram87_run32 : Option (Grid 12) := box30328_31_gram87_run32Rows.map Grid.ofRows
private theorem box30328_31_gram87_run32_eq : (box30328_31_gram87_run0.bind (run row30328Orientation.signs 32 0xa28442a342634382a842a832a432427164a9827674a27482438286728732a632a4324271748063b8827674838073a8538653a2538253805343a2a37287326532427142314031823053207210321063b843b882b6b375807387538653a253a372637265b0713053203120b41074103210)) = box30328_31_gram87_run32 := by decide +kernel

private def box30328_31_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram87_run32.bind (run row30328Orientation.signs 24 0xa28442a342634382a842a832a432427164a9827674a27482438286728732a632a4324271748063b8827674838073a853))).map Grid.toRows)
private def box30328_31_gram87_run64 : Option (Grid 12) := box30328_31_gram87_run64Rows.map Grid.ofRows
private theorem box30328_31_gram87_run64_eq : (box30328_31_gram87_run32.bind (run row30328Orientation.signs 24 0xa28442a342634382a842a832a432427164a9827674a27482438286728732a632a4324271748063b8827674838073a853)) = box30328_31_gram87_run64 := by decide +kernel

private theorem box30328_31_gram87_run : box30328_31_gram79_right.bind (run row30328Orientation.signs 88 0xa28442a342634382a842a832a432427164a9827674a27482438286728732a632a4324271748063b8827674838073a8538653a2538253805343a2a37287326532427142314031823053207210321063b843b882b6b375807387538653a253a372637265b0713053203120b4107410321053b7607274b1b0714031b3a0317071203120721031b7b3a772b571a56572a372a172a072b052b271a051327071207210b0a7a8b572b5b2a571a5ba75a1207120) = box30328_31_gram87_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0xa28442a342634382a842a832a432427164a9827674a27482438286728732a632a4324271748063b8827674838073a8538653a2538253805343a2a37287326532427142314031823053207210321063b843b882b6b375807387538653a253a372637265b0713053203120b4107410321053b7607274b1b0714031b3a0317071203120721031b7b3a772b571a56572a372a172a072b052b271a051327071207210b0a7a8b572b5b2a571a5ba75a1207120 box30328_31_gram87_run0_eq (run_from_eq row30328Orientation.signs 32 24 0xa28442a342634382a842a832a432427164a9827674a27482438286728732a632a4324271748063b8827674838073a8538653a2538253805343a2a37287326532427142314031823053207210321063b843b882b6b375807387538653a253a372637265b0713053203120b41074103210 box30328_31_gram87_run32_eq (box30328_31_gram87_run64_eq))

def box30328_31_gram87 : Tree 12 := .close 88 0xa28442a342634382a842a832a432427164a9827674a27482438286728732a632a4324271748063b8827674838073a8538653a2538253805343a2a37287326532427142314031823053207210321063b843b882b6b375807387538653a253a372637265b0713053203120b4107410321053b7607274b1b0714031b3a0317071203120721031b7b3a772b571a56572a372a172a072b052b271a051327071207210b0a7a8b572b5b2a571a5ba75a1207120
private theorem box30328_31_gram87_checked : box30328_31_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram79_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram87_run (by decide +kernel)

def box30328_31_gram79 : Tree 12 := .split 9 0xa072721071a5a120a072a051723071207210 5 7 (-199853574764677) box30328_31_gram80 box30328_31_gram87
private theorem box30328_31_gram79_checked : box30328_31_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram73_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram79_run box30328_31_gram79_left_eq box30328_31_gram79_right_eq box30328_31_gram80_checked box30328_31_gram87_checked

def box30328_31_gram73 : Tree 12 := .split 2 0x42512150 0 7 (86448839603442) box30328_31_gram74 box30328_31_gram79
theorem box30328_31_gram73_checked : box30328_31_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram72_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram73_run box30328_31_gram73_left_eq box30328_31_gram73_right_eq box30328_31_gram74_checked box30328_31_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

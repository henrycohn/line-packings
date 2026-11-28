module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram10_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_18_gram11_run0 : Option (Grid 12) := box30328_18_gram11_run0Rows.map Grid.ofRows
private theorem box30328_18_gram11_run0_eq : (box30328_18_gram10_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram11_run0 := by decide +kernel

private theorem box30328_18_gram11_run : box30328_18_gram10_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram11_run0 :=
  box30328_18_gram11_run0_eq

private def box30328_18_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram11_run0 0 0 0 7 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram11_left : Option (Grid 12) := box30328_18_gram11_leftRows.map Grid.ofRows
private theorem box30328_18_gram11_left_eq : splitChild? row30328Orientation.signs box30328_18_gram11_run0 0 0 0 7 (92309950884086) false = box30328_18_gram11_left := by decide +kernel

private def box30328_18_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram11_run0 0 0 0 7 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram11_right : Option (Grid 12) := box30328_18_gram11_rightRows.map Grid.ofRows
private theorem box30328_18_gram11_right_eq : splitChild? row30328Orientation.signs box30328_18_gram11_run0 0 0 0 7 (92309950884086) true = box30328_18_gram11_right := by decide +kernel

private def box30328_18_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram11_left.bind (run row30328Orientation.signs 1 0x7250))).map Grid.toRows)
private def box30328_18_gram12_run0 : Option (Grid 12) := box30328_18_gram12_run0Rows.map Grid.ofRows
private theorem box30328_18_gram12_run0_eq : (box30328_18_gram11_left.bind (run row30328Orientation.signs 1 0x7250)) = box30328_18_gram12_run0 := by decide +kernel

private theorem box30328_18_gram12_run : box30328_18_gram11_left.bind (run row30328Orientation.signs 1 0x7250) = box30328_18_gram12_run0 :=
  box30328_18_gram12_run0_eq

private def box30328_18_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram12_run0 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram12_left : Option (Grid 12) := box30328_18_gram12_leftRows.map Grid.ofRows
private theorem box30328_18_gram12_left_eq : splitChild? row30328Orientation.signs box30328_18_gram12_run0 0 0 5 7 (-185923450892641) false = box30328_18_gram12_left := by decide +kernel

private def box30328_18_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram12_run0 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram12_right : Option (Grid 12) := box30328_18_gram12_rightRows.map Grid.ofRows
private theorem box30328_18_gram12_right_eq : splitChild? row30328Orientation.signs box30328_18_gram12_run0 0 0 5 7 (-185923450892641) true = box30328_18_gram12_right := by decide +kernel

private def box30328_18_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram12_left.bind (run row30328Orientation.signs 30 0xa075a072a05150b772b570b5b052b271b0717120721072b571a5b073b3a2a372b2713270a1207120721071a5a072a051721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_18_gram13_run0 : Option (Grid 12) := box30328_18_gram13_run0Rows.map Grid.ofRows
private theorem box30328_18_gram13_run0_eq : (box30328_18_gram12_left.bind (run row30328Orientation.signs 30 0xa075a072a05150b772b570b5b052b271b0717120721072b571a5b073b3a2a372b2713270a1207120721071a5a072a051721072b5a1b5b2a571a5ba75)) = box30328_18_gram13_run0 := by decide +kernel

private theorem box30328_18_gram13_run : box30328_18_gram12_left.bind (run row30328Orientation.signs 30 0xa075a072a05150b772b570b5b052b271b0717120721072b571a5b073b3a2a372b2713270a1207120721071a5a072a051721072b5a1b5b2a571a5ba75) = box30328_18_gram13_run0 :=
  box30328_18_gram13_run0_eq

def box30328_18_gram13 : Tree 12 := .close 30 0xa075a072a05150b772b570b5b052b271b0717120721072b571a5b073b3a2a372b2713270a1207120721071a5a072a051721072b5a1b5b2a571a5ba75
private theorem box30328_18_gram13_checked : box30328_18_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram12_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram13_run (by decide +kernel)

private def box30328_18_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram12_right.bind (run row30328Orientation.signs 9 0x507171507120721072b5b2a571a5ba757120))).map Grid.toRows)
private def box30328_18_gram14_run0 : Option (Grid 12) := box30328_18_gram14_run0Rows.map Grid.ofRows
private theorem box30328_18_gram14_run0_eq : (box30328_18_gram12_right.bind (run row30328Orientation.signs 9 0x507171507120721072b5b2a571a5ba757120)) = box30328_18_gram14_run0 := by decide +kernel

private theorem box30328_18_gram14_run : box30328_18_gram12_right.bind (run row30328Orientation.signs 9 0x507171507120721072b5b2a571a5ba757120) = box30328_18_gram14_run0 :=
  box30328_18_gram14_run0_eq

def box30328_18_gram14 : Tree 12 := .close 9 0x507171507120721072b5b2a571a5ba757120
private theorem box30328_18_gram14_checked : box30328_18_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram12_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram14_run (by decide +kernel)

def box30328_18_gram12 : Tree 12 := .split 1 0x7250 5 7 (-185923450892641) box30328_18_gram13 box30328_18_gram14
private theorem box30328_18_gram12_checked : box30328_18_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram11_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram12_run box30328_18_gram12_left_eq box30328_18_gram12_right_eq box30328_18_gram13_checked box30328_18_gram14_checked

private def box30328_18_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram11_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_18_gram15_run0 : Option (Grid 12) := box30328_18_gram15_run0Rows.map Grid.ofRows
private theorem box30328_18_gram15_run0_eq : (box30328_18_gram11_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_18_gram15_run0 := by decide +kernel

private theorem box30328_18_gram15_run : box30328_18_gram11_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_18_gram15_run0 :=
  box30328_18_gram15_run0_eq

private def box30328_18_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram15_run0 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram15_left : Option (Grid 12) := box30328_18_gram15_leftRows.map Grid.ofRows
private theorem box30328_18_gram15_left_eq : splitChild? row30328Orientation.signs box30328_18_gram15_run0 0 0 5 7 (-185923450892641) false = box30328_18_gram15_left := by decide +kernel

private def box30328_18_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram15_run0 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram15_right : Option (Grid 12) := box30328_18_gram15_rightRows.map Grid.ofRows
private theorem box30328_18_gram15_right_eq : splitChild? row30328Orientation.signs box30328_18_gram15_run0 0 0 5 7 (-185923450892641) true = box30328_18_gram15_right := by decide +kernel

private def box30328_18_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram15_left.bind (run row30328Orientation.signs 8 0x71a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram16_run0 : Option (Grid 12) := box30328_18_gram16_run0Rows.map Grid.ofRows
private theorem box30328_18_gram16_run0_eq : (box30328_18_gram15_left.bind (run row30328Orientation.signs 8 0x71a5b052a051712072b5a1b5b2a5ba75)) = box30328_18_gram16_run0 := by decide +kernel

private theorem box30328_18_gram16_run : box30328_18_gram15_left.bind (run row30328Orientation.signs 8 0x71a5b052a051712072b5a1b5b2a5ba75) = box30328_18_gram16_run0 :=
  box30328_18_gram16_run0_eq

private def box30328_18_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram16_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram16_left : Option (Grid 12) := box30328_18_gram16_leftRows.map Grid.ofRows
private theorem box30328_18_gram16_left_eq : splitChild? row30328Orientation.signs box30328_18_gram16_run0 0 0 0 7 (103808708221115) false = box30328_18_gram16_left := by decide +kernel

private def box30328_18_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram16_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram16_right : Option (Grid 12) := box30328_18_gram16_rightRows.map Grid.ofRows
private theorem box30328_18_gram16_right_eq : splitChild? row30328Orientation.signs box30328_18_gram16_run0 0 0 0 7 (103808708221115) true = box30328_18_gram16_right := by decide +kernel

private def box30328_18_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram16_left.bind (run row30328Orientation.signs 32 0x217442a37483428374a243a24382a3728732a43242717480713082768765658374834283807372638653a2538253a3726372873276326532403153203120321063b843b882b686b0b3708650213053b7b073805374b165b0b3a031705320712031207210321053b731b771a5b0736072b052a051b3a0a12071203120b210b073b3a2a372a07232707210))).map Grid.toRows)
private def box30328_18_gram17_run0 : Option (Grid 12) := box30328_18_gram17_run0Rows.map Grid.ofRows
private theorem box30328_18_gram17_run0_eq : (box30328_18_gram16_left.bind (run row30328Orientation.signs 32 0x217442a37483428374a243a24382a3728732a43242717480713082768765658374834283807372638653a2538253a3726372873276326532403153203120321063b843b882b686b0b3708650213053b7b073805374b165b0b3a031705320712031207210321053b731b771a5b0736072b052a051b3a0a12071203120b210b073b3a2a372a07232707210)) = box30328_18_gram17_run0 := by decide +kernel

private def box30328_18_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram17_run0.bind (run row30328Orientation.signs 32 0x217442a37483428374a243a24382a3728732a43242717480713082768765658374834283807372638653a2538253a3726372873276326532403153203120321063b843b882b686b0b370))).map Grid.toRows)
private def box30328_18_gram17_run32 : Option (Grid 12) := box30328_18_gram17_run32Rows.map Grid.ofRows
private theorem box30328_18_gram17_run32_eq : (box30328_18_gram17_run0.bind (run row30328Orientation.signs 32 0x217442a37483428374a243a24382a3728732a43242717480713082768765658374834283807372638653a2538253a3726372873276326532403153203120321063b843b882b686b0b370)) = box30328_18_gram17_run32 := by decide +kernel

private def box30328_18_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram17_run32.bind (run row30328Orientation.signs 5 0x217442a37483428374a2))).map Grid.toRows)
private def box30328_18_gram17_run64 : Option (Grid 12) := box30328_18_gram17_run64Rows.map Grid.ofRows
private theorem box30328_18_gram17_run64_eq : (box30328_18_gram17_run32.bind (run row30328Orientation.signs 5 0x217442a37483428374a2)) = box30328_18_gram17_run64 := by decide +kernel

private theorem box30328_18_gram17_run : box30328_18_gram16_left.bind (run row30328Orientation.signs 69 0x217442a37483428374a243a24382a3728732a43242717480713082768765658374834283807372638653a2538253a3726372873276326532403153203120321063b843b882b686b0b3708650213053b7b073805374b165b0b3a031705320712031207210321053b731b771a5b0736072b052a051b3a0a12071203120b210b073b3a2a372a07232707210) = box30328_18_gram17_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x217442a37483428374a243a24382a3728732a43242717480713082768765658374834283807372638653a2538253a3726372873276326532403153203120321063b843b882b686b0b3708650213053b7b073805374b165b0b3a031705320712031207210321053b731b771a5b0736072b052a051b3a0a12071203120b210b073b3a2a372a07232707210 box30328_18_gram17_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x217442a37483428374a243a24382a3728732a43242717480713082768765658374834283807372638653a2538253a3726372873276326532403153203120321063b843b882b686b0b370 box30328_18_gram17_run32_eq (box30328_18_gram17_run64_eq))

def box30328_18_gram17 : Tree 12 := .close 69 0x217442a37483428374a243a24382a3728732a43242717480713082768765658374834283807372638653a2538253a3726372873276326532403153203120321063b843b882b686b0b3708650213053b7b073805374b165b0b3a031705320712031207210321053b731b771a5b0736072b052a051b3a0a12071203120b210b073b3a2a372a07232707210
private theorem box30328_18_gram17_checked : box30328_18_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram16_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram17_run (by decide +kernel)

private def box30328_18_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram16_right.bind (run row30328Orientation.signs 32 0x50868576807687656583607386538053637260728732763285326532726076305320321063b88276607372638653873265b063703150873053203120321063b853b782b680b631a5b0738653a37260726352605265b0b37053203120321053b731b772b571a5b073b052b3a06370a12071203120b210b073b3a2a3726372a072607232707230))).map Grid.toRows)
private def box30328_18_gram18_run0 : Option (Grid 12) := box30328_18_gram18_run0Rows.map Grid.ofRows
private theorem box30328_18_gram18_run0_eq : (box30328_18_gram16_right.bind (run row30328Orientation.signs 32 0x50868576807687656583607386538053637260728732763285326532726076305320321063b88276607372638653873265b063703150873053203120321063b853b782b680b631a5b0738653a37260726352605265b0b37053203120321053b731b772b571a5b073b052b3a06370a12071203120b210b073b3a2a3726372a072607232707230)) = box30328_18_gram18_run0 := by decide +kernel

private def box30328_18_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram18_run0.bind (run row30328Orientation.signs 32 0x50868576807687656583607386538053637260728732763285326532726076305320321063b88276607372638653873265b063703150873053203120321063b853b782b680b6))).map Grid.toRows)
private def box30328_18_gram18_run32 : Option (Grid 12) := box30328_18_gram18_run32Rows.map Grid.ofRows
private theorem box30328_18_gram18_run32_eq : (box30328_18_gram18_run0.bind (run row30328Orientation.signs 32 0x50868576807687656583607386538053637260728732763285326532726076305320321063b88276607372638653873265b063703150873053203120321063b853b782b680b6)) = box30328_18_gram18_run32 := by decide +kernel

private def box30328_18_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram18_run32.bind (run row30328Orientation.signs 3 0x508685768076))).map Grid.toRows)
private def box30328_18_gram18_run64 : Option (Grid 12) := box30328_18_gram18_run64Rows.map Grid.ofRows
private theorem box30328_18_gram18_run64_eq : (box30328_18_gram18_run32.bind (run row30328Orientation.signs 3 0x508685768076)) = box30328_18_gram18_run64 := by decide +kernel

private theorem box30328_18_gram18_run : box30328_18_gram16_right.bind (run row30328Orientation.signs 67 0x50868576807687656583607386538053637260728732763285326532726076305320321063b88276607372638653873265b063703150873053203120321063b853b782b680b631a5b0738653a37260726352605265b0b37053203120321053b731b772b571a5b073b052b3a06370a12071203120b210b073b3a2a3726372a072607232707230) = box30328_18_gram18_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x50868576807687656583607386538053637260728732763285326532726076305320321063b88276607372638653873265b063703150873053203120321063b853b782b680b631a5b0738653a37260726352605265b0b37053203120321053b731b772b571a5b073b052b3a06370a12071203120b210b073b3a2a3726372a072607232707230 box30328_18_gram18_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x50868576807687656583607386538053637260728732763285326532726076305320321063b88276607372638653873265b063703150873053203120321063b853b782b680b6 box30328_18_gram18_run32_eq (box30328_18_gram18_run64_eq))

def box30328_18_gram18 : Tree 12 := .close 67 0x50868576807687656583607386538053637260728732763285326532726076305320321063b88276607372638653873265b063703150873053203120321063b853b782b680b631a5b0738653a37260726352605265b0b37053203120321053b731b772b571a5b073b052b3a06370a12071203120b210b073b3a2a3726372a072607232707230
private theorem box30328_18_gram18_checked : box30328_18_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram16_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram18_run (by decide +kernel)

def box30328_18_gram16 : Tree 12 := .split 8 0x71a5b052a051712072b5a1b5b2a5ba75 0 7 (103808708221115) box30328_18_gram17 box30328_18_gram18
private theorem box30328_18_gram16_checked : box30328_18_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram15_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram16_run box30328_18_gram16_left_eq box30328_18_gram16_right_eq box30328_18_gram17_checked box30328_18_gram18_checked

private def box30328_18_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram15_right.bind (run row30328Orientation.signs 6 0x71a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram19_run0 : Option (Grid 12) := box30328_18_gram19_run0Rows.map Grid.ofRows
private theorem box30328_18_gram19_run0_eq : (box30328_18_gram15_right.bind (run row30328Orientation.signs 6 0x71a5712072b5a1b5b2a5ba75)) = box30328_18_gram19_run0 := by decide +kernel

private theorem box30328_18_gram19_run : box30328_18_gram15_right.bind (run row30328Orientation.signs 6 0x71a5712072b5a1b5b2a5ba75) = box30328_18_gram19_run0 :=
  box30328_18_gram19_run0_eq

private def box30328_18_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram19_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram19_left : Option (Grid 12) := box30328_18_gram19_leftRows.map Grid.ofRows
private theorem box30328_18_gram19_left_eq : splitChild? row30328Orientation.signs box30328_18_gram19_run0 0 0 0 7 (103808708221115) false = box30328_18_gram19_left := by decide +kernel

private def box30328_18_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram19_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram19_right : Option (Grid 12) := box30328_18_gram19_rightRows.map Grid.ofRows
private theorem box30328_18_gram19_right_eq : splitChild? row30328Orientation.signs box30328_18_gram19_run0 0 0 0 7 (103808708221115) true = box30328_18_gram19_right := by decide +kernel

private def box30328_18_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram19_left.bind (run row30328Orientation.signs 9 0xb075b073b3a2a372b052b271327071207210))).map Grid.toRows)
private def box30328_18_gram20_run0 : Option (Grid 12) := box30328_18_gram20_run0Rows.map Grid.ofRows
private theorem box30328_18_gram20_run0_eq : (box30328_18_gram19_left.bind (run row30328Orientation.signs 9 0xb075b073b3a2a372b052b271327071207210)) = box30328_18_gram20_run0 := by decide +kernel

private theorem box30328_18_gram20_run : box30328_18_gram19_left.bind (run row30328Orientation.signs 9 0xb075b073b3a2a372b052b271327071207210) = box30328_18_gram20_run0 :=
  box30328_18_gram20_run0_eq

def box30328_18_gram20 : Tree 12 := .close 9 0xb075b073b3a2a372b052b271327071207210
private theorem box30328_18_gram20_checked : box30328_18_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram19_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram20_run (by decide +kernel)

private def box30328_18_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram19_right.bind (run row30328Orientation.signs 10 0x70b5b0a5a075b073b3a2a372a072327072307210))).map Grid.toRows)
private def box30328_18_gram21_run0 : Option (Grid 12) := box30328_18_gram21_run0Rows.map Grid.ofRows
private theorem box30328_18_gram21_run0_eq : (box30328_18_gram19_right.bind (run row30328Orientation.signs 10 0x70b5b0a5a075b073b3a2a372a072327072307210)) = box30328_18_gram21_run0 := by decide +kernel

private theorem box30328_18_gram21_run : box30328_18_gram19_right.bind (run row30328Orientation.signs 10 0x70b5b0a5a075b073b3a2a372a072327072307210) = box30328_18_gram21_run0 :=
  box30328_18_gram21_run0_eq

def box30328_18_gram21 : Tree 12 := .close 10 0x70b5b0a5a075b073b3a2a372a072327072307210
private theorem box30328_18_gram21_checked : box30328_18_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram19_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram21_run (by decide +kernel)

def box30328_18_gram19 : Tree 12 := .split 6 0x71a5712072b5a1b5b2a5ba75 0 7 (103808708221115) box30328_18_gram20 box30328_18_gram21
private theorem box30328_18_gram19_checked : box30328_18_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram15_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram19_run box30328_18_gram19_left_eq box30328_18_gram19_right_eq box30328_18_gram20_checked box30328_18_gram21_checked

def box30328_18_gram15 : Tree 12 := .split 2 0x80737230 5 7 (-185923450892641) box30328_18_gram16 box30328_18_gram19
private theorem box30328_18_gram15_checked : box30328_18_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram11_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram15_run box30328_18_gram15_left_eq box30328_18_gram15_right_eq box30328_18_gram16_checked box30328_18_gram19_checked

def box30328_18_gram11 : Tree 12 := .split 1 0x2150 0 7 (92309950884086) box30328_18_gram12 box30328_18_gram15
theorem box30328_18_gram11_checked : box30328_18_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram10_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram11_run box30328_18_gram11_left_eq box30328_18_gram11_right_eq box30328_18_gram12_checked box30328_18_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

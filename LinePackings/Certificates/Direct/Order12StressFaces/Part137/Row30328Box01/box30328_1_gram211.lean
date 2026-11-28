module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_1_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram197_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_1_gram211_run0 : Option (Grid 12) := box30328_1_gram211_run0Rows.map Grid.ofRows
private theorem box30328_1_gram211_run0_eq : (box30328_1_gram197_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_1_gram211_run0 := by decide +kernel

private theorem box30328_1_gram211_run : box30328_1_gram197_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_1_gram211_run0 :=
  box30328_1_gram211_run0_eq

private def box30328_1_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram211_run0 0 0 0 5 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram211_left : Option (Grid 12) := box30328_1_gram211_leftRows.map Grid.ofRows
private theorem box30328_1_gram211_left_eq : splitChild? row30328Orientation.signs box30328_1_gram211_run0 0 0 0 5 (132902723294452) false = box30328_1_gram211_left := by decide +kernel

private def box30328_1_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram211_run0 0 0 0 5 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram211_right : Option (Grid 12) := box30328_1_gram211_rightRows.map Grid.ofRows
private theorem box30328_1_gram211_right_eq : splitChild? row30328Orientation.signs box30328_1_gram211_run0 0 0 0 5 (132902723294452) true = box30328_1_gram211_right := by decide +kernel

private def box30328_1_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram211_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150))).map Grid.toRows)
private def box30328_1_gram212_run0 : Option (Grid 12) := box30328_1_gram212_run0Rows.map Grid.ofRows
private theorem box30328_1_gram212_run0_eq : (box30328_1_gram211_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150)) = box30328_1_gram212_run0 := by decide +kernel

private theorem box30328_1_gram212_run : box30328_1_gram211_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150) = box30328_1_gram212_run0 :=
  box30328_1_gram212_run0_eq

private def box30328_1_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram212_run0 0 0 0 7 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram212_left : Option (Grid 12) := box30328_1_gram212_leftRows.map Grid.ofRows
private theorem box30328_1_gram212_left_eq : splitChild? row30328Orientation.signs box30328_1_gram212_run0 0 0 0 7 (132902723294452) false = box30328_1_gram212_left := by decide +kernel

private def box30328_1_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram212_run0 0 0 0 7 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram212_right : Option (Grid 12) := box30328_1_gram212_rightRows.map Grid.ofRows
private theorem box30328_1_gram212_right_eq : splitChild? row30328Orientation.signs box30328_1_gram212_run0 0 0 0 7 (132902723294452) true = box30328_1_gram212_right := by decide +kernel

private def box30328_1_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram212_left.bind (run row30328Orientation.signs 6 0xa07272a0a1b7a07272a07120))).map Grid.toRows)
private def box30328_1_gram213_run0 : Option (Grid 12) := box30328_1_gram213_run0Rows.map Grid.ofRows
private theorem box30328_1_gram213_run0_eq : (box30328_1_gram212_left.bind (run row30328Orientation.signs 6 0xa07272a0a1b7a07272a07120)) = box30328_1_gram213_run0 := by decide +kernel

private theorem box30328_1_gram213_run : box30328_1_gram212_left.bind (run row30328Orientation.signs 6 0xa07272a0a1b7a07272a07120) = box30328_1_gram213_run0 :=
  box30328_1_gram213_run0_eq

private def box30328_1_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram213_run0 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram213_left : Option (Grid 12) := box30328_1_gram213_leftRows.map Grid.ofRows
private theorem box30328_1_gram213_left_eq : splitChild? row30328Orientation.signs box30328_1_gram213_run0 0 0 5 7 (-134823739128203) false = box30328_1_gram213_left := by decide +kernel

private def box30328_1_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram213_run0 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram213_right : Option (Grid 12) := box30328_1_gram213_rightRows.map Grid.ofRows
private theorem box30328_1_gram213_right_eq : splitChild? row30328Orientation.signs box30328_1_gram213_run0 0 0 5 7 (-134823739128203) true = box30328_1_gram213_right := by decide +kernel

private def box30328_1_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram213_left.bind (run row30328Orientation.signs 21 0xb073b3a2a37272a03270a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0))).map Grid.toRows)
private def box30328_1_gram214_run0 : Option (Grid 12) := box30328_1_gram214_run0Rows.map Grid.ofRows
private theorem box30328_1_gram214_run0_eq : (box30328_1_gram213_left.bind (run row30328Orientation.signs 21 0xb073b3a2a37272a03270a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0)) = box30328_1_gram214_run0 := by decide +kernel

private theorem box30328_1_gram214_run : box30328_1_gram213_left.bind (run row30328Orientation.signs 21 0xb073b3a2a37272a03270a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0) = box30328_1_gram214_run0 :=
  box30328_1_gram214_run0_eq

private def box30328_1_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram214_run0 0 0 0 5 (121026957335953) false).map Grid.toRows)
private def box30328_1_gram214_left : Option (Grid 12) := box30328_1_gram214_leftRows.map Grid.ofRows
private theorem box30328_1_gram214_left_eq : splitChild? row30328Orientation.signs box30328_1_gram214_run0 0 0 0 5 (121026957335953) false = box30328_1_gram214_left := by decide +kernel

private def box30328_1_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram214_run0 0 0 0 5 (121026957335953) true).map Grid.toRows)
private def box30328_1_gram214_right : Option (Grid 12) := box30328_1_gram214_rightRows.map Grid.ofRows
private theorem box30328_1_gram214_right_eq : splitChild? row30328Orientation.signs box30328_1_gram214_run0 0 0 0 5 (121026957335953) true = box30328_1_gram214_right := by decide +kernel

private def box30328_1_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram214_left.bind (run row30328Orientation.signs 32 0x638586756583867387536572637265b053107210321063b853b731b772b5b3a5b1a571a5a175b073a372a1726072b052b3a03270865071205310b210721031b7a0b753a772b571a5b073b3a2a372a1726072b052327071203120b210721071a5a1722150))).map Grid.toRows)
private def box30328_1_gram215_run0 : Option (Grid 12) := box30328_1_gram215_run0Rows.map Grid.ofRows
private theorem box30328_1_gram215_run0_eq : (box30328_1_gram214_left.bind (run row30328Orientation.signs 32 0x638586756583867387536572637265b053107210321063b853b731b772b5b3a5b1a571a5a175b073a372a1726072b052b3a03270865071205310b210721031b7a0b753a772b571a5b073b3a2a372a1726072b052327071203120b210721071a5a1722150)) = box30328_1_gram215_run0 := by decide +kernel

private def box30328_1_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram215_run0.bind (run row30328Orientation.signs 18 0x638586756583867387536572637265b053107210321063b853b731b772b5b3a5b1a571a5))).map Grid.toRows)
private def box30328_1_gram215_run32 : Option (Grid 12) := box30328_1_gram215_run32Rows.map Grid.ofRows
private theorem box30328_1_gram215_run32_eq : (box30328_1_gram215_run0.bind (run row30328Orientation.signs 18 0x638586756583867387536572637265b053107210321063b853b731b772b5b3a5b1a571a5)) = box30328_1_gram215_run32 := by decide +kernel

private theorem box30328_1_gram215_run : box30328_1_gram214_left.bind (run row30328Orientation.signs 50 0x638586756583867387536572637265b053107210321063b853b731b772b5b3a5b1a571a5a175b073a372a1726072b052b3a03270865071205310b210721031b7a0b753a772b571a5b073b3a2a372a1726072b052327071203120b210721071a5a1722150) = box30328_1_gram215_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x638586756583867387536572637265b053107210321063b853b731b772b5b3a5b1a571a5a175b073a372a1726072b052b3a03270865071205310b210721031b7a0b753a772b571a5b073b3a2a372a1726072b052327071203120b210721071a5a1722150 box30328_1_gram215_run0_eq (box30328_1_gram215_run32_eq)

def box30328_1_gram215 : Tree 12 := .close 50 0x638586756583867387536572637265b053107210321063b853b731b772b5b3a5b1a571a5a175b073a372a1726072b052b3a03270865071205310b210721031b7a0b753a772b571a5b073b3a2a372a1726072b052327071203120b210721071a5a1722150
private theorem box30328_1_gram215_checked : box30328_1_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram214_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram215_run (by decide +kernel)

private def box30328_1_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram214_right.bind (run row30328Orientation.signs 32 0x82b68276867387538253637282305310321053b772b531727120b310b2107210321072b571a5b073a1723172b052b271b3a032707210a0b571a5a372a172b052a051327071203120b210721071a5a1722150))).map Grid.toRows)
private def box30328_1_gram216_run0 : Option (Grid 12) := box30328_1_gram216_run0Rows.map Grid.ofRows
private theorem box30328_1_gram216_run0_eq : (box30328_1_gram214_right.bind (run row30328Orientation.signs 32 0x82b68276867387538253637282305310321053b772b531727120b310b2107210321072b571a5b073a1723172b052b271b3a032707210a0b571a5a372a172b052a051327071203120b210721071a5a1722150)) = box30328_1_gram216_run0 := by decide +kernel

private def box30328_1_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram216_run0.bind (run row30328Orientation.signs 9 0x82b682768673875382536372823053103210))).map Grid.toRows)
private def box30328_1_gram216_run32 : Option (Grid 12) := box30328_1_gram216_run32Rows.map Grid.ofRows
private theorem box30328_1_gram216_run32_eq : (box30328_1_gram216_run0.bind (run row30328Orientation.signs 9 0x82b682768673875382536372823053103210)) = box30328_1_gram216_run32 := by decide +kernel

private theorem box30328_1_gram216_run : box30328_1_gram214_right.bind (run row30328Orientation.signs 41 0x82b68276867387538253637282305310321053b772b531727120b310b2107210321072b571a5b073a1723172b052b271b3a032707210a0b571a5a372a172b052a051327071203120b210721071a5a1722150) = box30328_1_gram216_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x82b68276867387538253637282305310321053b772b531727120b310b2107210321072b571a5b073a1723172b052b271b3a032707210a0b571a5a372a172b052a051327071203120b210721071a5a1722150 box30328_1_gram216_run0_eq (box30328_1_gram216_run32_eq)

def box30328_1_gram216 : Tree 12 := .close 41 0x82b68276867387538253637282305310321053b772b531727120b310b2107210321072b571a5b073a1723172b052b271b3a032707210a0b571a5a372a172b052a051327071203120b210721071a5a1722150
private theorem box30328_1_gram216_checked : box30328_1_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram214_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram216_run (by decide +kernel)

def box30328_1_gram214 : Tree 12 := .split 21 0xb073b3a2a37272a03270a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a07272a0 0 5 (121026957335953) box30328_1_gram215 box30328_1_gram216
private theorem box30328_1_gram214_checked : box30328_1_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram213_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram214_run box30328_1_gram214_left_eq box30328_1_gram214_right_eq box30328_1_gram215_checked box30328_1_gram216_checked

private def box30328_1_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram213_right.bind (run row30328Orientation.signs 25 0x807587658073875380536572537253a072a032a0a3705320a0b753a772b5a372b052a0513270b210a1b7b0a771a5ba7572a0))).map Grid.toRows)
private def box30328_1_gram217_run0 : Option (Grid 12) := box30328_1_gram217_run0Rows.map Grid.ofRows
private theorem box30328_1_gram217_run0_eq : (box30328_1_gram213_right.bind (run row30328Orientation.signs 25 0x807587658073875380536572537253a072a032a0a3705320a0b753a772b5a372b052a0513270b210a1b7b0a771a5ba7572a0)) = box30328_1_gram217_run0 := by decide +kernel

private theorem box30328_1_gram217_run : box30328_1_gram213_right.bind (run row30328Orientation.signs 25 0x807587658073875380536572537253a072a032a0a3705320a0b753a772b5a372b052a0513270b210a1b7b0a771a5ba7572a0) = box30328_1_gram217_run0 :=
  box30328_1_gram217_run0_eq

def box30328_1_gram217 : Tree 12 := .close 25 0x807587658073875380536572537253a072a032a0a3705320a0b753a772b5a372b052a0513270b210a1b7b0a771a5ba7572a0
private theorem box30328_1_gram217_checked : box30328_1_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram213_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram217_run (by decide +kernel)

def box30328_1_gram213 : Tree 12 := .split 6 0xa07272a0a1b7a07272a07120 5 7 (-134823739128203) box30328_1_gram214 box30328_1_gram217
private theorem box30328_1_gram213_checked : box30328_1_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram212_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram213_run box30328_1_gram213_left_eq box30328_1_gram213_right_eq box30328_1_gram214_checked box30328_1_gram217_checked

private def box30328_1_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram212_right.bind (run row30328Orientation.signs 32 0x70636372607232707260763063b860738653b3a063706520532063b853a760736072b052b3a072a032a086506520b21063b8b07360736572a372a072b052b3a072a032a086506520b21063b8b376b07360736372a0726072b05272a032a08650b21063b8b376b0736572a3726372a072607272a032a0865063b8b3766572a372a072607272a032a06370865063b8b3766572a372a072607272a06370327086506572a072607272a0a07272a06372a07272a0a0b5b0a5a073807332707230))).map Grid.toRows)
private def box30328_1_gram218_run0 : Option (Grid 12) := box30328_1_gram218_run0Rows.map Grid.ofRows
private theorem box30328_1_gram218_run0_eq : (box30328_1_gram212_right.bind (run row30328Orientation.signs 32 0x70636372607232707260763063b860738653b3a063706520532063b853a760736072b052b3a072a032a086506520b21063b8b07360736572a372a072b052b3a072a032a086506520b21063b8b376b07360736372a0726072b05272a032a08650b21063b8b376b0736572a3726372a072607272a032a0865063b8b3766572a372a072607272a032a06370865063b8b3766572a372a072607272a06370327086506572a072607272a0a07272a06372a07272a0a0b5b0a5a073807332707230)) = box30328_1_gram218_run0 := by decide +kernel

private def box30328_1_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram218_run0.bind (run row30328Orientation.signs 32 0x70636372607232707260763063b860738653b3a063706520532063b853a760736072b052b3a072a032a086506520b21063b8b07360736572a372a072b052b3a072a032a086506520b21063b8b376b07360736372a0726072b05272a032a08650b21063b8b376b0736572a3726372a072607272a032a0865063b8b3766572))).map Grid.toRows)
private def box30328_1_gram218_run32 : Option (Grid 12) := box30328_1_gram218_run32Rows.map Grid.ofRows
private theorem box30328_1_gram218_run32_eq : (box30328_1_gram218_run0.bind (run row30328Orientation.signs 32 0x70636372607232707260763063b860738653b3a063706520532063b853a760736072b052b3a072a032a086506520b21063b8b07360736572a372a072b052b3a072a032a086506520b21063b8b376b07360736372a0726072b05272a032a08650b21063b8b376b0736572a3726372a072607272a032a0865063b8b3766572)) = box30328_1_gram218_run32 := by decide +kernel

private def box30328_1_gram218_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram218_run32.bind (run row30328Orientation.signs 31 0x70636372607232707260763063b860738653b3a063706520532063b853a760736072b052b3a072a032a086506520b21063b8b07360736572a372a072b052))).map Grid.toRows)
private def box30328_1_gram218_run64 : Option (Grid 12) := box30328_1_gram218_run64Rows.map Grid.ofRows
private theorem box30328_1_gram218_run64_eq : (box30328_1_gram218_run32.bind (run row30328Orientation.signs 31 0x70636372607232707260763063b860738653b3a063706520532063b853a760736072b052b3a072a032a086506520b21063b8b07360736572a372a072b052)) = box30328_1_gram218_run64 := by decide +kernel

private theorem box30328_1_gram218_run : box30328_1_gram212_right.bind (run row30328Orientation.signs 95 0x70636372607232707260763063b860738653b3a063706520532063b853a760736072b052b3a072a032a086506520b21063b8b07360736572a372a072b052b3a072a032a086506520b21063b8b376b07360736372a0726072b05272a032a08650b21063b8b376b0736572a3726372a072607272a032a0865063b8b3766572a372a072607272a032a06370865063b8b3766572a372a072607272a06370327086506572a072607272a0a07272a06372a07272a0a0b5b0a5a073807332707230) = box30328_1_gram218_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x70636372607232707260763063b860738653b3a063706520532063b853a760736072b052b3a072a032a086506520b21063b8b07360736572a372a072b052b3a072a032a086506520b21063b8b376b07360736372a0726072b05272a032a08650b21063b8b376b0736572a3726372a072607272a032a0865063b8b3766572a372a072607272a032a06370865063b8b3766572a372a072607272a06370327086506572a072607272a0a07272a06372a07272a0a0b5b0a5a073807332707230 box30328_1_gram218_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x70636372607232707260763063b860738653b3a063706520532063b853a760736072b052b3a072a032a086506520b21063b8b07360736572a372a072b052b3a072a032a086506520b21063b8b376b07360736372a0726072b05272a032a08650b21063b8b376b0736572a3726372a072607272a032a0865063b8b3766572 box30328_1_gram218_run32_eq (box30328_1_gram218_run64_eq))

def box30328_1_gram218 : Tree 12 := .close 95 0x70636372607232707260763063b860738653b3a063706520532063b853a760736072b052b3a072a032a086506520b21063b8b07360736572a372a072b052b3a072a032a086506520b21063b8b376b07360736372a0726072b05272a032a08650b21063b8b376b0736572a3726372a072607272a032a0865063b8b3766572a372a072607272a032a06370865063b8b3766572a372a072607272a06370327086506572a072607272a0a07272a06372a07272a0a0b5b0a5a073807332707230
private theorem box30328_1_gram218_checked : box30328_1_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram212_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram218_run (by decide +kernel)

def box30328_1_gram212 : Tree 12 := .split 4 0x72a0a0b5b0522150 0 7 (132902723294452) box30328_1_gram213 box30328_1_gram218
private theorem box30328_1_gram212_checked : box30328_1_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram211_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram212_run box30328_1_gram212_left_eq box30328_1_gram212_right_eq box30328_1_gram213_checked box30328_1_gram218_checked

private def box30328_1_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram211_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_1_gram219_run0 : Option (Grid 12) := box30328_1_gram219_run0Rows.map Grid.ofRows
private theorem box30328_1_gram219_run0_eq : (box30328_1_gram211_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_1_gram219_run0 := by decide +kernel

private theorem box30328_1_gram219_run : box30328_1_gram211_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_1_gram219_run0 :=
  box30328_1_gram219_run0_eq

private def box30328_1_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram219_run0 0 0 0 7 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram219_left : Option (Grid 12) := box30328_1_gram219_leftRows.map Grid.ofRows
private theorem box30328_1_gram219_left_eq : splitChild? row30328Orientation.signs box30328_1_gram219_run0 0 0 0 7 (132902723294452) false = box30328_1_gram219_left := by decide +kernel

private def box30328_1_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram219_run0 0 0 0 7 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram219_right : Option (Grid 12) := box30328_1_gram219_rightRows.map Grid.ofRows
private theorem box30328_1_gram219_right_eq : splitChild? row30328Orientation.signs box30328_1_gram219_run0 0 0 0 7 (132902723294452) true = box30328_1_gram219_right := by decide +kernel

private def box30328_1_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram219_left.bind (run row30328Orientation.signs 8 0xa07272a06372a07272a03270a07272a0))).map Grid.toRows)
private def box30328_1_gram220_run0 : Option (Grid 12) := box30328_1_gram220_run0Rows.map Grid.ofRows
private theorem box30328_1_gram220_run0_eq : (box30328_1_gram219_left.bind (run row30328Orientation.signs 8 0xa07272a06372a07272a03270a07272a0)) = box30328_1_gram220_run0 := by decide +kernel

private theorem box30328_1_gram220_run : box30328_1_gram219_left.bind (run row30328Orientation.signs 8 0xa07272a06372a07272a03270a07272a0) = box30328_1_gram220_run0 :=
  box30328_1_gram220_run0_eq

private def box30328_1_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram220_run0 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram220_left : Option (Grid 12) := box30328_1_gram220_leftRows.map Grid.ofRows
private theorem box30328_1_gram220_left_eq : splitChild? row30328Orientation.signs box30328_1_gram220_run0 0 0 5 7 (-134823739128203) false = box30328_1_gram220_left := by decide +kernel

private def box30328_1_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram220_run0 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram220_right : Option (Grid 12) := box30328_1_gram220_rightRows.map Grid.ofRows
private theorem box30328_1_gram220_right_eq : splitChild? row30328Orientation.signs box30328_1_gram220_run0 0 0 5 7 (-134823739128203) true = box30328_1_gram220_right := by decide +kernel

private def box30328_1_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram220_left.bind (run row30328Orientation.signs 32 0x82b686a0a853a0726072a8b072a0a8b780738753a2538253a672a37272a082305310321053b7807387533170b310531053b772b5a0b571a5b0733172b052a051a1b071b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75))).map Grid.toRows)
private def box30328_1_gram221_run0 : Option (Grid 12) := box30328_1_gram221_run0Rows.map Grid.ofRows
private theorem box30328_1_gram221_run0_eq : (box30328_1_gram220_left.bind (run row30328Orientation.signs 32 0x82b686a0a853a0726072a8b072a0a8b780738753a2538253a672a37272a082305310321053b7807387533170b310531053b772b5a0b571a5b0733172b052a051a1b071b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75)) = box30328_1_gram221_run0 := by decide +kernel

private def box30328_1_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram221_run0.bind (run row30328Orientation.signs 32 0x82b686a0a853a0726072a8b072a0a8b780738753a2538253a672a37272a082305310321053b7807387533170b310531053b772b5a0b571a5b0733172b052a051a1b071b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a0))).map Grid.toRows)
private def box30328_1_gram221_run32 : Option (Grid 12) := box30328_1_gram221_run32Rows.map Grid.ofRows
private theorem box30328_1_gram221_run32_eq : (box30328_1_gram221_run0.bind (run row30328Orientation.signs 32 0x82b686a0a853a0726072a8b072a0a8b780738753a2538253a672a37272a082305310321053b7807387533170b310531053b772b5a0b571a5b0733172b052a051a1b071b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a0)) = box30328_1_gram221_run32 := by decide +kernel

private def box30328_1_gram221_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram221_run32.bind (run row30328Orientation.signs 30 0x82b686a0a853a0726072a8b072a0a8b780738753a2538253a672a37272a082305310321053b7807387533170b310531053b772b5a0b571a5b0733172))).map Grid.toRows)
private def box30328_1_gram221_run64 : Option (Grid 12) := box30328_1_gram221_run64Rows.map Grid.ofRows
private theorem box30328_1_gram221_run64_eq : (box30328_1_gram221_run32.bind (run row30328Orientation.signs 30 0x82b686a0a853a0726072a8b072a0a8b780738753a2538253a672a37272a082305310321053b7807387533170b310531053b772b5a0b571a5b0733172)) = box30328_1_gram221_run64 := by decide +kernel

private theorem box30328_1_gram221_run : box30328_1_gram220_left.bind (run row30328Orientation.signs 94 0x82b686a0a853a0726072a8b072a0a8b780738753a2538253a672a37272a082305310321053b7807387533170b310531053b772b5a0b571a5b0733172b052a051a1b071b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75) = box30328_1_gram221_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x82b686a0a853a0726072a8b072a0a8b780738753a2538253a672a37272a082305310321053b7807387533170b310531053b772b5a0b571a5b0733172b052a051a1b071b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75 box30328_1_gram221_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x82b686a0a853a0726072a8b072a0a8b780738753a2538253a672a37272a082305310321053b7807387533170b310531053b772b5a0b571a5b0733172b052a051a1b071b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a0 box30328_1_gram221_run32_eq (box30328_1_gram221_run64_eq))

private def box30328_1_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram221_run64 0 0 0 5 (144778489252951) false).map Grid.toRows)
private def box30328_1_gram221_left : Option (Grid 12) := box30328_1_gram221_leftRows.map Grid.ofRows
private theorem box30328_1_gram221_left_eq : splitChild? row30328Orientation.signs box30328_1_gram221_run64 0 0 0 5 (144778489252951) false = box30328_1_gram221_left := by decide +kernel

private def box30328_1_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram221_run64 0 0 0 5 (144778489252951) true).map Grid.toRows)
private def box30328_1_gram221_right : Option (Grid 12) := box30328_1_gram221_rightRows.map Grid.ofRows
private theorem box30328_1_gram221_right_eq : splitChild? row30328Orientation.signs box30328_1_gram221_run64 0 0 0 5 (144778489252951) true = box30328_1_gram221_right := by decide +kernel

private def box30328_1_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram221_left.bind (run row30328Orientation.signs 4 0x80738762805272a0))).map Grid.toRows)
private def box30328_1_gram222_run0 : Option (Grid 12) := box30328_1_gram222_run0Rows.map Grid.ofRows
private theorem box30328_1_gram222_run0_eq : (box30328_1_gram221_left.bind (run row30328Orientation.signs 4 0x80738762805272a0)) = box30328_1_gram222_run0 := by decide +kernel

private theorem box30328_1_gram222_run : box30328_1_gram221_left.bind (run row30328Orientation.signs 4 0x80738762805272a0) = box30328_1_gram222_run0 :=
  box30328_1_gram222_run0_eq

def box30328_1_gram222 : Tree 12 := .close 4 0x80738762805272a0
private theorem box30328_1_gram222_checked : box30328_1_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram221_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram222_run (by decide +kernel)

private def box30328_1_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram221_right.bind (run row30328Orientation.signs 4 0x80738762805272a0))).map Grid.toRows)
private def box30328_1_gram223_run0 : Option (Grid 12) := box30328_1_gram223_run0Rows.map Grid.ofRows
private theorem box30328_1_gram223_run0_eq : (box30328_1_gram221_right.bind (run row30328Orientation.signs 4 0x80738762805272a0)) = box30328_1_gram223_run0 := by decide +kernel

private theorem box30328_1_gram223_run : box30328_1_gram221_right.bind (run row30328Orientation.signs 4 0x80738762805272a0) = box30328_1_gram223_run0 :=
  box30328_1_gram223_run0_eq

def box30328_1_gram223 : Tree 12 := .close 4 0x80738762805272a0
private theorem box30328_1_gram223_checked : box30328_1_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram221_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram223_run (by decide +kernel)

def box30328_1_gram221 : Tree 12 := .split 94 0x82b686a0a853a0726072a8b072a0a8b780738753a2538253a672a37272a082305310321053b7807387533170b310531053b772b5a0b571a5b0733172b052a051a1b071b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75 0 5 (144778489252951) box30328_1_gram222 box30328_1_gram223
private theorem box30328_1_gram221_checked : box30328_1_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram220_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram221_run box30328_1_gram221_left_eq box30328_1_gram221_right_eq box30328_1_gram222_checked box30328_1_gram223_checked

private def box30328_1_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram220_right.bind (run row30328Orientation.signs 32 0x852082b68675b265807380528730652082b68675876560738052825087308230652063b882b6b3766073805232a0637086508230652063b8a3b7a0b782b6b37686736073b05263703270b21063b8b3768673b0736073b05272a063b8b2a7b3768673a07272a063b8b376a07272a08670637063b8b37686758073a0726052637065b765a7b3a787b5ba75607272a0))).map Grid.toRows)
private def box30328_1_gram224_run0 : Option (Grid 12) := box30328_1_gram224_run0Rows.map Grid.ofRows
private theorem box30328_1_gram224_run0_eq : (box30328_1_gram220_right.bind (run row30328Orientation.signs 32 0x852082b68675b265807380528730652082b68675876560738052825087308230652063b882b6b3766073805232a0637086508230652063b8a3b7a0b782b6b37686736073b05263703270b21063b8b3768673b0736073b05272a063b8b2a7b3768673a07272a063b8b376a07272a08670637063b8b37686758073a0726052637065b765a7b3a787b5ba75607272a0)) = box30328_1_gram224_run0 := by decide +kernel

private def box30328_1_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram224_run0.bind (run row30328Orientation.signs 32 0x852082b68675b265807380528730652082b68675876560738052825087308230652063b882b6b3766073805232a0637086508230652063b8a3b7a0b782b6b37686736073b05263703270b21063b8))).map Grid.toRows)
private def box30328_1_gram224_run32 : Option (Grid 12) := box30328_1_gram224_run32Rows.map Grid.ofRows
private theorem box30328_1_gram224_run32_eq : (box30328_1_gram224_run0.bind (run row30328Orientation.signs 32 0x852082b68675b265807380528730652082b68675876560738052825087308230652063b882b6b3766073805232a0637086508230652063b8a3b7a0b782b6b37686736073b05263703270b21063b8)) = box30328_1_gram224_run32 := by decide +kernel

private def box30328_1_gram224_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram224_run32.bind (run row30328Orientation.signs 7 0x852082b68675b265807380528730))).map Grid.toRows)
private def box30328_1_gram224_run64 : Option (Grid 12) := box30328_1_gram224_run64Rows.map Grid.ofRows
private theorem box30328_1_gram224_run64_eq : (box30328_1_gram224_run32.bind (run row30328Orientation.signs 7 0x852082b68675b265807380528730)) = box30328_1_gram224_run64 := by decide +kernel

private theorem box30328_1_gram224_run : box30328_1_gram220_right.bind (run row30328Orientation.signs 71 0x852082b68675b265807380528730652082b68675876560738052825087308230652063b882b6b3766073805232a0637086508230652063b8a3b7a0b782b6b37686736073b05263703270b21063b8b3768673b0736073b05272a063b8b2a7b3768673a07272a063b8b376a07272a08670637063b8b37686758073a0726052637065b765a7b3a787b5ba75607272a0) = box30328_1_gram224_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x852082b68675b265807380528730652082b68675876560738052825087308230652063b882b6b3766073805232a0637086508230652063b8a3b7a0b782b6b37686736073b05263703270b21063b8b3768673b0736073b05272a063b8b2a7b3768673a07272a063b8b376a07272a08670637063b8b37686758073a0726052637065b765a7b3a787b5ba75607272a0 box30328_1_gram224_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x852082b68675b265807380528730652082b68675876560738052825087308230652063b882b6b3766073805232a0637086508230652063b8a3b7a0b782b6b37686736073b05263703270b21063b8 box30328_1_gram224_run32_eq (box30328_1_gram224_run64_eq))

def box30328_1_gram224 : Tree 12 := .close 71 0x852082b68675b265807380528730652082b68675876560738052825087308230652063b882b6b3766073805232a0637086508230652063b8a3b7a0b782b6b37686736073b05263703270b21063b8b3768673b0736073b05272a063b8b2a7b3768673a07272a063b8b376a07272a08670637063b8b37686758073a0726052637065b765a7b3a787b5ba75607272a0
private theorem box30328_1_gram224_checked : box30328_1_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram220_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram224_run (by decide +kernel)

def box30328_1_gram220 : Tree 12 := .split 8 0xa07272a06372a07272a03270a07272a0 5 7 (-134823739128203) box30328_1_gram221 box30328_1_gram224
private theorem box30328_1_gram220_checked : box30328_1_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram219_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram220_run box30328_1_gram220_left_eq box30328_1_gram220_right_eq box30328_1_gram221_checked box30328_1_gram224_checked

private def box30328_1_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram219_right.bind (run row30328Orientation.signs 32 0x71a5a1723172a072713071a5a172317272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0a372a07272a071303172a07272a0a07272a032707120a07272a0a120a07380737230))).map Grid.toRows)
private def box30328_1_gram225_run0 : Option (Grid 12) := box30328_1_gram225_run0Rows.map Grid.ofRows
private theorem box30328_1_gram225_run0_eq : (box30328_1_gram219_right.bind (run row30328Orientation.signs 32 0x71a5a1723172a072713071a5a172317272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0a372a07272a071303172a07272a0a07272a032707120a07272a0a120a07380737230)) = box30328_1_gram225_run0 := by decide +kernel

private def box30328_1_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram225_run0.bind (run row30328Orientation.signs 10 0x71a5a1723172a072713071a5a172317272a032a0))).map Grid.toRows)
private def box30328_1_gram225_run32 : Option (Grid 12) := box30328_1_gram225_run32Rows.map Grid.ofRows
private theorem box30328_1_gram225_run32_eq : (box30328_1_gram225_run0.bind (run row30328Orientation.signs 10 0x71a5a1723172a072713071a5a172317272a032a0)) = box30328_1_gram225_run32 := by decide +kernel

private theorem box30328_1_gram225_run : box30328_1_gram219_right.bind (run row30328Orientation.signs 42 0x71a5a1723172a072713071a5a172317272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0a372a07272a071303172a07272a0a07272a032707120a07272a0a120a07380737230) = box30328_1_gram225_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x71a5a1723172a072713071a5a172317272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0a372a07272a071303172a07272a0a07272a032707120a07272a0a120a07380737230 box30328_1_gram225_run0_eq (box30328_1_gram225_run32_eq)

private def box30328_1_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram225_run32 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram225_left : Option (Grid 12) := box30328_1_gram225_leftRows.map Grid.ofRows
private theorem box30328_1_gram225_left_eq : splitChild? row30328Orientation.signs box30328_1_gram225_run32 0 0 5 7 (-134823739128203) false = box30328_1_gram225_left := by decide +kernel

private def box30328_1_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram225_run32 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram225_right : Option (Grid 12) := box30328_1_gram225_rightRows.map Grid.ofRows
private theorem box30328_1_gram225_right_eq : splitChild? row30328Orientation.signs box30328_1_gram225_run32 0 0 5 7 (-134823739128203) true = box30328_1_gram225_right := by decide +kernel

private def box30328_1_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram225_left.bind (run row30328Orientation.signs 29 0x763063b8605286a0b3a0a0b5a853a6726572a372b0526052a8b0b2a072a032a0a8b753a7b2a7a0b5b0a5ba756572a372b052b27172a071305310))).map Grid.toRows)
private def box30328_1_gram226_run0 : Option (Grid 12) := box30328_1_gram226_run0Rows.map Grid.ofRows
private theorem box30328_1_gram226_run0_eq : (box30328_1_gram225_left.bind (run row30328Orientation.signs 29 0x763063b8605286a0b3a0a0b5a853a6726572a372b0526052a8b0b2a072a032a0a8b753a7b2a7a0b5b0a5ba756572a372b052b27172a071305310)) = box30328_1_gram226_run0 := by decide +kernel

private theorem box30328_1_gram226_run : box30328_1_gram225_left.bind (run row30328Orientation.signs 29 0x763063b8605286a0b3a0a0b5a853a6726572a372b0526052a8b0b2a072a032a0a8b753a7b2a7a0b5b0a5ba756572a372b052b27172a071305310) = box30328_1_gram226_run0 :=
  box30328_1_gram226_run0_eq

def box30328_1_gram226 : Tree 12 := .close 29 0x763063b8605286a0b3a0a0b5a853a6726572a372b0526052a8b0b2a072a032a0a8b753a7b2a7a0b5b0a5ba756572a372b052b27172a071305310
private theorem box30328_1_gram226_checked : box30328_1_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram225_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram226_run (by decide +kernel)

private def box30328_1_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram225_right.bind (run row30328Orientation.signs 24 0x763063b860b880b6b3a58675b073875380536072b052b2715310a3b753b731b765a7b3a7b3a5b1a571a5ba7571305310))).map Grid.toRows)
private def box30328_1_gram227_run0 : Option (Grid 12) := box30328_1_gram227_run0Rows.map Grid.ofRows
private theorem box30328_1_gram227_run0_eq : (box30328_1_gram225_right.bind (run row30328Orientation.signs 24 0x763063b860b880b6b3a58675b073875380536072b052b2715310a3b753b731b765a7b3a7b3a5b1a571a5ba7571305310)) = box30328_1_gram227_run0 := by decide +kernel

private theorem box30328_1_gram227_run : box30328_1_gram225_right.bind (run row30328Orientation.signs 24 0x763063b860b880b6b3a58675b073875380536072b052b2715310a3b753b731b765a7b3a7b3a5b1a571a5ba7571305310) = box30328_1_gram227_run0 :=
  box30328_1_gram227_run0_eq

def box30328_1_gram227 : Tree 12 := .close 24 0x763063b860b880b6b3a58675b073875380536072b052b2715310a3b753b731b765a7b3a7b3a5b1a571a5ba7571305310
private theorem box30328_1_gram227_checked : box30328_1_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram225_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram227_run (by decide +kernel)

def box30328_1_gram225 : Tree 12 := .split 42 0x71a5a1723172a072713071a5a172317272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0a372a07272a071303172a07272a0a07272a032707120a07272a0a120a07380737230 5 7 (-134823739128203) box30328_1_gram226 box30328_1_gram227
private theorem box30328_1_gram225_checked : box30328_1_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram219_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram225_run box30328_1_gram225_left_eq box30328_1_gram225_right_eq box30328_1_gram226_checked box30328_1_gram227_checked

def box30328_1_gram219 : Tree 12 := .split 2 0xa0522150 0 7 (132902723294452) box30328_1_gram220 box30328_1_gram225
private theorem box30328_1_gram219_checked : box30328_1_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram211_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram219_run box30328_1_gram219_left_eq box30328_1_gram219_right_eq box30328_1_gram220_checked box30328_1_gram225_checked

def box30328_1_gram211 : Tree 12 := .split 1 0xba75 0 5 (132902723294452) box30328_1_gram212 box30328_1_gram219
theorem box30328_1_gram211_checked : box30328_1_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram197_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram211_run box30328_1_gram211_left_eq box30328_1_gram211_right_eq box30328_1_gram212_checked box30328_1_gram219_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

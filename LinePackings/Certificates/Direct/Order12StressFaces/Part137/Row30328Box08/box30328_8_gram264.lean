module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_8_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram263_left.bind (run row30328Orientation.signs 3 0x3120a0b52150))).map Grid.toRows)
private def box30328_8_gram264_run0 : Option (Grid 12) := box30328_8_gram264_run0Rows.map Grid.ofRows
private theorem box30328_8_gram264_run0_eq : (box30328_8_gram263_left.bind (run row30328Orientation.signs 3 0x3120a0b52150)) = box30328_8_gram264_run0 := by decide +kernel

private theorem box30328_8_gram264_run : box30328_8_gram263_left.bind (run row30328Orientation.signs 3 0x3120a0b52150) = box30328_8_gram264_run0 :=
  box30328_8_gram264_run0_eq

private def box30328_8_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram264_run0 0 0 0 7 (135120817922785) false).map Grid.toRows)
private def box30328_8_gram264_left : Option (Grid 12) := box30328_8_gram264_leftRows.map Grid.ofRows
private theorem box30328_8_gram264_left_eq : splitChild? row30328Orientation.signs box30328_8_gram264_run0 0 0 0 7 (135120817922785) false = box30328_8_gram264_left := by decide +kernel

private def box30328_8_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram264_run0 0 0 0 7 (135120817922785) true).map Grid.toRows)
private def box30328_8_gram264_right : Option (Grid 12) := box30328_8_gram264_rightRows.map Grid.ofRows
private theorem box30328_8_gram264_right_eq : splitChild? row30328Orientation.signs box30328_8_gram264_run0 0 0 0 7 (135120817922785) true = box30328_8_gram264_right := by decide +kernel

private def box30328_8_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram264_left.bind (run row30328Orientation.signs 14 0xa07272a0a07272a06372a07272a03270a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_8_gram265_run0 : Option (Grid 12) := box30328_8_gram265_run0Rows.map Grid.ofRows
private theorem box30328_8_gram265_run0_eq : (box30328_8_gram264_left.bind (run row30328Orientation.signs 14 0xa07272a0a07272a06372a07272a03270a07272a0a07272a0a07272a0)) = box30328_8_gram265_run0 := by decide +kernel

private theorem box30328_8_gram265_run : box30328_8_gram264_left.bind (run row30328Orientation.signs 14 0xa07272a0a07272a06372a07272a03270a07272a0a07272a0a07272a0) = box30328_8_gram265_run0 :=
  box30328_8_gram265_run0_eq

private def box30328_8_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram265_run0 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram265_left : Option (Grid 12) := box30328_8_gram265_leftRows.map Grid.ofRows
private theorem box30328_8_gram265_left_eq : splitChild? row30328Orientation.signs box30328_8_gram265_run0 0 0 5 7 (-138080568547050) false = box30328_8_gram265_left := by decide +kernel

private def box30328_8_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram265_run0 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram265_right : Option (Grid 12) := box30328_8_gram265_rightRows.map Grid.ofRows
private theorem box30328_8_gram265_right_eq : splitChild? row30328Orientation.signs box30328_8_gram265_run0 0 0 5 7 (-138080568547050) true = box30328_8_gram265_right := by decide +kernel

private def box30328_8_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram265_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_8_gram266_run0 : Option (Grid 12) := box30328_8_gram266_run0Rows.map Grid.ofRows
private theorem box30328_8_gram266_run0_eq : (box30328_8_gram265_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_8_gram266_run0 := by decide +kernel

private theorem box30328_8_gram266_run : box30328_8_gram265_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_8_gram266_run0 :=
  box30328_8_gram266_run0_eq

private def box30328_8_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram266_run0 0 0 0 5 (123399230123297) false).map Grid.toRows)
private def box30328_8_gram266_left : Option (Grid 12) := box30328_8_gram266_leftRows.map Grid.ofRows
private theorem box30328_8_gram266_left_eq : splitChild? row30328Orientation.signs box30328_8_gram266_run0 0 0 0 5 (123399230123297) false = box30328_8_gram266_left := by decide +kernel

private def box30328_8_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram266_run0 0 0 0 5 (123399230123297) true).map Grid.toRows)
private def box30328_8_gram266_right : Option (Grid 12) := box30328_8_gram266_rightRows.map Grid.ofRows
private theorem box30328_8_gram266_right_eq : splitChild? row30328Orientation.signs box30328_8_gram266_run0 0 0 0 5 (123399230123297) true = box30328_8_gram266_right := by decide +kernel

private def box30328_8_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram266_left.bind (run row30328Orientation.signs 32 0x8562653263b8658782b686758753825382305320321053b7b3a5a3723172b27153107210321053a771a5a372a17231723270721071a5a1b771a5712031202150))).map Grid.toRows)
private def box30328_8_gram267_run0 : Option (Grid 12) := box30328_8_gram267_run0Rows.map Grid.ofRows
private theorem box30328_8_gram267_run0_eq : (box30328_8_gram266_left.bind (run row30328Orientation.signs 32 0x8562653263b8658782b686758753825382305320321053b7b3a5a3723172b27153107210321053a771a5a372a17231723270721071a5a1b771a5712031202150)) = box30328_8_gram267_run0 := by decide +kernel

private theorem box30328_8_gram267_run : box30328_8_gram266_left.bind (run row30328Orientation.signs 32 0x8562653263b8658782b686758753825382305320321053b7b3a5a3723172b27153107210321053a771a5a372a17231723270721071a5a1b771a5712031202150) = box30328_8_gram267_run0 :=
  box30328_8_gram267_run0_eq

def box30328_8_gram267 : Tree 12 := .close 32 0x8562653263b8658782b686758753825382305320321053b7b3a5a3723172b27153107210321053a771a5a372a17231723270721071a5a1b771a5712031202150
private theorem box30328_8_gram267_checked : box30328_8_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram266_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram267_run (by decide +kernel)

private def box30328_8_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram266_right.bind (run row30328Orientation.signs 14 0x71a5a17271a5a17272a0a0b571a5b05271203120b210b0a5b0522150))).map Grid.toRows)
private def box30328_8_gram268_run0 : Option (Grid 12) := box30328_8_gram268_run0Rows.map Grid.ofRows
private theorem box30328_8_gram268_run0_eq : (box30328_8_gram266_right.bind (run row30328Orientation.signs 14 0x71a5a17271a5a17272a0a0b571a5b05271203120b210b0a5b0522150)) = box30328_8_gram268_run0 := by decide +kernel

private theorem box30328_8_gram268_run : box30328_8_gram266_right.bind (run row30328Orientation.signs 14 0x71a5a17271a5a17272a0a0b571a5b05271203120b210b0a5b0522150) = box30328_8_gram268_run0 :=
  box30328_8_gram268_run0_eq

private def box30328_8_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram268_run0 0 0 0 7 (123399230123297) false).map Grid.toRows)
private def box30328_8_gram268_left : Option (Grid 12) := box30328_8_gram268_leftRows.map Grid.ofRows
private theorem box30328_8_gram268_left_eq : splitChild? row30328Orientation.signs box30328_8_gram268_run0 0 0 0 7 (123399230123297) false = box30328_8_gram268_left := by decide +kernel

private def box30328_8_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram268_run0 0 0 0 7 (123399230123297) true).map Grid.toRows)
private def box30328_8_gram268_right : Option (Grid 12) := box30328_8_gram268_rightRows.map Grid.ofRows
private theorem box30328_8_gram268_right_eq : splitChild? row30328Orientation.signs box30328_8_gram268_run0 0 0 0 7 (123399230123297) true = box30328_8_gram268_right := by decide +kernel

private def box30328_8_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram268_left.bind (run row30328Orientation.signs 28 0x82b68276867387538253637282305320321053b787b3b3703170b310721031b7b1a571a5a175b073b3a2a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_8_gram269_run0 : Option (Grid 12) := box30328_8_gram269_run0Rows.map Grid.ofRows
private theorem box30328_8_gram269_run0_eq : (box30328_8_gram268_left.bind (run row30328Orientation.signs 28 0x82b68276867387538253637282305320321053b787b3b3703170b310721031b7b1a571a5a175b073b3a2a372a172b052b271327071207210)) = box30328_8_gram269_run0 := by decide +kernel

private theorem box30328_8_gram269_run : box30328_8_gram268_left.bind (run row30328Orientation.signs 28 0x82b68276867387538253637282305320321053b787b3b3703170b310721031b7b1a571a5a175b073b3a2a372a172b052b271327071207210) = box30328_8_gram269_run0 :=
  box30328_8_gram269_run0_eq

def box30328_8_gram269 : Tree 12 := .close 28 0x82b68276867387538253637282305320321053b787b3b3703170b310721031b7b1a571a5a175b073b3a2a372a172b052b271327071207210
private theorem box30328_8_gram269_checked : box30328_8_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram268_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram269_run (by decide +kernel)

private def box30328_8_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram268_right.bind (run row30328Orientation.signs 32 0x85638653635265325310321063b853b7658331708650b310531063b853b771a5b073a17231726072b052b271b3a072a032a0637086507120a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_8_gram270_run0 : Option (Grid 12) := box30328_8_gram270_run0Rows.map Grid.ofRows
private theorem box30328_8_gram270_run0_eq : (box30328_8_gram268_right.bind (run row30328Orientation.signs 32 0x85638653635265325310321063b853b7658331708650b310531063b853b771a5b073a17231726072b052b271b3a072a032a0637086507120a07380736572a372a072607232707230)) = box30328_8_gram270_run0 := by decide +kernel

private def box30328_8_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram270_run0.bind (run row30328Orientation.signs 4 0x8563865363526532))).map Grid.toRows)
private def box30328_8_gram270_run32 : Option (Grid 12) := box30328_8_gram270_run32Rows.map Grid.ofRows
private theorem box30328_8_gram270_run32_eq : (box30328_8_gram270_run0.bind (run row30328Orientation.signs 4 0x8563865363526532)) = box30328_8_gram270_run32 := by decide +kernel

private theorem box30328_8_gram270_run : box30328_8_gram268_right.bind (run row30328Orientation.signs 36 0x85638653635265325310321063b853b7658331708650b310531063b853b771a5b073a17231726072b052b271b3a072a032a0637086507120a07380736572a372a072607232707230) = box30328_8_gram270_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x85638653635265325310321063b853b7658331708650b310531063b853b771a5b073a17231726072b052b271b3a072a032a0637086507120a07380736572a372a072607232707230 box30328_8_gram270_run0_eq (box30328_8_gram270_run32_eq)

def box30328_8_gram270 : Tree 12 := .close 36 0x85638653635265325310321063b853b7658331708650b310531063b853b771a5b073a17231726072b052b271b3a072a032a0637086507120a07380736572a372a072607232707230
private theorem box30328_8_gram270_checked : box30328_8_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram268_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram270_run (by decide +kernel)

def box30328_8_gram268 : Tree 12 := .split 14 0x71a5a17271a5a17272a0a0b571a5b05271203120b210b0a5b0522150 0 7 (123399230123297) box30328_8_gram269 box30328_8_gram270
private theorem box30328_8_gram268_checked : box30328_8_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram266_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram268_run box30328_8_gram268_left_eq box30328_8_gram268_right_eq box30328_8_gram269_checked box30328_8_gram270_checked

def box30328_8_gram266 : Tree 12 := .split 2 0xa1b5ba75 0 5 (123399230123297) box30328_8_gram267 box30328_8_gram268
private theorem box30328_8_gram266_checked : box30328_8_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram265_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram266_run box30328_8_gram266_left_eq box30328_8_gram266_right_eq box30328_8_gram267_checked box30328_8_gram268_checked

private def box30328_8_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram265_right.bind (run row30328Orientation.signs 32 0x865363727632653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b3a5b1a5a1758673b073a3726372b052b3a072a032a071305310b21063b8a3b753b731b7a0b7a2b5b1a571a5b073b052a05171b0b3a08650a120b210a0b7b073a3726072b052a051b3a072a032a0a120b210a0b7b0a7b3768073a372b052a05172a063703270b21065b7a1b765a7b3a7b0a787b5ba75a072607272a07120))).map Grid.toRows)
private def box30328_8_gram271_run0 : Option (Grid 12) := box30328_8_gram271_run0Rows.map Grid.ofRows
private theorem box30328_8_gram271_run0_eq : (box30328_8_gram265_right.bind (run row30328Orientation.signs 32 0x865363727632653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b3a5b1a5a1758673b073a3726372b052b3a072a032a071305310b21063b8a3b753b731b7a0b7a2b5b1a571a5b073b052a05171b0b3a08650a120b210a0b7b073a3726072b052a051b3a072a032a0a120b210a0b7b0a7b3768073a372b052a05172a063703270b21065b7a1b765a7b3a7b0a787b5ba75a072607272a07120)) = box30328_8_gram271_run0 := by decide +kernel

private def box30328_8_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram271_run0.bind (run row30328Orientation.signs 32 0x865363727632653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b3a5b1a5a1758673b073a3726372b052b3a072a032a071305310b21063b8a3b753b731b7a0b7a2b5b1a571a5b073b052a05171b0b3a08650a120b210a0b7))).map Grid.toRows)
private def box30328_8_gram271_run32 : Option (Grid 12) := box30328_8_gram271_run32Rows.map Grid.ofRows
private theorem box30328_8_gram271_run32_eq : (box30328_8_gram271_run0.bind (run row30328Orientation.signs 32 0x865363727632653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b3a5b1a5a1758673b073a3726372b052b3a072a032a071305310b21063b8a3b753b731b7a0b7a2b5b1a571a5b073b052a05171b0b3a08650a120b210a0b7)) = box30328_8_gram271_run32 := by decide +kernel

private def box30328_8_gram271_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram271_run32.bind (run row30328Orientation.signs 15 0x865363727632653272a032a05320321063b8a3b753b731b7a0b7a2b572b5))).map Grid.toRows)
private def box30328_8_gram271_run64 : Option (Grid 12) := box30328_8_gram271_run64Rows.map Grid.ofRows
private theorem box30328_8_gram271_run64_eq : (box30328_8_gram271_run32.bind (run row30328Orientation.signs 15 0x865363727632653272a032a05320321063b8a3b753b731b7a0b7a2b572b5)) = box30328_8_gram271_run64 := by decide +kernel

private theorem box30328_8_gram271_run : box30328_8_gram265_right.bind (run row30328Orientation.signs 79 0x865363727632653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b3a5b1a5a1758673b073a3726372b052b3a072a032a071305310b21063b8a3b753b731b7a0b7a2b5b1a571a5b073b052a05171b0b3a08650a120b210a0b7b073a3726072b052a051b3a072a032a0a120b210a0b7b0a7b3768073a372b052a05172a063703270b21065b7a1b765a7b3a7b0a787b5ba75a072607272a07120) = box30328_8_gram271_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x865363727632653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b3a5b1a5a1758673b073a3726372b052b3a072a032a071305310b21063b8a3b753b731b7a0b7a2b5b1a571a5b073b052a05171b0b3a08650a120b210a0b7b073a3726072b052a051b3a072a032a0a120b210a0b7b0a7b3768073a372b052a05172a063703270b21065b7a1b765a7b3a7b0a787b5ba75a072607272a07120 box30328_8_gram271_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x865363727632653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b3a5b1a5a1758673b073a3726372b052b3a072a032a071305310b21063b8a3b753b731b7a0b7a2b5b1a571a5b073b052a05171b0b3a08650a120b210a0b7 box30328_8_gram271_run32_eq (box30328_8_gram271_run64_eq))

def box30328_8_gram271 : Tree 12 := .close 79 0x865363727632653272a032a05320321063b8a3b753b731b7a0b7a2b572b5a0b5b3a5b1a5a1758673b073a3726372b052b3a072a032a071305310b21063b8a3b753b731b7a0b7a2b5b1a571a5b073b052a05171b0b3a08650a120b210a0b7b073a3726072b052a051b3a072a032a0a120b210a0b7b0a7b3768073a372b052a05172a063703270b21065b7a1b765a7b3a7b0a787b5ba75a072607272a07120
private theorem box30328_8_gram271_checked : box30328_8_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram265_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram271_run (by decide +kernel)

def box30328_8_gram265 : Tree 12 := .split 14 0xa07272a0a07272a06372a07272a03270a07272a0a07272a0a07272a0 5 7 (-138080568547050) box30328_8_gram266 box30328_8_gram271
private theorem box30328_8_gram265_checked : box30328_8_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram264_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram265_run box30328_8_gram265_left_eq box30328_8_gram265_right_eq box30328_8_gram266_checked box30328_8_gram271_checked

private def box30328_8_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram264_right.bind (run row30328Orientation.signs 21 0x607272a03270a07272a06572a07272a0a07272a0a07272a053a7a3726372a07272a03270a07380737230))).map Grid.toRows)
private def box30328_8_gram272_run0 : Option (Grid 12) := box30328_8_gram272_run0Rows.map Grid.ofRows
private theorem box30328_8_gram272_run0_eq : (box30328_8_gram264_right.bind (run row30328Orientation.signs 21 0x607272a03270a07272a06572a07272a0a07272a0a07272a053a7a3726372a07272a03270a07380737230)) = box30328_8_gram272_run0 := by decide +kernel

private theorem box30328_8_gram272_run : box30328_8_gram264_right.bind (run row30328Orientation.signs 21 0x607272a03270a07272a06572a07272a0a07272a0a07272a053a7a3726372a07272a03270a07380737230) = box30328_8_gram272_run0 :=
  box30328_8_gram272_run0_eq

private def box30328_8_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram272_run0 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram272_left : Option (Grid 12) := box30328_8_gram272_leftRows.map Grid.ofRows
private theorem box30328_8_gram272_left_eq : splitChild? row30328Orientation.signs box30328_8_gram272_run0 0 0 5 7 (-138080568547050) false = box30328_8_gram272_left := by decide +kernel

private def box30328_8_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram272_run0 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram272_right : Option (Grid 12) := box30328_8_gram272_rightRows.map Grid.ofRows
private theorem box30328_8_gram272_right_eq : splitChild? row30328Orientation.signs box30328_8_gram272_run0 0 0 5 7 (-138080568547050) true = box30328_8_gram272_right := by decide +kernel

private def box30328_8_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram272_left.bind (run row30328Orientation.signs 31 0x706363b88653b3a0637086506520532063b853b76073b052b3a063708650b21063b8b073b3a2a372a072b0526052b2a032708650b2a7b0a7b0a5ba756572))).map Grid.toRows)
private def box30328_8_gram273_run0 : Option (Grid 12) := box30328_8_gram273_run0Rows.map Grid.ofRows
private theorem box30328_8_gram273_run0_eq : (box30328_8_gram272_left.bind (run row30328Orientation.signs 31 0x706363b88653b3a0637086506520532063b853b76073b052b3a063708650b21063b8b073b3a2a372a072b0526052b2a032708650b2a7b0a7b0a5ba756572)) = box30328_8_gram273_run0 := by decide +kernel

private theorem box30328_8_gram273_run : box30328_8_gram272_left.bind (run row30328Orientation.signs 31 0x706363b88653b3a0637086506520532063b853b76073b052b3a063708650b21063b8b073b3a2a372a072b0526052b2a032708650b2a7b0a7b0a5ba756572) = box30328_8_gram273_run0 :=
  box30328_8_gram273_run0_eq

def box30328_8_gram273 : Tree 12 := .close 31 0x706363b88653b3a0637086506520532063b853b76073b052b3a063708650b21063b8b073b3a2a372a072b0526052b2a032708650b2a7b0a7b0a5ba756572
private theorem box30328_8_gram273_checked : box30328_8_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram272_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram273_run (by decide +kernel)

private def box30328_8_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram272_right.bind (run row30328Orientation.signs 32 0x5320321053763276317671a56385a13286b061b086507130652061205310a3b753b7b3a5b073607380533152b0526370b21063b8a3b753b7b3a7b0a7b3a5ba75a372327086505320))).map Grid.toRows)
private def box30328_8_gram274_run0 : Option (Grid 12) := box30328_8_gram274_run0Rows.map Grid.ofRows
private theorem box30328_8_gram274_run0_eq : (box30328_8_gram272_right.bind (run row30328Orientation.signs 32 0x5320321053763276317671a56385a13286b061b086507130652061205310a3b753b7b3a5b073607380533152b0526370b21063b8a3b753b7b3a7b0a7b3a5ba75a372327086505320)) = box30328_8_gram274_run0 := by decide +kernel

private def box30328_8_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram274_run0.bind (run row30328Orientation.signs 4 0x5320321053763276))).map Grid.toRows)
private def box30328_8_gram274_run32 : Option (Grid 12) := box30328_8_gram274_run32Rows.map Grid.ofRows
private theorem box30328_8_gram274_run32_eq : (box30328_8_gram274_run0.bind (run row30328Orientation.signs 4 0x5320321053763276)) = box30328_8_gram274_run32 := by decide +kernel

private theorem box30328_8_gram274_run : box30328_8_gram272_right.bind (run row30328Orientation.signs 36 0x5320321053763276317671a56385a13286b061b086507130652061205310a3b753b7b3a5b073607380533152b0526370b21063b8a3b753b7b3a7b0a7b3a5ba75a372327086505320) = box30328_8_gram274_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x5320321053763276317671a56385a13286b061b086507130652061205310a3b753b7b3a5b073607380533152b0526370b21063b8a3b753b7b3a7b0a7b3a5ba75a372327086505320 box30328_8_gram274_run0_eq (box30328_8_gram274_run32_eq)

def box30328_8_gram274 : Tree 12 := .close 36 0x5320321053763276317671a56385a13286b061b086507130652061205310a3b753b7b3a5b073607380533152b0526370b21063b8a3b753b7b3a7b0a7b3a5ba75a372327086505320
private theorem box30328_8_gram274_checked : box30328_8_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram272_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram274_run (by decide +kernel)

def box30328_8_gram272 : Tree 12 := .split 21 0x607272a03270a07272a06572a07272a0a07272a0a07272a053a7a3726372a07272a03270a07380737230 5 7 (-138080568547050) box30328_8_gram273 box30328_8_gram274
private theorem box30328_8_gram272_checked : box30328_8_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram264_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram272_run box30328_8_gram272_left_eq box30328_8_gram272_right_eq box30328_8_gram273_checked box30328_8_gram274_checked

def box30328_8_gram264 : Tree 12 := .split 3 0x3120a0b52150 0 7 (135120817922785) box30328_8_gram265 box30328_8_gram272
theorem box30328_8_gram264_checked : box30328_8_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram263_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram264_run box30328_8_gram264_left_eq box30328_8_gram264_right_eq box30328_8_gram265_checked box30328_8_gram272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

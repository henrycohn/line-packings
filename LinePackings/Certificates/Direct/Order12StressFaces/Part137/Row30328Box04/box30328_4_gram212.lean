module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_4_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram211_left.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_4_gram212_run0 : Option (Grid 12) := box30328_4_gram212_run0Rows.map Grid.ofRows
private theorem box30328_4_gram212_run0_eq : (box30328_4_gram211_left.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_4_gram212_run0 := by decide +kernel

private theorem box30328_4_gram212_run : box30328_4_gram211_left.bind (run row30328Orientation.signs 2 0x31202150) = box30328_4_gram212_run0 :=
  box30328_4_gram212_run0_eq

private def box30328_4_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram212_run0 0 0 0 7 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram212_left : Option (Grid 12) := box30328_4_gram212_leftRows.map Grid.ofRows
private theorem box30328_4_gram212_left_eq : splitChild? row30328Orientation.signs box30328_4_gram212_run0 0 0 0 7 (133852244287610) false = box30328_4_gram212_left := by decide +kernel

private def box30328_4_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram212_run0 0 0 0 7 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram212_right : Option (Grid 12) := box30328_4_gram212_rightRows.map Grid.ofRows
private theorem box30328_4_gram212_right_eq : splitChild? row30328Orientation.signs box30328_4_gram212_run0 0 0 0 7 (133852244287610) true = box30328_4_gram212_right := by decide +kernel

private def box30328_4_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram212_left.bind (run row30328Orientation.signs 2 0x712072a0))).map Grid.toRows)
private def box30328_4_gram213_run0 : Option (Grid 12) := box30328_4_gram213_run0Rows.map Grid.ofRows
private theorem box30328_4_gram213_run0_eq : (box30328_4_gram212_left.bind (run row30328Orientation.signs 2 0x712072a0)) = box30328_4_gram213_run0 := by decide +kernel

private theorem box30328_4_gram213_run : box30328_4_gram212_left.bind (run row30328Orientation.signs 2 0x712072a0) = box30328_4_gram213_run0 :=
  box30328_4_gram213_run0_eq

private def box30328_4_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram213_run0 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram213_left : Option (Grid 12) := box30328_4_gram213_leftRows.map Grid.ofRows
private theorem box30328_4_gram213_left_eq : splitChild? row30328Orientation.signs box30328_4_gram213_run0 0 0 5 7 (-136189205807270) false = box30328_4_gram213_left := by decide +kernel

private def box30328_4_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram213_run0 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram213_right : Option (Grid 12) := box30328_4_gram213_rightRows.map Grid.ofRows
private theorem box30328_4_gram213_right_eq : splitChild? row30328Orientation.signs box30328_4_gram213_run0 0 0 5 7 (-136189205807270) true = box30328_4_gram213_right := by decide +kernel

private def box30328_4_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram213_left.bind (run row30328Orientation.signs 18 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a072))).map Grid.toRows)
private def box30328_4_gram214_run0 : Option (Grid 12) := box30328_4_gram214_run0Rows.map Grid.ofRows
private theorem box30328_4_gram214_run0_eq : (box30328_4_gram213_left.bind (run row30328Orientation.signs 18 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a072)) = box30328_4_gram214_run0 := by decide +kernel

private theorem box30328_4_gram214_run : box30328_4_gram213_left.bind (run row30328Orientation.signs 18 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a072) = box30328_4_gram214_run0 :=
  box30328_4_gram214_run0_eq

private def box30328_4_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram214_run0 0 0 0 5 (122042372851237) false).map Grid.toRows)
private def box30328_4_gram214_left : Option (Grid 12) := box30328_4_gram214_leftRows.map Grid.ofRows
private theorem box30328_4_gram214_left_eq : splitChild? row30328Orientation.signs box30328_4_gram214_run0 0 0 0 5 (122042372851237) false = box30328_4_gram214_left := by decide +kernel

private def box30328_4_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram214_run0 0 0 0 5 (122042372851237) true).map Grid.toRows)
private def box30328_4_gram214_right : Option (Grid 12) := box30328_4_gram214_rightRows.map Grid.ofRows
private theorem box30328_4_gram214_right_eq : splitChild? row30328Orientation.signs box30328_4_gram214_run0 0 0 0 5 (122042372851237) true = box30328_4_gram214_right := by decide +kernel

private def box30328_4_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram214_left.bind (run row30328Orientation.signs 32 0x327676856385867587537253637265b05320321063b853b7b0733172b3a086507210321072b571a5b073b3a26572a372a1723172a0726072b052b271a0513270721071a5a17271202150))).map Grid.toRows)
private def box30328_4_gram215_run0 : Option (Grid 12) := box30328_4_gram215_run0Rows.map Grid.ofRows
private theorem box30328_4_gram215_run0_eq : (box30328_4_gram214_left.bind (run row30328Orientation.signs 32 0x327676856385867587537253637265b05320321063b853b7b0733172b3a086507210321072b571a5b073b3a26572a372a1723172a0726072b052b271a0513270721071a5a17271202150)) = box30328_4_gram215_run0 := by decide +kernel

private def box30328_4_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram215_run0.bind (run row30328Orientation.signs 5 0x32767685638586758753))).map Grid.toRows)
private def box30328_4_gram215_run32 : Option (Grid 12) := box30328_4_gram215_run32Rows.map Grid.ofRows
private theorem box30328_4_gram215_run32_eq : (box30328_4_gram215_run0.bind (run row30328Orientation.signs 5 0x32767685638586758753)) = box30328_4_gram215_run32 := by decide +kernel

private theorem box30328_4_gram215_run : box30328_4_gram214_left.bind (run row30328Orientation.signs 37 0x327676856385867587537253637265b05320321063b853b7b0733172b3a086507210321072b571a5b073b3a26572a372a1723172a0726072b052b271a0513270721071a5a17271202150) = box30328_4_gram215_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x327676856385867587537253637265b05320321063b853b7b0733172b3a086507210321072b571a5b073b3a26572a372a1723172a0726072b052b271a0513270721071a5a17271202150 box30328_4_gram215_run0_eq (box30328_4_gram215_run32_eq)

def box30328_4_gram215 : Tree 12 := .close 37 0x327676856385867587537253637265b05320321063b853b7b0733172b3a086507210321072b571a5b073b3a26572a372a1723172a0726072b052b271a0513270721071a5a17271202150
private theorem box30328_4_gram215_checked : box30328_4_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram214_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram215_run (by decide +kernel)

private def box30328_4_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram214_right.bind (run row30328Orientation.signs 32 0x6583857387536372876286b065b072a086505320321053b7b073a2538253805365b2a372a0726072a051b25031508230b31053107210321053b772b571a5b073a1723172b052b3a0b21072103210a0b771a5b073a372a1723172b052b271a051b3a071307210321071a5a372a1723172a072b052b271a0513270721071a5a172721071a5a17272a071203120a0b571a5b0a5a172b0522150))).map Grid.toRows)
private def box30328_4_gram216_run0 : Option (Grid 12) := box30328_4_gram216_run0Rows.map Grid.ofRows
private theorem box30328_4_gram216_run0_eq : (box30328_4_gram214_right.bind (run row30328Orientation.signs 32 0x6583857387536372876286b065b072a086505320321053b7b073a2538253805365b2a372a0726072a051b25031508230b31053107210321053b772b571a5b073a1723172b052b3a0b21072103210a0b771a5b073a372a1723172b052b271a051b3a071307210321071a5a372a1723172a072b052b271a0513270721071a5a172721071a5a17272a071203120a0b571a5b0a5a172b0522150)) = box30328_4_gram216_run0 := by decide +kernel

private def box30328_4_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram216_run0.bind (run row30328Orientation.signs 32 0x6583857387536372876286b065b072a086505320321053b7b073a2538253805365b2a372a0726072a051b25031508230b31053107210321053b772b571a5b073a1723172b052b3a0b21072103210a0b771a5b073a372a172))).map Grid.toRows)
private def box30328_4_gram216_run32 : Option (Grid 12) := box30328_4_gram216_run32Rows.map Grid.ofRows
private theorem box30328_4_gram216_run32_eq : (box30328_4_gram216_run0.bind (run row30328Orientation.signs 32 0x6583857387536372876286b065b072a086505320321053b7b073a2538253805365b2a372a0726072a051b25031508230b31053107210321053b772b571a5b073a1723172b052b3a0b21072103210a0b771a5b073a372a172)) = box30328_4_gram216_run32 := by decide +kernel

private def box30328_4_gram216_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram216_run32.bind (run row30328Orientation.signs 12 0x6583857387536372876286b065b072a086505320321053b7))).map Grid.toRows)
private def box30328_4_gram216_run64 : Option (Grid 12) := box30328_4_gram216_run64Rows.map Grid.ofRows
private theorem box30328_4_gram216_run64_eq : (box30328_4_gram216_run32.bind (run row30328Orientation.signs 12 0x6583857387536372876286b065b072a086505320321053b7)) = box30328_4_gram216_run64 := by decide +kernel

private theorem box30328_4_gram216_run : box30328_4_gram214_right.bind (run row30328Orientation.signs 76 0x6583857387536372876286b065b072a086505320321053b7b073a2538253805365b2a372a0726072a051b25031508230b31053107210321053b772b571a5b073a1723172b052b3a0b21072103210a0b771a5b073a372a1723172b052b271a051b3a071307210321071a5a372a1723172a072b052b271a0513270721071a5a172721071a5a17272a071203120a0b571a5b0a5a172b0522150) = box30328_4_gram216_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x6583857387536372876286b065b072a086505320321053b7b073a2538253805365b2a372a0726072a051b25031508230b31053107210321053b772b571a5b073a1723172b052b3a0b21072103210a0b771a5b073a372a1723172b052b271a051b3a071307210321071a5a372a1723172a072b052b271a0513270721071a5a172721071a5a17272a071203120a0b571a5b0a5a172b0522150 box30328_4_gram216_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x6583857387536372876286b065b072a086505320321053b7b073a2538253805365b2a372a0726072a051b25031508230b31053107210321053b772b571a5b073a1723172b052b3a0b21072103210a0b771a5b073a372a172 box30328_4_gram216_run32_eq (box30328_4_gram216_run64_eq))

def box30328_4_gram216 : Tree 12 := .close 76 0x6583857387536372876286b065b072a086505320321053b7b073a2538253805365b2a372a0726072a051b25031508230b31053107210321053b772b571a5b073a1723172b052b3a0b21072103210a0b771a5b073a372a1723172b052b271a051b3a071307210321071a5a372a1723172a072b052b271a0513270721071a5a172721071a5a17272a071203120a0b571a5b0a5a172b0522150
private theorem box30328_4_gram216_checked : box30328_4_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram214_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram216_run (by decide +kernel)

def box30328_4_gram214 : Tree 12 := .split 18 0x72a0a07272a0a07272a0a07272a0a07272a0a07272a071a5a07272a0a1b5b2a5ba75a072 0 5 (122042372851237) box30328_4_gram215 box30328_4_gram216
private theorem box30328_4_gram214_checked : box30328_4_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram213_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram214_run box30328_4_gram214_left_eq box30328_4_gram214_right_eq box30328_4_gram215_checked box30328_4_gram216_checked

private def box30328_4_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram213_right.bind (run row30328Orientation.signs 24 0x705353705320321053b731b7b1a571a5a17571b0b3a0a370a120a0b7b0a771a5b052a051b210a1b7b3a7b0a7ba75b052))).map Grid.toRows)
private def box30328_4_gram217_run0 : Option (Grid 12) := box30328_4_gram217_run0Rows.map Grid.ofRows
private theorem box30328_4_gram217_run0_eq : (box30328_4_gram213_right.bind (run row30328Orientation.signs 24 0x705353705320321053b731b7b1a571a5a17571b0b3a0a370a120a0b7b0a771a5b052a051b210a1b7b3a7b0a7ba75b052)) = box30328_4_gram217_run0 := by decide +kernel

private theorem box30328_4_gram217_run : box30328_4_gram213_right.bind (run row30328Orientation.signs 24 0x705353705320321053b731b7b1a571a5a17571b0b3a0a370a120a0b7b0a771a5b052a051b210a1b7b3a7b0a7ba75b052) = box30328_4_gram217_run0 :=
  box30328_4_gram217_run0_eq

def box30328_4_gram217 : Tree 12 := .close 24 0x705353705320321053b731b7b1a571a5a17571b0b3a0a370a120a0b7b0a771a5b052a051b210a1b7b3a7b0a7ba75b052
private theorem box30328_4_gram217_checked : box30328_4_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram213_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram217_run (by decide +kernel)

def box30328_4_gram213 : Tree 12 := .split 2 0x712072a0 5 7 (-136189205807270) box30328_4_gram214 box30328_4_gram217
private theorem box30328_4_gram213_checked : box30328_4_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram212_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram213_run box30328_4_gram213_left_eq box30328_4_gram213_right_eq box30328_4_gram214_checked box30328_4_gram217_checked

private def box30328_4_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram212_right.bind (run row30328Orientation.signs 32 0x53a7b376b073a3726372a07272a032a063b8b376a3726372a07272a032a0865063b8b376a3726372a072607272a032a0865063b8b3766572a372a072607272a032a06370a072607272a0865063b8b3766572a372a072607272a06370a07272a0a072607272a032708650a072607272a0a07272a06372a07272a0a073807332707230))).map Grid.toRows)
private def box30328_4_gram218_run0 : Option (Grid 12) := box30328_4_gram218_run0Rows.map Grid.ofRows
private theorem box30328_4_gram218_run0_eq : (box30328_4_gram212_right.bind (run row30328Orientation.signs 32 0x53a7b376b073a3726372a07272a032a063b8b376a3726372a07272a032a0865063b8b376a3726372a072607272a032a0865063b8b3766572a372a072607272a032a06370a072607272a0865063b8b3766572a372a072607272a06370a07272a0a072607272a032708650a072607272a0a07272a06372a07272a0a073807332707230)) = box30328_4_gram218_run0 := by decide +kernel

private def box30328_4_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram218_run0.bind (run row30328Orientation.signs 32 0x53a7b376b073a3726372a07272a032a063b8b376a3726372a07272a032a0865063b8b376a3726372a072607272a032a0865063b8b3766572a372a072607272a032a0))).map Grid.toRows)
private def box30328_4_gram218_run32 : Option (Grid 12) := box30328_4_gram218_run32Rows.map Grid.ofRows
private theorem box30328_4_gram218_run32_eq : (box30328_4_gram218_run0.bind (run row30328Orientation.signs 32 0x53a7b376b073a3726372a07272a032a063b8b376a3726372a07272a032a0865063b8b376a3726372a072607272a032a0865063b8b3766572a372a072607272a032a0)) = box30328_4_gram218_run32 := by decide +kernel

private def box30328_4_gram218_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram218_run32.bind (run row30328Orientation.signs 1 0x53a7))).map Grid.toRows)
private def box30328_4_gram218_run64 : Option (Grid 12) := box30328_4_gram218_run64Rows.map Grid.ofRows
private theorem box30328_4_gram218_run64_eq : (box30328_4_gram218_run32.bind (run row30328Orientation.signs 1 0x53a7)) = box30328_4_gram218_run64 := by decide +kernel

private theorem box30328_4_gram218_run : box30328_4_gram212_right.bind (run row30328Orientation.signs 65 0x53a7b376b073a3726372a07272a032a063b8b376a3726372a07272a032a0865063b8b376a3726372a072607272a032a0865063b8b3766572a372a072607272a032a06370a072607272a0865063b8b3766572a372a072607272a06370a07272a0a072607272a032708650a072607272a0a07272a06372a07272a0a073807332707230) = box30328_4_gram218_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x53a7b376b073a3726372a07272a032a063b8b376a3726372a07272a032a0865063b8b376a3726372a072607272a032a0865063b8b3766572a372a072607272a032a06370a072607272a0865063b8b3766572a372a072607272a06370a07272a0a072607272a032708650a072607272a0a07272a06372a07272a0a073807332707230 box30328_4_gram218_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x53a7b376b073a3726372a07272a032a063b8b376a3726372a07272a032a0865063b8b376a3726372a072607272a032a0865063b8b3766572a372a072607272a032a0 box30328_4_gram218_run32_eq (box30328_4_gram218_run64_eq))

private def box30328_4_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram218_run64 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram218_left : Option (Grid 12) := box30328_4_gram218_leftRows.map Grid.ofRows
private theorem box30328_4_gram218_left_eq : splitChild? row30328Orientation.signs box30328_4_gram218_run64 0 0 5 7 (-136189205807270) false = box30328_4_gram218_left := by decide +kernel

private def box30328_4_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram218_run64 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram218_right : Option (Grid 12) := box30328_4_gram218_rightRows.map Grid.ofRows
private theorem box30328_4_gram218_right_eq : splitChild? row30328Orientation.signs box30328_4_gram218_run64 0 0 5 7 (-136189205807270) true = box30328_4_gram218_right := by decide +kernel

private def box30328_4_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram218_left.bind (run row30328Orientation.signs 32 0x321032878276317671a5768563858675876565836372a1b061b03270726087306520612080b6b07360738053b0526052b3a072a086506520b21063b853b782b6b0736073b3a26572a372a072b0526052b2a072a032a0865063b8b2a7b3a5ba75b0736572a372a0726072b05272a032a05320b210))).map Grid.toRows)
private def box30328_4_gram219_run0 : Option (Grid 12) := box30328_4_gram219_run0Rows.map Grid.ofRows
private theorem box30328_4_gram219_run0_eq : (box30328_4_gram218_left.bind (run row30328Orientation.signs 32 0x321032878276317671a5768563858675876565836372a1b061b03270726087306520612080b6b07360738053b0526052b3a072a086506520b21063b853b782b6b0736073b3a26572a372a072b0526052b2a072a032a0865063b8b2a7b3a5ba75b0736572a372a0726072b05272a032a05320b210)) = box30328_4_gram219_run0 := by decide +kernel

private def box30328_4_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram219_run0.bind (run row30328Orientation.signs 26 0x321032878276317671a5768563858675876565836372a1b061b03270726087306520612080b6b07360738053b0526052b3a072a0))).map Grid.toRows)
private def box30328_4_gram219_run32 : Option (Grid 12) := box30328_4_gram219_run32Rows.map Grid.ofRows
private theorem box30328_4_gram219_run32_eq : (box30328_4_gram219_run0.bind (run row30328Orientation.signs 26 0x321032878276317671a5768563858675876565836372a1b061b03270726087306520612080b6b07360738053b0526052b3a072a0)) = box30328_4_gram219_run32 := by decide +kernel

private theorem box30328_4_gram219_run : box30328_4_gram218_left.bind (run row30328Orientation.signs 58 0x321032878276317671a5768563858675876565836372a1b061b03270726087306520612080b6b07360738053b0526052b3a072a086506520b21063b853b782b6b0736073b3a26572a372a072b0526052b2a072a032a0865063b8b2a7b3a5ba75b0736572a372a0726072b05272a032a05320b210) = box30328_4_gram219_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x321032878276317671a5768563858675876565836372a1b061b03270726087306520612080b6b07360738053b0526052b3a072a086506520b21063b853b782b6b0736073b3a26572a372a072b0526052b2a072a032a0865063b8b2a7b3a5ba75b0736572a372a0726072b05272a032a05320b210 box30328_4_gram219_run0_eq (box30328_4_gram219_run32_eq)

def box30328_4_gram219 : Tree 12 := .close 58 0x321032878276317671a5768563858675876565836372a1b061b03270726087306520612080b6b07360738053b0526052b3a072a086506520b21063b853b782b6b0736073b3a26572a372a072b0526052b2a072a032a0865063b8b2a7b3a5ba75b0736572a372a0726072b05272a032a05320b210
private theorem box30328_4_gram219_checked : box30328_4_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram218_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram219_run (by decide +kernel)

private def box30328_4_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram218_right.bind (run row30328Orientation.signs 20 0x652060b880b665838673b073607380536372b0523250b21063b853b7b3a7b0a787b5b3a5ba755320))).map Grid.toRows)
private def box30328_4_gram220_run0 : Option (Grid 12) := box30328_4_gram220_run0Rows.map Grid.ofRows
private theorem box30328_4_gram220_run0_eq : (box30328_4_gram218_right.bind (run row30328Orientation.signs 20 0x652060b880b665838673b073607380536372b0523250b21063b853b7b3a7b0a787b5b3a5ba755320)) = box30328_4_gram220_run0 := by decide +kernel

private theorem box30328_4_gram220_run : box30328_4_gram218_right.bind (run row30328Orientation.signs 20 0x652060b880b665838673b073607380536372b0523250b21063b853b7b3a7b0a787b5b3a5ba755320) = box30328_4_gram220_run0 :=
  box30328_4_gram220_run0_eq

def box30328_4_gram220 : Tree 12 := .close 20 0x652060b880b665838673b073607380536372b0523250b21063b853b7b3a7b0a787b5b3a5ba755320
private theorem box30328_4_gram220_checked : box30328_4_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram218_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram220_run (by decide +kernel)

def box30328_4_gram218 : Tree 12 := .split 65 0x53a7b376b073a3726372a07272a032a063b8b376a3726372a07272a032a0865063b8b376a3726372a072607272a032a0865063b8b3766572a372a072607272a032a06370a072607272a0865063b8b3766572a372a072607272a06370a07272a0a072607272a032708650a072607272a0a07272a06372a07272a0a073807332707230 5 7 (-136189205807270) box30328_4_gram219 box30328_4_gram220
private theorem box30328_4_gram218_checked : box30328_4_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram212_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram218_run box30328_4_gram218_left_eq box30328_4_gram218_right_eq box30328_4_gram219_checked box30328_4_gram220_checked

def box30328_4_gram212 : Tree 12 := .split 2 0x31202150 0 7 (133852244287610) box30328_4_gram213 box30328_4_gram218
theorem box30328_4_gram212_checked : box30328_4_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram211_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram212_run box30328_4_gram212_left_eq box30328_4_gram212_right_eq box30328_4_gram213_checked box30328_4_gram218_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

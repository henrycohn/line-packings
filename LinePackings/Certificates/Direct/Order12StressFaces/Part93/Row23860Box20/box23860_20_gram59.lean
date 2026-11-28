module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

/-! # Gram checks for row 23860 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23860_20_gram59_run : box23860_20_gram47_right.bind (run row23860Orientation.signs 0 0x0) = box23860_20_gram47_right :=
  run_from_zero row23860Orientation.signs 0 box23860_20_gram47_right

private def box23860_20_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram47_right 0 0 1 11 (103296592444767) false).map Grid.toRows)
private def box23860_20_gram59_left : Option (Grid 12) := box23860_20_gram59_leftRows.map Grid.ofRows
private theorem box23860_20_gram59_left_eq : splitChild? row23860Orientation.signs box23860_20_gram47_right 0 0 1 11 (103296592444767) false = box23860_20_gram59_left := by decide +kernel

private def box23860_20_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram47_right 0 0 1 11 (103296592444767) true).map Grid.toRows)
private def box23860_20_gram59_right : Option (Grid 12) := box23860_20_gram59_rightRows.map Grid.ofRows
private theorem box23860_20_gram59_right_eq : splitChild? row23860Orientation.signs box23860_20_gram47_right 0 0 1 11 (103296592444767) true = box23860_20_gram59_right := by decide +kernel

private def box23860_20_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram59_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_20_gram60_run0 : Option (Grid 12) := box23860_20_gram60_run0Rows.map Grid.ofRows
private theorem box23860_20_gram60_run0_eq : (box23860_20_gram59_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_20_gram60_run0 := by decide +kernel

private theorem box23860_20_gram60_run : box23860_20_gram59_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_20_gram60_run0 :=
  box23860_20_gram60_run0_eq

private def box23860_20_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram60_run0 0 0 0 5 (197420697097418) false).map Grid.toRows)
private def box23860_20_gram60_left : Option (Grid 12) := box23860_20_gram60_leftRows.map Grid.ofRows
private theorem box23860_20_gram60_left_eq : splitChild? row23860Orientation.signs box23860_20_gram60_run0 0 0 0 5 (197420697097418) false = box23860_20_gram60_left := by decide +kernel

private def box23860_20_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram60_run0 0 0 0 5 (197420697097418) true).map Grid.toRows)
private def box23860_20_gram60_right : Option (Grid 12) := box23860_20_gram60_rightRows.map Grid.ofRows
private theorem box23860_20_gram60_right_eq : splitChild? row23860Orientation.signs box23860_20_gram60_run0 0 0 0 5 (197420697097418) true = box23860_20_gram60_right := by decide +kernel

private def box23860_20_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram60_left.bind (run row23860Orientation.signs 10 0xa5413210a1436052435140512150654095305310))).map Grid.toRows)
private def box23860_20_gram61_run0 : Option (Grid 12) := box23860_20_gram61_run0Rows.map Grid.ofRows
private theorem box23860_20_gram61_run0_eq : (box23860_20_gram60_left.bind (run row23860Orientation.signs 10 0xa5413210a1436052435140512150654095305310)) = box23860_20_gram61_run0 := by decide +kernel

private theorem box23860_20_gram61_run : box23860_20_gram60_left.bind (run row23860Orientation.signs 10 0xa5413210a1436052435140512150654095305310) = box23860_20_gram61_run0 :=
  box23860_20_gram61_run0_eq

private def box23860_20_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram61_run0 0 0 1 11 (97661530046158) false).map Grid.toRows)
private def box23860_20_gram61_left : Option (Grid 12) := box23860_20_gram61_leftRows.map Grid.ofRows
private theorem box23860_20_gram61_left_eq : splitChild? row23860Orientation.signs box23860_20_gram61_run0 0 0 1 11 (97661530046158) false = box23860_20_gram61_left := by decide +kernel

private def box23860_20_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram61_run0 0 0 1 11 (97661530046158) true).map Grid.toRows)
private def box23860_20_gram61_right : Option (Grid 12) := box23860_20_gram61_rightRows.map Grid.ofRows
private theorem box23860_20_gram61_right_eq : splitChild? row23860Orientation.signs box23860_20_gram61_run0 0 0 1 11 (97661530046158) true = box23860_20_gram61_right := by decide +kernel

private def box23860_20_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram61_left.bind (run row23860Orientation.signs 32 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b963a9a3b8a895a875a543a043a072ba40a640a3b9a3b8a895a875a543a243a043a072ba40a3b9a0b9a396a243a072a690ba40a39698b3a243a072a690a6406340a0b9a396a243a072634264b0a690ba40a640a3406340a2403240a0b94253a07265b1a6b061b0b960ba40a243a043a0726042a0b1ba40a395a543a243a0723240a1b4a39442539543a24394b064b0b960ba403240a394ba644253a043a0726042703243514051953194b064b091b0b9603240b31061b57385425385b154b1b051))).map Grid.toRows)
private def box23860_20_gram62_run0 : Option (Grid 12) := box23860_20_gram62_run0Rows.map Grid.ofRows
private theorem box23860_20_gram62_run0_eq : (box23860_20_gram61_left.bind (run row23860Orientation.signs 32 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b963a9a3b8a895a875a543a043a072ba40a640a3b9a3b8a895a875a543a243a043a072ba40a3b9a0b9a396a243a072a690ba40a39698b3a243a072a690a6406340a0b9a396a243a072634264b0a690ba40a640a3406340a2403240a0b94253a07265b1a6b061b0b960ba40a243a043a0726042a0b1ba40a395a543a243a0723240a1b4a39442539543a24394b064b0b960ba403240a394ba644253a043a0726042703243514051953194b064b091b0b9603240b31061b57385425385b154b1b051)) = box23860_20_gram62_run0 := by decide +kernel

private def box23860_20_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram62_run0.bind (run row23860Orientation.signs 32 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b963a9a3b8a895a875a543a043a072ba40a640a3b9a3b8a895a875a543a243a043a072ba40a3b9a0b9a396a243a072a690ba40a39698b3a243a072a690a6406340a0b9a396a243a072634264b0a690ba40a640a3406340a2403240a0b94253a07265b1a6b061b0b960ba40a243a043a0726042a0b1ba40a395a543a243a0723240))).map Grid.toRows)
private def box23860_20_gram62_run32 : Option (Grid 12) := box23860_20_gram62_run32Rows.map Grid.ofRows
private theorem box23860_20_gram62_run32_eq : (box23860_20_gram62_run0.bind (run row23860Orientation.signs 32 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b963a9a3b8a895a875a543a043a072ba40a640a3b9a3b8a895a875a543a243a043a072ba40a3b9a0b9a396a243a072a690ba40a39698b3a243a072a690a6406340a0b9a396a243a072634264b0a690ba40a640a3406340a2403240a0b94253a07265b1a6b061b0b960ba40a243a043a0726042a0b1ba40a395a543a243a0723240)) = box23860_20_gram62_run32 := by decide +kernel

private def box23860_20_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram62_run32.bind (run row23860Orientation.signs 32 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b963a9a3b8a895a875a543a043a072ba40a640a3b9a3b8a895a875a543a243a043a072ba40a3b9a0b9a396a243a072a690ba40a39698b3a243a072a690a6406340))).map Grid.toRows)
private def box23860_20_gram62_run64 : Option (Grid 12) := box23860_20_gram62_run64Rows.map Grid.ofRows
private theorem box23860_20_gram62_run64_eq : (box23860_20_gram62_run32.bind (run row23860Orientation.signs 32 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b963a9a3b8a895a875a543a043a072ba40a640a3b9a3b8a895a875a543a243a043a072ba40a3b9a0b9a396a243a072a690ba40a39698b3a243a072a690a6406340)) = box23860_20_gram62_run64 := by decide +kernel

private def box23860_20_gram62_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram62_run64.bind (run row23860Orientation.signs 16 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b9))).map Grid.toRows)
private def box23860_20_gram62_run96 : Option (Grid 12) := box23860_20_gram62_run96Rows.map Grid.ofRows
private theorem box23860_20_gram62_run96_eq : (box23860_20_gram62_run64.bind (run row23860Orientation.signs 16 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b9)) = box23860_20_gram62_run96 := by decide +kernel

private theorem box23860_20_gram62_run : box23860_20_gram61_left.bind (run row23860Orientation.signs 112 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b963a9a3b8a895a875a543a043a072ba40a640a3b9a3b8a895a875a543a243a043a072ba40a3b9a0b9a396a243a072a690ba40a39698b3a243a072a690a6406340a0b9a396a243a072634264b0a690ba40a640a3406340a2403240a0b94253a07265b1a6b061b0b960ba40a243a043a0726042a0b1ba40a395a543a243a0723240a1b4a39442539543a24394b064b0b960ba403240a394ba644253a043a0726042703243514051953194b064b091b0b9603240b31061b57385425385b154b1b051) = box23860_20_gram62_run96 :=
  run_from_eq row23860Orientation.signs 32 80 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b963a9a3b8a895a875a543a043a072ba40a640a3b9a3b8a895a875a543a243a043a072ba40a3b9a0b9a396a243a072a690ba40a39698b3a243a072a690a6406340a0b9a396a243a072634264b0a690ba40a640a3406340a2403240a0b94253a07265b1a6b061b0b960ba40a243a043a0726042a0b1ba40a395a543a243a0723240a1b4a39442539543a24394b064b0b960ba403240a394ba644253a043a0726042703243514051953194b064b091b0b9603240b31061b57385425385b154b1b051 box23860_20_gram62_run0_eq (run_from_eq row23860Orientation.signs 32 48 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b963a9a3b8a895a875a543a043a072ba40a640a3b9a3b8a895a875a543a243a043a072ba40a3b9a0b9a396a243a072a690ba40a39698b3a243a072a690a6406340a0b9a396a243a072634264b0a690ba40a640a3406340a2403240a0b94253a07265b1a6b061b0b960ba40a243a043a0726042a0b1ba40a395a543a243a0723240 box23860_20_gram62_run32_eq (run_from_eq row23860Orientation.signs 32 16 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b963a9a3b8a895a875a543a043a072ba40a640a3b9a3b8a895a875a543a243a043a072ba40a3b9a0b9a396a243a072a690ba40a39698b3a243a072a690a6406340 box23860_20_gram62_run64_eq (box23860_20_gram62_run96_eq)))

private def box23860_20_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram62_run96 0 0 0 5 (192297565565474) false).map Grid.toRows)
private def box23860_20_gram62_left : Option (Grid 12) := box23860_20_gram62_leftRows.map Grid.ofRows
private theorem box23860_20_gram62_left_eq : splitChild? row23860Orientation.signs box23860_20_gram62_run96 0 0 0 5 (192297565565474) false = box23860_20_gram62_left := by decide +kernel

private def box23860_20_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram62_run96 0 0 0 5 (192297565565474) true).map Grid.toRows)
private def box23860_20_gram62_right : Option (Grid 12) := box23860_20_gram62_rightRows.map Grid.ofRows
private theorem box23860_20_gram62_right_eq : splitChild? row23860Orientation.signs box23860_20_gram62_run96 0 0 0 5 (192297565565474) true = box23860_20_gram62_right := by decide +kernel

private def box23860_20_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram62_left.bind (run row23860Orientation.signs 3 0xb051b031b360))).map Grid.toRows)
private def box23860_20_gram63_run0 : Option (Grid 12) := box23860_20_gram63_run0Rows.map Grid.ofRows
private theorem box23860_20_gram63_run0_eq : (box23860_20_gram62_left.bind (run row23860Orientation.signs 3 0xb051b031b360)) = box23860_20_gram63_run0 := by decide +kernel

private theorem box23860_20_gram63_run : box23860_20_gram62_left.bind (run row23860Orientation.signs 3 0xb051b031b360) = box23860_20_gram63_run0 :=
  box23860_20_gram63_run0_eq

def box23860_20_gram63 : Tree 12 := .close 3 0xb051b031b360
private theorem box23860_20_gram63_checked : box23860_20_gram63.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram62_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram63_run (by decide +kernel)

private def box23860_20_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram62_right.bind (run row23860Orientation.signs 11 0x503253b132b1b261b351b251b3602150324061305310))).map Grid.toRows)
private def box23860_20_gram64_run0 : Option (Grid 12) := box23860_20_gram64_run0Rows.map Grid.ofRows
private theorem box23860_20_gram64_run0_eq : (box23860_20_gram62_right.bind (run row23860Orientation.signs 11 0x503253b132b1b261b351b251b3602150324061305310)) = box23860_20_gram64_run0 := by decide +kernel

private theorem box23860_20_gram64_run : box23860_20_gram62_right.bind (run row23860Orientation.signs 11 0x503253b132b1b261b351b251b3602150324061305310) = box23860_20_gram64_run0 :=
  box23860_20_gram64_run0_eq

def box23860_20_gram64 : Tree 12 := .close 11 0x503253b132b1b261b351b251b3602150324061305310
private theorem box23860_20_gram64_checked : box23860_20_gram64.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram62_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram64_run (by decide +kernel)

def box23860_20_gram62 : Tree 12 := .split 112 0x63a943a9a3b8a895a87598b3a543954360526532a6b0b9a094a0ba90ba40a3b963a9a3b8a895a875a543a043a072ba40a640a3b9a3b8a895a875a543a243a043a072ba40a3b9a0b9a396a243a072a690ba40a39698b3a243a072a690a6406340a0b9a396a243a072634264b0a690ba40a640a3406340a2403240a0b94253a07265b1a6b061b0b960ba40a243a043a0726042a0b1ba40a395a543a243a0723240a1b4a39442539543a24394b064b0b960ba403240a394ba644253a043a0726042703243514051953194b064b091b0b9603240b31061b57385425385b154b1b051 0 5 (192297565565474) box23860_20_gram63 box23860_20_gram64
private theorem box23860_20_gram62_checked : box23860_20_gram62.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram61_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram62_run box23860_20_gram62_left_eq box23860_20_gram62_right_eq box23860_20_gram63_checked box23860_20_gram64_checked

private def box23860_20_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram61_right.bind (run row23860Orientation.signs 32 0xa16464a3a693a1939163914394a043606340613063a9a3b8a39661b5a875a693a853a543a07260526532ba40a6406340a3b963a9a3b8a875a853a543a243a043a072ba40a640a240a3b9a0b9a072b960ba40a340a240a0b9a072604264b0b960ba404253a243a0726042703232407385a3944253a243753294b0b9603240a394425360424351405194b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_20_gram65_run0 : Option (Grid 12) := box23860_20_gram65_run0Rows.map Grid.ofRows
private theorem box23860_20_gram65_run0_eq : (box23860_20_gram61_right.bind (run row23860Orientation.signs 32 0xa16464a3a693a1939163914394a043606340613063a9a3b8a39661b5a875a693a853a543a07260526532ba40a6406340a3b963a9a3b8a875a853a543a243a043a072ba40a640a240a3b9a0b9a072b960ba40a340a240a0b9a072604264b0b960ba404253a243a0726042703232407385a3944253a243753294b0b9603240a394425360424351405194b0b9603240b3107385425385b154b1b051)) = box23860_20_gram65_run0 := by decide +kernel

private def box23860_20_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram65_run0.bind (run row23860Orientation.signs 32 0xa16464a3a693a1939163914394a043606340613063a9a3b8a39661b5a875a693a853a543a07260526532ba40a6406340a3b963a9a3b8a875a853a543a243a043a072ba40a640a240a3b9a0b9a072b960ba40a340a240a0b9a072))).map Grid.toRows)
private def box23860_20_gram65_run32 : Option (Grid 12) := box23860_20_gram65_run32Rows.map Grid.ofRows
private theorem box23860_20_gram65_run32_eq : (box23860_20_gram65_run0.bind (run row23860Orientation.signs 32 0xa16464a3a693a1939163914394a043606340613063a9a3b8a39661b5a875a693a853a543a07260526532ba40a6406340a3b963a9a3b8a875a853a543a243a043a072ba40a640a240a3b9a0b9a072b960ba40a340a240a0b9a072)) = box23860_20_gram65_run32 := by decide +kernel

private def box23860_20_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram65_run32.bind (run row23860Orientation.signs 13 0xa16464a3a693a1939163914394a043606340613063a9a3b8a396))).map Grid.toRows)
private def box23860_20_gram65_run64 : Option (Grid 12) := box23860_20_gram65_run64Rows.map Grid.ofRows
private theorem box23860_20_gram65_run64_eq : (box23860_20_gram65_run32.bind (run row23860Orientation.signs 13 0xa16464a3a693a1939163914394a043606340613063a9a3b8a396)) = box23860_20_gram65_run64 := by decide +kernel

private theorem box23860_20_gram65_run : box23860_20_gram61_right.bind (run row23860Orientation.signs 77 0xa16464a3a693a1939163914394a043606340613063a9a3b8a39661b5a875a693a853a543a07260526532ba40a6406340a3b963a9a3b8a875a853a543a243a043a072ba40a640a240a3b9a0b9a072b960ba40a340a240a0b9a072604264b0b960ba404253a243a0726042703232407385a3944253a243753294b0b9603240a394425360424351405194b0b9603240b3107385425385b154b1b051) = box23860_20_gram65_run64 :=
  run_from_eq row23860Orientation.signs 32 45 0xa16464a3a693a1939163914394a043606340613063a9a3b8a39661b5a875a693a853a543a07260526532ba40a6406340a3b963a9a3b8a875a853a543a243a043a072ba40a640a240a3b9a0b9a072b960ba40a340a240a0b9a072604264b0b960ba404253a243a0726042703232407385a3944253a243753294b0b9603240a394425360424351405194b0b9603240b3107385425385b154b1b051 box23860_20_gram65_run0_eq (run_from_eq row23860Orientation.signs 32 13 0xa16464a3a693a1939163914394a043606340613063a9a3b8a39661b5a875a693a853a543a07260526532ba40a6406340a3b963a9a3b8a875a853a543a243a043a072ba40a640a240a3b9a0b9a072b960ba40a340a240a0b9a072 box23860_20_gram65_run32_eq (box23860_20_gram65_run64_eq))

def box23860_20_gram65 : Tree 12 := .close 77 0xa16464a3a693a1939163914394a043606340613063a9a3b8a39661b5a875a693a853a543a07260526532ba40a6406340a3b963a9a3b8a875a853a543a243a043a072ba40a640a240a3b9a0b9a072b960ba40a340a240a0b9a072604264b0b960ba404253a243a0726042703232407385a3944253a243753294b0b9603240a394425360424351405194b0b9603240b3107385425385b154b1b051
private theorem box23860_20_gram65_checked : box23860_20_gram65.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram61_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram65_run (by decide +kernel)

def box23860_20_gram61 : Tree 12 := .split 10 0xa5413210a1436052435140512150654095305310 1 11 (97661530046158) box23860_20_gram62 box23860_20_gram65
private theorem box23860_20_gram61_checked : box23860_20_gram61.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram60_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram61_run box23860_20_gram61_left_eq box23860_20_gram61_right_eq box23860_20_gram62_checked box23860_20_gram65_checked

private def box23860_20_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram60_right.bind (run row23860Orientation.signs 14 0xa243a372321042532153a54132107385a14343514051215095305310))).map Grid.toRows)
private def box23860_20_gram66_run0 : Option (Grid 12) := box23860_20_gram66_run0Rows.map Grid.ofRows
private theorem box23860_20_gram66_run0_eq : (box23860_20_gram60_right.bind (run row23860Orientation.signs 14 0xa243a372321042532153a54132107385a14343514051215095305310)) = box23860_20_gram66_run0 := by decide +kernel

private theorem box23860_20_gram66_run : box23860_20_gram60_right.bind (run row23860Orientation.signs 14 0xa243a372321042532153a54132107385a14343514051215095305310) = box23860_20_gram66_run0 :=
  box23860_20_gram66_run0_eq

private def box23860_20_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram66_run0 0 0 1 11 (97661530046158) false).map Grid.toRows)
private def box23860_20_gram66_left : Option (Grid 12) := box23860_20_gram66_leftRows.map Grid.ofRows
private theorem box23860_20_gram66_left_eq : splitChild? row23860Orientation.signs box23860_20_gram66_run0 0 0 1 11 (97661530046158) false = box23860_20_gram66_left := by decide +kernel

private def box23860_20_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram66_run0 0 0 1 11 (97661530046158) true).map Grid.toRows)
private def box23860_20_gram66_right : Option (Grid 12) := box23860_20_gram66_rightRows.map Grid.ofRows
private theorem box23860_20_gram66_right_eq : splitChild? row23860Orientation.signs box23860_20_gram66_run0 0 0 1 11 (97661530046158) true = box23860_20_gram66_right := by decide +kernel

private def box23860_20_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram66_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a875ba93b963a643a543a3b963a943a9a3b8a875a543b960ba40a6406340a3b9a3b8a895a875a543a043a0726042ba40a3b9a3b8a895a875a543a243a043a07285b194b064b0b960ba40a3b9a0b9a3958153a543a243ba40a0b9a395a543a072604264b0b960ba403240a395a09498b34253a543a243a043a0726042703285b1a395a543a2433240a39542538153a5439543a37294b03240a24343514051953191b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_20_gram67_run0 : Option (Grid 12) := box23860_20_gram67_run0Rows.map Grid.ofRows
private theorem box23860_20_gram67_run0_eq : (box23860_20_gram66_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a875ba93b963a643a543a3b963a943a9a3b8a875a543b960ba40a6406340a3b9a3b8a895a875a543a043a0726042ba40a3b9a3b8a895a875a543a243a043a07285b194b064b0b960ba40a3b9a0b9a3958153a543a243ba40a0b9a395a543a072604264b0b960ba403240a395a09498b34253a543a243a043a0726042703285b1a395a543a2433240a39542538153a5439543a37294b03240a24343514051953191b0b9603240425385b154b1b351b051)) = box23860_20_gram67_run0 := by decide +kernel

private def box23860_20_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram67_run0.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a875ba93b963a643a543a3b963a943a9a3b8a875a543b960ba40a6406340a3b9a3b8a895a875a543a043a0726042ba40a3b9a3b8a895a875a543a243a043a07285b194b064b0b960ba40a3b9a0b9a3958153a543a243ba40a0b9a395a543a072604264b0b960ba403240a395a09498b3))).map Grid.toRows)
private def box23860_20_gram67_run32 : Option (Grid 12) := box23860_20_gram67_run32Rows.map Grid.ofRows
private theorem box23860_20_gram67_run32_eq : (box23860_20_gram67_run0.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a875ba93b963a643a543a3b963a943a9a3b8a875a543b960ba40a6406340a3b9a3b8a895a875a543a043a0726042ba40a3b9a3b8a895a875a543a243a043a07285b194b064b0b960ba40a3b9a0b9a3958153a543a243ba40a0b9a395a543a072604264b0b960ba403240a395a09498b3)) = box23860_20_gram67_run32 := by decide +kernel

private def box23860_20_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram67_run32.bind (run row23860Orientation.signs 27 0x63a9a3b8a895a875ba93b963a643a543a3b963a943a9a3b8a875a543b960ba40a6406340a3b9a3b8a895a875a543a043a0726042ba40))).map Grid.toRows)
private def box23860_20_gram67_run64 : Option (Grid 12) := box23860_20_gram67_run64Rows.map Grid.ofRows
private theorem box23860_20_gram67_run64_eq : (box23860_20_gram67_run32.bind (run row23860Orientation.signs 27 0x63a9a3b8a895a875ba93b963a643a543a3b963a943a9a3b8a875a543b960ba40a6406340a3b9a3b8a895a875a543a043a0726042ba40)) = box23860_20_gram67_run64 := by decide +kernel

private theorem box23860_20_gram67_run : box23860_20_gram66_left.bind (run row23860Orientation.signs 91 0x63a9a3b8a895a875ba93b963a643a543a3b963a943a9a3b8a875a543b960ba40a6406340a3b9a3b8a895a875a543a043a0726042ba40a3b9a3b8a895a875a543a243a043a07285b194b064b0b960ba40a3b9a0b9a3958153a543a243ba40a0b9a395a543a072604264b0b960ba403240a395a09498b34253a543a243a043a0726042703285b1a395a543a2433240a39542538153a5439543a37294b03240a24343514051953191b0b9603240425385b154b1b351b051) = box23860_20_gram67_run64 :=
  run_from_eq row23860Orientation.signs 32 59 0x63a9a3b8a895a875ba93b963a643a543a3b963a943a9a3b8a875a543b960ba40a6406340a3b9a3b8a895a875a543a043a0726042ba40a3b9a3b8a895a875a543a243a043a07285b194b064b0b960ba40a3b9a0b9a3958153a543a243ba40a0b9a395a543a072604264b0b960ba403240a395a09498b34253a543a243a043a0726042703285b1a395a543a2433240a39542538153a5439543a37294b03240a24343514051953191b0b9603240425385b154b1b351b051 box23860_20_gram67_run0_eq (run_from_eq row23860Orientation.signs 32 27 0x63a9a3b8a895a875ba93b963a643a543a3b963a943a9a3b8a875a543b960ba40a6406340a3b9a3b8a895a875a543a043a0726042ba40a3b9a3b8a895a875a543a243a043a07285b194b064b0b960ba40a3b9a0b9a3958153a543a243ba40a0b9a395a543a072604264b0b960ba403240a395a09498b3 box23860_20_gram67_run32_eq (box23860_20_gram67_run64_eq))

def box23860_20_gram67 : Tree 12 := .close 91 0x63a9a3b8a895a875ba93b963a643a543a3b963a943a9a3b8a875a543b960ba40a6406340a3b9a3b8a895a875a543a043a0726042ba40a3b9a3b8a895a875a543a243a043a07285b194b064b0b960ba40a3b9a0b9a3958153a543a243ba40a0b9a395a543a072604264b0b960ba403240a395a09498b34253a543a243a043a0726042703285b1a395a543a2433240a39542538153a5439543a37294b03240a24343514051953191b0b9603240425385b154b1b351b051
private theorem box23860_20_gram67_checked : box23860_20_gram67.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram66_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram67_run (by decide +kernel)

private def box23860_20_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram66_right.bind (run row23860Orientation.signs 32 0xa06464a3a693a6436043a07264b06340a3b963a943a9a3b8a895a87595a3a643a543a24360526532ba406340a3b963a9a3b8a895a875a5439543a043a07294b0ba40a640a3b9a0b9a243a07264b0ba40a0b9a39598b3a543a243a043a072b960ba403240a3954253a543a243a07260423240a3954253a5439543a243a372703294b0b96065403240ba644253a243a372604243514051953164b091b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_20_gram68_run0 : Option (Grid 12) := box23860_20_gram68_run0Rows.map Grid.ofRows
private theorem box23860_20_gram68_run0_eq : (box23860_20_gram66_right.bind (run row23860Orientation.signs 32 0xa06464a3a693a6436043a07264b06340a3b963a943a9a3b8a895a87595a3a643a543a24360526532ba406340a3b963a9a3b8a895a875a5439543a043a07294b0ba40a640a3b9a0b9a243a07264b0ba40a0b9a39598b3a543a243a043a072b960ba403240a3954253a543a243a07260423240a3954253a5439543a243a372703294b0b96065403240ba644253a243a372604243514051953164b091b0b9603240425385b154b1b351b051)) = box23860_20_gram68_run0 := by decide +kernel

private def box23860_20_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram68_run0.bind (run row23860Orientation.signs 32 0xa06464a3a693a6436043a07264b06340a3b963a943a9a3b8a895a87595a3a643a543a24360526532ba406340a3b963a9a3b8a895a875a5439543a043a07294b0ba40a640a3b9a0b9a243a07264b0ba40a0b9a39598b3a543a243a043a072b960ba403240a3954253a543))).map Grid.toRows)
private def box23860_20_gram68_run32 : Option (Grid 12) := box23860_20_gram68_run32Rows.map Grid.ofRows
private theorem box23860_20_gram68_run32_eq : (box23860_20_gram68_run0.bind (run row23860Orientation.signs 32 0xa06464a3a693a6436043a07264b06340a3b963a943a9a3b8a895a87595a3a643a543a24360526532ba406340a3b963a9a3b8a895a875a5439543a043a07294b0ba40a640a3b9a0b9a243a07264b0ba40a0b9a39598b3a543a243a043a072b960ba403240a3954253a543)) = box23860_20_gram68_run32 := by decide +kernel

private def box23860_20_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram68_run32.bind (run row23860Orientation.signs 21 0xa06464a3a693a6436043a07264b06340a3b963a943a9a3b8a895a87595a3a643a543a24360526532ba40))).map Grid.toRows)
private def box23860_20_gram68_run64 : Option (Grid 12) := box23860_20_gram68_run64Rows.map Grid.ofRows
private theorem box23860_20_gram68_run64_eq : (box23860_20_gram68_run32.bind (run row23860Orientation.signs 21 0xa06464a3a693a6436043a07264b06340a3b963a943a9a3b8a895a87595a3a643a543a24360526532ba40)) = box23860_20_gram68_run64 := by decide +kernel

private theorem box23860_20_gram68_run : box23860_20_gram66_right.bind (run row23860Orientation.signs 85 0xa06464a3a693a6436043a07264b06340a3b963a943a9a3b8a895a87595a3a643a543a24360526532ba406340a3b963a9a3b8a895a875a5439543a043a07294b0ba40a640a3b9a0b9a243a07264b0ba40a0b9a39598b3a543a243a043a072b960ba403240a3954253a543a243a07260423240a3954253a5439543a243a372703294b0b96065403240ba644253a243a372604243514051953164b091b0b9603240425385b154b1b351b051) = box23860_20_gram68_run64 :=
  run_from_eq row23860Orientation.signs 32 53 0xa06464a3a693a6436043a07264b06340a3b963a943a9a3b8a895a87595a3a643a543a24360526532ba406340a3b963a9a3b8a895a875a5439543a043a07294b0ba40a640a3b9a0b9a243a07264b0ba40a0b9a39598b3a543a243a043a072b960ba403240a3954253a543a243a07260423240a3954253a5439543a243a372703294b0b96065403240ba644253a243a372604243514051953164b091b0b9603240425385b154b1b351b051 box23860_20_gram68_run0_eq (run_from_eq row23860Orientation.signs 32 21 0xa06464a3a693a6436043a07264b06340a3b963a943a9a3b8a895a87595a3a643a543a24360526532ba406340a3b963a9a3b8a895a875a5439543a043a07294b0ba40a640a3b9a0b9a243a07264b0ba40a0b9a39598b3a543a243a043a072b960ba403240a3954253a543 box23860_20_gram68_run32_eq (box23860_20_gram68_run64_eq))

def box23860_20_gram68 : Tree 12 := .close 85 0xa06464a3a693a6436043a07264b06340a3b963a943a9a3b8a895a87595a3a643a543a24360526532ba406340a3b963a9a3b8a895a875a5439543a043a07294b0ba40a640a3b9a0b9a243a07264b0ba40a0b9a39598b3a543a243a043a072b960ba403240a3954253a543a243a07260423240a3954253a5439543a243a372703294b0b96065403240ba644253a243a372604243514051953164b091b0b9603240425385b154b1b351b051
private theorem box23860_20_gram68_checked : box23860_20_gram68.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram66_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram68_run (by decide +kernel)

def box23860_20_gram66 : Tree 12 := .split 14 0xa243a372321042532153a54132107385a14343514051215095305310 1 11 (97661530046158) box23860_20_gram67 box23860_20_gram68
private theorem box23860_20_gram66_checked : box23860_20_gram66.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram60_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram66_run box23860_20_gram66_left_eq box23860_20_gram66_right_eq box23860_20_gram67_checked box23860_20_gram68_checked

def box23860_20_gram60 : Tree 12 := .split 1 0x54b1 0 5 (197420697097418) box23860_20_gram61 box23860_20_gram66
private theorem box23860_20_gram60_checked : box23860_20_gram60.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram59_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram60_run box23860_20_gram60_left_eq box23860_20_gram60_right_eq box23860_20_gram61_checked box23860_20_gram66_checked

private def box23860_20_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram59_right.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
private def box23860_20_gram69_run0 : Option (Grid 12) := box23860_20_gram69_run0Rows.map Grid.ofRows
private theorem box23860_20_gram69_run0_eq : (box23860_20_gram59_right.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_20_gram69_run0 := by decide +kernel

private theorem box23860_20_gram69_run : box23860_20_gram59_right.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_20_gram69_run0 :=
  box23860_20_gram69_run0_eq

private def box23860_20_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram69_run0 0 0 0 5 (197420697097418) false).map Grid.toRows)
private def box23860_20_gram69_left : Option (Grid 12) := box23860_20_gram69_leftRows.map Grid.ofRows
private theorem box23860_20_gram69_left_eq : splitChild? row23860Orientation.signs box23860_20_gram69_run0 0 0 0 5 (197420697097418) false = box23860_20_gram69_left := by decide +kernel

private def box23860_20_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram69_run0 0 0 0 5 (197420697097418) true).map Grid.toRows)
private def box23860_20_gram69_right : Option (Grid 12) := box23860_20_gram69_rightRows.map Grid.ofRows
private theorem box23860_20_gram69_right_eq : splitChild? row23860Orientation.signs box23860_20_gram69_run0 0 0 0 5 (197420697097418) true = box23860_20_gram69_right := by decide +kernel

private def box23860_20_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram69_left.bind (run row23860Orientation.signs 27 0xa0726052654161b0a243a372a2436052654161b0a3944253703294b064b0b96061403210738560524351b05140512150654095305310))).map Grid.toRows)
private def box23860_20_gram70_run0 : Option (Grid 12) := box23860_20_gram70_run0Rows.map Grid.ofRows
private theorem box23860_20_gram70_run0_eq : (box23860_20_gram69_left.bind (run row23860Orientation.signs 27 0xa0726052654161b0a243a372a2436052654161b0a3944253703294b064b0b96061403210738560524351b05140512150654095305310)) = box23860_20_gram70_run0 := by decide +kernel

private theorem box23860_20_gram70_run : box23860_20_gram69_left.bind (run row23860Orientation.signs 27 0xa0726052654161b0a243a372a2436052654161b0a3944253703294b064b0b96061403210738560524351b05140512150654095305310) = box23860_20_gram70_run0 :=
  box23860_20_gram70_run0_eq

private def box23860_20_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram70_run0 0 0 1 11 (108931654843375) false).map Grid.toRows)
private def box23860_20_gram70_left : Option (Grid 12) := box23860_20_gram70_leftRows.map Grid.ofRows
private theorem box23860_20_gram70_left_eq : splitChild? row23860Orientation.signs box23860_20_gram70_run0 0 0 1 11 (108931654843375) false = box23860_20_gram70_left := by decide +kernel

private def box23860_20_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram70_run0 0 0 1 11 (108931654843375) true).map Grid.toRows)
private def box23860_20_gram70_right : Option (Grid 12) := box23860_20_gram70_rightRows.map Grid.ofRows
private theorem box23860_20_gram70_right_eq : splitChild? row23860Orientation.signs box23860_20_gram70_run0 0 0 1 11 (108931654843375) true = box23860_20_gram70_right := by decide +kernel

private def box23860_20_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram70_left.bind (run row23860Orientation.signs 32 0x6031613063a9a3b8a875a853a5436052a5326532ba40a6403240a3b963a9a3b8a8754253a543a243a043a0726052654161b0b960ba40a640a3b9a0b9a243a0726052654161b0b960ba403240a3954253a543a243a072605270329541654194b064b061b03240a3944253a243a372605243514051654194b091b061b0b9603240b31061b5425385b154b1b051))).map Grid.toRows)
private def box23860_20_gram71_run0 : Option (Grid 12) := box23860_20_gram71_run0Rows.map Grid.ofRows
private theorem box23860_20_gram71_run0_eq : (box23860_20_gram70_left.bind (run row23860Orientation.signs 32 0x6031613063a9a3b8a875a853a5436052a5326532ba40a6403240a3b963a9a3b8a8754253a543a243a043a0726052654161b0b960ba40a640a3b9a0b9a243a0726052654161b0b960ba403240a3954253a543a243a072605270329541654194b064b061b03240a3944253a243a372605243514051654194b091b061b0b9603240b31061b5425385b154b1b051)) = box23860_20_gram71_run0 := by decide +kernel

private def box23860_20_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram71_run0.bind (run row23860Orientation.signs 32 0x6031613063a9a3b8a875a853a5436052a5326532ba40a6403240a3b963a9a3b8a8754253a543a243a043a0726052654161b0b960ba40a640a3b9a0b9a243a0726052654161b0b960ba403240))).map Grid.toRows)
private def box23860_20_gram71_run32 : Option (Grid 12) := box23860_20_gram71_run32Rows.map Grid.ofRows
private theorem box23860_20_gram71_run32_eq : (box23860_20_gram71_run0.bind (run row23860Orientation.signs 32 0x6031613063a9a3b8a875a853a5436052a5326532ba40a6403240a3b963a9a3b8a8754253a543a243a043a0726052654161b0b960ba40a640a3b9a0b9a243a0726052654161b0b960ba403240)) = box23860_20_gram71_run32 := by decide +kernel

private def box23860_20_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram71_run32.bind (run row23860Orientation.signs 6 0x6031613063a9a3b8a875a853))).map Grid.toRows)
private def box23860_20_gram71_run64 : Option (Grid 12) := box23860_20_gram71_run64Rows.map Grid.ofRows
private theorem box23860_20_gram71_run64_eq : (box23860_20_gram71_run32.bind (run row23860Orientation.signs 6 0x6031613063a9a3b8a875a853)) = box23860_20_gram71_run64 := by decide +kernel

private theorem box23860_20_gram71_run : box23860_20_gram70_left.bind (run row23860Orientation.signs 70 0x6031613063a9a3b8a875a853a5436052a5326532ba40a6403240a3b963a9a3b8a8754253a543a243a043a0726052654161b0b960ba40a640a3b9a0b9a243a0726052654161b0b960ba403240a3954253a543a243a072605270329541654194b064b061b03240a3944253a243a372605243514051654194b091b061b0b9603240b31061b5425385b154b1b051) = box23860_20_gram71_run64 :=
  run_from_eq row23860Orientation.signs 32 38 0x6031613063a9a3b8a875a853a5436052a5326532ba40a6403240a3b963a9a3b8a8754253a543a243a043a0726052654161b0b960ba40a640a3b9a0b9a243a0726052654161b0b960ba403240a3954253a543a243a072605270329541654194b064b061b03240a3944253a243a372605243514051654194b091b061b0b9603240b31061b5425385b154b1b051 box23860_20_gram71_run0_eq (run_from_eq row23860Orientation.signs 32 6 0x6031613063a9a3b8a875a853a5436052a5326532ba40a6403240a3b963a9a3b8a8754253a543a243a043a0726052654161b0b960ba40a640a3b9a0b9a243a0726052654161b0b960ba403240 box23860_20_gram71_run32_eq (box23860_20_gram71_run64_eq))

def box23860_20_gram71 : Tree 12 := .close 70 0x6031613063a9a3b8a875a853a5436052a5326532ba40a6403240a3b963a9a3b8a8754253a543a243a043a0726052654161b0b960ba40a640a3b9a0b9a243a0726052654161b0b960ba403240a3954253a543a243a072605270329541654194b064b061b03240a3944253a243a372605243514051654194b091b061b0b9603240b31061b5425385b154b1b051
private theorem box23860_20_gram71_checked : box23860_20_gram71.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram70_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram71_run (by decide +kernel)

private def box23860_20_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram70_right.bind (run row23860Orientation.signs 32 0x106363a9a3b8a895a87598b3a5439543a5327532954194a0ba40a64063403240a3b9a3b873a5a8754253a543a243a043a072a53294b064b0ba40a3b9a0b9a395a054a5439543a243a072b960ba403240a394a0544253a543a2436052435140519541654194b064b091b061b0b960b31061b54253605254b1b051654161b0))).map Grid.toRows)
private def box23860_20_gram72_run0 : Option (Grid 12) := box23860_20_gram72_run0Rows.map Grid.ofRows
private theorem box23860_20_gram72_run0_eq : (box23860_20_gram70_right.bind (run row23860Orientation.signs 32 0x106363a9a3b8a895a87598b3a5439543a5327532954194a0ba40a64063403240a3b9a3b873a5a8754253a543a243a043a072a53294b064b0ba40a3b9a0b9a395a054a5439543a243a072b960ba403240a394a0544253a543a2436052435140519541654194b064b091b061b0b960b31061b54253605254b1b051654161b0)) = box23860_20_gram72_run0 := by decide +kernel

private def box23860_20_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram72_run0.bind (run row23860Orientation.signs 31 0x106363a9a3b8a895a87598b3a5439543a5327532954194a0ba40a64063403240a3b9a3b873a5a8754253a543a243a043a072a53294b064b0ba40a3b9a0b9))).map Grid.toRows)
private def box23860_20_gram72_run32 : Option (Grid 12) := box23860_20_gram72_run32Rows.map Grid.ofRows
private theorem box23860_20_gram72_run32_eq : (box23860_20_gram72_run0.bind (run row23860Orientation.signs 31 0x106363a9a3b8a895a87598b3a5439543a5327532954194a0ba40a64063403240a3b9a3b873a5a8754253a543a243a043a072a53294b064b0ba40a3b9a0b9)) = box23860_20_gram72_run32 := by decide +kernel

private theorem box23860_20_gram72_run : box23860_20_gram70_right.bind (run row23860Orientation.signs 63 0x106363a9a3b8a895a87598b3a5439543a5327532954194a0ba40a64063403240a3b9a3b873a5a8754253a543a243a043a072a53294b064b0ba40a3b9a0b9a395a054a5439543a243a072b960ba403240a394a0544253a543a2436052435140519541654194b064b091b061b0b960b31061b54253605254b1b051654161b0) = box23860_20_gram72_run32 :=
  run_from_eq row23860Orientation.signs 32 31 0x106363a9a3b8a895a87598b3a5439543a5327532954194a0ba40a64063403240a3b9a3b873a5a8754253a543a243a043a072a53294b064b0ba40a3b9a0b9a395a054a5439543a243a072b960ba403240a394a0544253a543a2436052435140519541654194b064b091b061b0b960b31061b54253605254b1b051654161b0 box23860_20_gram72_run0_eq (box23860_20_gram72_run32_eq)

def box23860_20_gram72 : Tree 12 := .close 63 0x106363a9a3b8a895a87598b3a5439543a5327532954194a0ba40a64063403240a3b9a3b873a5a8754253a543a243a043a072a53294b064b0ba40a3b9a0b9a395a054a5439543a243a072b960ba403240a394a0544253a543a2436052435140519541654194b064b091b061b0b960b31061b54253605254b1b051654161b0
private theorem box23860_20_gram72_checked : box23860_20_gram72.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram70_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram72_run (by decide +kernel)

def box23860_20_gram70 : Tree 12 := .split 27 0xa0726052654161b0a243a372a2436052654161b0a3944253703294b064b0b96061403210738560524351b05140512150654095305310 1 11 (108931654843375) box23860_20_gram71 box23860_20_gram72
private theorem box23860_20_gram70_checked : box23860_20_gram70.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram69_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram70_run box23860_20_gram70_left_eq box23860_20_gram70_right_eq box23860_20_gram71_checked box23860_20_gram72_checked

private def box23860_20_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram69_right.bind (run row23860Orientation.signs 21 0xa243a143a3723210ba642153a2434253a372953191b0b9606540321073854351b0514051215095305310))).map Grid.toRows)
private def box23860_20_gram73_run0 : Option (Grid 12) := box23860_20_gram73_run0Rows.map Grid.ofRows
private theorem box23860_20_gram73_run0_eq : (box23860_20_gram69_right.bind (run row23860Orientation.signs 21 0xa243a143a3723210ba642153a2434253a372953191b0b9606540321073854351b0514051215095305310)) = box23860_20_gram73_run0 := by decide +kernel

private theorem box23860_20_gram73_run : box23860_20_gram69_right.bind (run row23860Orientation.signs 21 0xa243a143a3723210ba642153a2434253a372953191b0b9606540321073854351b0514051215095305310) = box23860_20_gram73_run0 :=
  box23860_20_gram73_run0_eq

private def box23860_20_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram73_run0 0 0 1 11 (108931654843375) false).map Grid.toRows)
private def box23860_20_gram73_left : Option (Grid 12) := box23860_20_gram73_leftRows.map Grid.ofRows
private theorem box23860_20_gram73_left_eq : splitChild? row23860Orientation.signs box23860_20_gram73_run0 0 0 1 11 (108931654843375) false = box23860_20_gram73_left := by decide +kernel

private def box23860_20_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram73_run0 0 0 1 11 (108931654843375) true).map Grid.toRows)
private def box23860_20_gram73_right : Option (Grid 12) := box23860_20_gram73_rightRows.map Grid.ofRows
private theorem box23860_20_gram73_right_eq : splitChild? row23860Orientation.signs box23860_20_gram73_run0 0 0 1 11 (108931654843375) true = box23860_20_gram73_right := by decide +kernel

private def box23860_20_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram73_left.bind (run row23860Orientation.signs 32 0xa06464a3a693a6436043a07264b043606340a3b963a9a3b8a895a87598b3a643a5439543a243604394b064b094a0b960ba40a3b963a9a3b8a875a543a043a0726042ba40a6406340a240a3b9a0b9a3954253a5439543a07264b0b960ba403240a0b94253a243a0726042a0b1b960ba403240a3944253a243a0726042703294b0b96032407385a1b4a3944253a243a372604275324351405194b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_20_gram74_run0 : Option (Grid 12) := box23860_20_gram74_run0Rows.map Grid.ofRows
private theorem box23860_20_gram74_run0_eq : (box23860_20_gram73_left.bind (run row23860Orientation.signs 32 0xa06464a3a693a6436043a07264b043606340a3b963a9a3b8a895a87598b3a643a5439543a243604394b064b094a0b960ba40a3b963a9a3b8a875a543a043a0726042ba40a6406340a240a3b9a0b9a3954253a5439543a07264b0b960ba403240a0b94253a243a0726042a0b1b960ba403240a3944253a243a0726042703294b0b96032407385a1b4a3944253a243a372604275324351405194b0b9603240425385b154b1b351b051)) = box23860_20_gram74_run0 := by decide +kernel

private def box23860_20_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram74_run0.bind (run row23860Orientation.signs 32 0xa06464a3a693a6436043a07264b043606340a3b963a9a3b8a895a87598b3a643a5439543a243604394b064b094a0b960ba40a3b963a9a3b8a875a543a043a0726042ba40a6406340a240a3b9a0b9a3954253a5439543a07264b0b960ba403240a0b94253a243a072))).map Grid.toRows)
private def box23860_20_gram74_run32 : Option (Grid 12) := box23860_20_gram74_run32Rows.map Grid.ofRows
private theorem box23860_20_gram74_run32_eq : (box23860_20_gram74_run0.bind (run row23860Orientation.signs 32 0xa06464a3a693a6436043a07264b043606340a3b963a9a3b8a895a87598b3a643a5439543a243604394b064b094a0b960ba40a3b963a9a3b8a875a543a043a0726042ba40a6406340a240a3b9a0b9a3954253a5439543a07264b0b960ba403240a0b94253a243a072)) = box23860_20_gram74_run32 := by decide +kernel

private def box23860_20_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram74_run32.bind (run row23860Orientation.signs 20 0xa06464a3a693a6436043a07264b043606340a3b963a9a3b8a895a87598b3a643a5439543a2436043))).map Grid.toRows)
private def box23860_20_gram74_run64 : Option (Grid 12) := box23860_20_gram74_run64Rows.map Grid.ofRows
private theorem box23860_20_gram74_run64_eq : (box23860_20_gram74_run32.bind (run row23860Orientation.signs 20 0xa06464a3a693a6436043a07264b043606340a3b963a9a3b8a895a87598b3a643a5439543a2436043)) = box23860_20_gram74_run64 := by decide +kernel

private theorem box23860_20_gram74_run : box23860_20_gram73_left.bind (run row23860Orientation.signs 84 0xa06464a3a693a6436043a07264b043606340a3b963a9a3b8a895a87598b3a643a5439543a243604394b064b094a0b960ba40a3b963a9a3b8a875a543a043a0726042ba40a6406340a240a3b9a0b9a3954253a5439543a07264b0b960ba403240a0b94253a243a0726042a0b1b960ba403240a3944253a243a0726042703294b0b96032407385a1b4a3944253a243a372604275324351405194b0b9603240425385b154b1b351b051) = box23860_20_gram74_run64 :=
  run_from_eq row23860Orientation.signs 32 52 0xa06464a3a693a6436043a07264b043606340a3b963a9a3b8a895a87598b3a643a5439543a243604394b064b094a0b960ba40a3b963a9a3b8a875a543a043a0726042ba40a6406340a240a3b9a0b9a3954253a5439543a07264b0b960ba403240a0b94253a243a0726042a0b1b960ba403240a3944253a243a0726042703294b0b96032407385a1b4a3944253a243a372604275324351405194b0b9603240425385b154b1b351b051 box23860_20_gram74_run0_eq (run_from_eq row23860Orientation.signs 32 20 0xa06464a3a693a6436043a07264b043606340a3b963a9a3b8a895a87598b3a643a5439543a243604394b064b094a0b960ba40a3b963a9a3b8a875a543a043a0726042ba40a6406340a240a3b9a0b9a3954253a5439543a07264b0b960ba403240a0b94253a243a072 box23860_20_gram74_run32_eq (box23860_20_gram74_run64_eq))

def box23860_20_gram74 : Tree 12 := .close 84 0xa06464a3a693a6436043a07264b043606340a3b963a9a3b8a895a87598b3a643a5439543a243604394b064b094a0b960ba40a3b963a9a3b8a875a543a043a0726042ba40a6406340a240a3b9a0b9a3954253a5439543a07264b0b960ba403240a0b94253a243a0726042a0b1b960ba403240a3944253a243a0726042703294b0b96032407385a1b4a3944253a243a372604275324351405194b0b9603240425385b154b1b351b051
private theorem box23860_20_gram74_checked : box23860_20_gram74.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram73_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram74_run (by decide +kernel)

private def box23860_20_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram73_right.bind (run row23860Orientation.signs 32 0x106363a9a3b8a895a87598b395a3a5439543a532753294a0ba40a6406340a3b9a3b873a5a875a543a243a043a0726042a532b960ba40a3b9a0b9a3954253a543a243a0726042ba403240a395a3944253a543a243a0727032954194b064b091b061b0b9603240a3944253a243a37260424351405194b0b96061b5425354b1b351b051))).map Grid.toRows)
private def box23860_20_gram75_run0 : Option (Grid 12) := box23860_20_gram75_run0Rows.map Grid.ofRows
private theorem box23860_20_gram75_run0_eq : (box23860_20_gram73_right.bind (run row23860Orientation.signs 32 0x106363a9a3b8a895a87598b395a3a5439543a532753294a0ba40a6406340a3b9a3b873a5a875a543a243a043a0726042a532b960ba40a3b9a0b9a3954253a543a243a0726042ba403240a395a3944253a543a243a0727032954194b064b091b061b0b9603240a3944253a243a37260424351405194b0b96061b5425354b1b351b051)) = box23860_20_gram75_run0 := by decide +kernel

private def box23860_20_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram75_run0.bind (run row23860Orientation.signs 32 0x106363a9a3b8a895a87598b395a3a5439543a532753294a0ba40a6406340a3b9a3b873a5a875a543a243a043a0726042a532b960ba40a3b9a0b9a3954253a543a243))).map Grid.toRows)
private def box23860_20_gram75_run32 : Option (Grid 12) := box23860_20_gram75_run32Rows.map Grid.ofRows
private theorem box23860_20_gram75_run32_eq : (box23860_20_gram75_run0.bind (run row23860Orientation.signs 32 0x106363a9a3b8a895a87598b395a3a5439543a532753294a0ba40a6406340a3b9a3b873a5a875a543a243a043a0726042a532b960ba40a3b9a0b9a3954253a543a243)) = box23860_20_gram75_run32 := by decide +kernel

private def box23860_20_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram75_run32.bind (run row23860Orientation.signs 1 0x1063))).map Grid.toRows)
private def box23860_20_gram75_run64 : Option (Grid 12) := box23860_20_gram75_run64Rows.map Grid.ofRows
private theorem box23860_20_gram75_run64_eq : (box23860_20_gram75_run32.bind (run row23860Orientation.signs 1 0x1063)) = box23860_20_gram75_run64 := by decide +kernel

private theorem box23860_20_gram75_run : box23860_20_gram73_right.bind (run row23860Orientation.signs 65 0x106363a9a3b8a895a87598b395a3a5439543a532753294a0ba40a6406340a3b9a3b873a5a875a543a243a043a0726042a532b960ba40a3b9a0b9a3954253a543a243a0726042ba403240a395a3944253a543a243a0727032954194b064b091b061b0b9603240a3944253a243a37260424351405194b0b96061b5425354b1b351b051) = box23860_20_gram75_run64 :=
  run_from_eq row23860Orientation.signs 32 33 0x106363a9a3b8a895a87598b395a3a5439543a532753294a0ba40a6406340a3b9a3b873a5a875a543a243a043a0726042a532b960ba40a3b9a0b9a3954253a543a243a0726042ba403240a395a3944253a543a243a0727032954194b064b091b061b0b9603240a3944253a243a37260424351405194b0b96061b5425354b1b351b051 box23860_20_gram75_run0_eq (run_from_eq row23860Orientation.signs 32 1 0x106363a9a3b8a895a87598b395a3a5439543a532753294a0ba40a6406340a3b9a3b873a5a875a543a243a043a0726042a532b960ba40a3b9a0b9a3954253a543a243 box23860_20_gram75_run32_eq (box23860_20_gram75_run64_eq))

def box23860_20_gram75 : Tree 12 := .close 65 0x106363a9a3b8a895a87598b395a3a5439543a532753294a0ba40a6406340a3b9a3b873a5a875a543a243a043a0726042a532b960ba40a3b9a0b9a3954253a543a243a0726042ba403240a395a3944253a543a243a0727032954194b064b091b061b0b9603240a3944253a243a37260424351405194b0b96061b5425354b1b351b051
private theorem box23860_20_gram75_checked : box23860_20_gram75.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram73_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram75_run (by decide +kernel)

def box23860_20_gram73 : Tree 12 := .split 21 0xa243a143a3723210ba642153a2434253a372953191b0b9606540321073854351b0514051215095305310 1 11 (108931654843375) box23860_20_gram74 box23860_20_gram75
private theorem box23860_20_gram73_checked : box23860_20_gram73.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram69_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram73_run box23860_20_gram73_left_eq box23860_20_gram73_right_eq box23860_20_gram74_checked box23860_20_gram75_checked

def box23860_20_gram69 : Tree 12 := .split 2 0xa5b454b1 0 5 (197420697097418) box23860_20_gram70 box23860_20_gram73
private theorem box23860_20_gram69_checked : box23860_20_gram69.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram59_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram69_run box23860_20_gram69_left_eq box23860_20_gram69_right_eq box23860_20_gram70_checked box23860_20_gram73_checked

def box23860_20_gram59 : Tree 12 := .split 0 0x0 1 11 (103296592444767) box23860_20_gram60 box23860_20_gram69
theorem box23860_20_gram59_checked : box23860_20_gram59.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram47_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram59_run box23860_20_gram59_left_eq box23860_20_gram59_right_eq box23860_20_gram60_checked box23860_20_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box03.Bounds

/-! # Gram checks for row 22706 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram0_right.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22706_3_gram16_run0 : Option (Grid 12) := box22706_3_gram16_run0Rows.map Grid.ofRows
private theorem box22706_3_gram16_run0_eq : (box22706_3_gram0_right.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box22706_3_gram16_run0 := by decide +kernel

private theorem box22706_3_gram16_run : box22706_3_gram0_right.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box22706_3_gram16_run0 :=
  box22706_3_gram16_run0_eq

private def box22706_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram16_run0 0 0 4 5 (159321850168625) false).map Grid.toRows)
private def box22706_3_gram16_left : Option (Grid 12) := box22706_3_gram16_leftRows.map Grid.ofRows
private theorem box22706_3_gram16_left_eq : splitChild? row22706Orientation.signs box22706_3_gram16_run0 0 0 4 5 (159321850168625) false = box22706_3_gram16_left := by decide +kernel

private def box22706_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram16_run0 0 0 4 5 (159321850168625) true).map Grid.toRows)
private def box22706_3_gram16_right : Option (Grid 12) := box22706_3_gram16_rightRows.map Grid.ofRows
private theorem box22706_3_gram16_right_eq : splitChild? row22706Orientation.signs box22706_3_gram16_run0 0 0 4 5 (159321850168625) true = box22706_3_gram16_right := by decide +kernel

private def box22706_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram16_left.bind (run row22706Orientation.signs 2 0xa341a154))).map Grid.toRows)
private def box22706_3_gram17_run0 : Option (Grid 12) := box22706_3_gram17_run0Rows.map Grid.ofRows
private theorem box22706_3_gram17_run0_eq : (box22706_3_gram16_left.bind (run row22706Orientation.signs 2 0xa341a154)) = box22706_3_gram17_run0 := by decide +kernel

private theorem box22706_3_gram17_run : box22706_3_gram16_left.bind (run row22706Orientation.signs 2 0xa341a154) = box22706_3_gram17_run0 :=
  box22706_3_gram17_run0_eq

private def box22706_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram17_run0 0 0 0 5 (162140989275806) false).map Grid.toRows)
private def box22706_3_gram17_left : Option (Grid 12) := box22706_3_gram17_leftRows.map Grid.ofRows
private theorem box22706_3_gram17_left_eq : splitChild? row22706Orientation.signs box22706_3_gram17_run0 0 0 0 5 (162140989275806) false = box22706_3_gram17_left := by decide +kernel

private def box22706_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram17_run0 0 0 0 5 (162140989275806) true).map Grid.toRows)
private def box22706_3_gram17_right : Option (Grid 12) := box22706_3_gram17_rightRows.map Grid.ofRows
private theorem box22706_3_gram17_right_eq : splitChild? row22706Orientation.signs box22706_3_gram17_run0 0 0 0 5 (162140989275806) true = box22706_3_gram17_right := by decide +kernel

private def box22706_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram17_left.bind (run row22706Orientation.signs 32 0xa0b6a095b0838053b3a23251a321532150212150a640213053203210a3b6b2a6a095a2536352a32150212150a640954065402130532053103210a395a09550216490956021509540a240213053103210a0546052a0514051502195602150654021303210805150212150))).map Grid.toRows)
private def box22706_3_gram18_run0 : Option (Grid 12) := box22706_3_gram18_run0Rows.map Grid.ofRows
private theorem box22706_3_gram18_run0_eq : (box22706_3_gram17_left.bind (run row22706Orientation.signs 32 0xa0b6a095b0838053b3a23251a321532150212150a640213053203210a3b6b2a6a095a2536352a32150212150a640954065402130532053103210a395a09550216490956021509540a240213053103210a0546052a0514051502195602150654021303210805150212150)) = box22706_3_gram18_run0 := by decide +kernel

private def box22706_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram18_run0.bind (run row22706Orientation.signs 21 0xa0b6a095b0838053b3a23251a321532150212150a640213053203210a3b6b2a6a095a2536352a3215021))).map Grid.toRows)
private def box22706_3_gram18_run32 : Option (Grid 12) := box22706_3_gram18_run32Rows.map Grid.ofRows
private theorem box22706_3_gram18_run32_eq : (box22706_3_gram18_run0.bind (run row22706Orientation.signs 21 0xa0b6a095b0838053b3a23251a321532150212150a640213053203210a3b6b2a6a095a2536352a3215021)) = box22706_3_gram18_run32 := by decide +kernel

private theorem box22706_3_gram18_run : box22706_3_gram17_left.bind (run row22706Orientation.signs 53 0xa0b6a095b0838053b3a23251a321532150212150a640213053203210a3b6b2a6a095a2536352a32150212150a640954065402130532053103210a395a09550216490956021509540a240213053103210a0546052a0514051502195602150654021303210805150212150) = box22706_3_gram18_run32 :=
  run_from_eq row22706Orientation.signs 32 21 0xa0b6a095b0838053b3a23251a321532150212150a640213053203210a3b6b2a6a095a2536352a32150212150a640954065402130532053103210a395a09550216490956021509540a240213053103210a0546052a0514051502195602150654021303210805150212150 box22706_3_gram18_run0_eq (box22706_3_gram18_run32_eq)

def box22706_3_gram18 : Tree 12 := .close 53 0xa0b6a095b0838053b3a23251a321532150212150a640213053203210a3b6b2a6a095a2536352a32150212150a640954065402130532053103210a395a09550216490956021509540a240213053103210a0546052a0514051502195602150654021303210805150212150
private theorem box22706_3_gram18_checked : box22706_3_gram18.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box22706_3_gram18_run (by decide +kernel)

private def box22706_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram17_right.bind (run row22706Orientation.signs 3 0x6490a0514051))).map Grid.toRows)
private def box22706_3_gram19_run0 : Option (Grid 12) := box22706_3_gram19_run0Rows.map Grid.ofRows
private theorem box22706_3_gram19_run0_eq : (box22706_3_gram17_right.bind (run row22706Orientation.signs 3 0x6490a0514051)) = box22706_3_gram19_run0 := by decide +kernel

private theorem box22706_3_gram19_run : box22706_3_gram17_right.bind (run row22706Orientation.signs 3 0x6490a0514051) = box22706_3_gram19_run0 :=
  box22706_3_gram19_run0_eq

private def box22706_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram19_run0 0 0 4 5 (136349961869815) false).map Grid.toRows)
private def box22706_3_gram19_left : Option (Grid 12) := box22706_3_gram19_leftRows.map Grid.ofRows
private theorem box22706_3_gram19_left_eq : splitChild? row22706Orientation.signs box22706_3_gram19_run0 0 0 4 5 (136349961869815) false = box22706_3_gram19_left := by decide +kernel

private def box22706_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram19_run0 0 0 4 5 (136349961869815) true).map Grid.toRows)
private def box22706_3_gram19_right : Option (Grid 12) := box22706_3_gram19_rightRows.map Grid.ofRows
private theorem box22706_3_gram19_right_eq : splitChild? row22706Orientation.signs box22706_3_gram19_run0 0 0 4 5 (136349961869815) true = box22706_3_gram19_right := by decide +kernel

private def box22706_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram19_left.bind (run row22706Orientation.signs 3 0xa240a1549541))).map Grid.toRows)
private def box22706_3_gram20_run0 : Option (Grid 12) := box22706_3_gram20_run0Rows.map Grid.ofRows
private theorem box22706_3_gram20_run0_eq : (box22706_3_gram19_left.bind (run row22706Orientation.signs 3 0xa240a1549541)) = box22706_3_gram20_run0 := by decide +kernel

private theorem box22706_3_gram20_run : box22706_3_gram19_left.bind (run row22706Orientation.signs 3 0xa240a1549541) = box22706_3_gram20_run0 :=
  box22706_3_gram20_run0_eq

private def box22706_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram20_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box22706_3_gram20_left : Option (Grid 12) := box22706_3_gram20_leftRows.map Grid.ofRows
private theorem box22706_3_gram20_left_eq : splitChild? row22706Orientation.signs box22706_3_gram20_run0 0 0 0 5 (183703308021025) false = box22706_3_gram20_left := by decide +kernel

private def box22706_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram20_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box22706_3_gram20_right : Option (Grid 12) := box22706_3_gram20_rightRows.map Grid.ofRows
private theorem box22706_3_gram20_right_eq : splitChild? row22706Orientation.signs box22706_3_gram20_run0 0 0 0 5 (183703308021025) true = box22706_3_gram20_right := by decide +kernel

private def box22706_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram20_left.bind (run row22706Orientation.signs 32 0xb064b08380b1b4a0b130b310a0b6b1a4b064b083b3a2a321b4a0b460b140b083a253b3a2b062a3213210b2a6a395a253a3216490a640954021303210a3956052a251a051805140512150954065405310))).map Grid.toRows)
private def box22706_3_gram21_run0 : Option (Grid 12) := box22706_3_gram21_run0Rows.map Grid.ofRows
private theorem box22706_3_gram21_run0_eq : (box22706_3_gram20_left.bind (run row22706Orientation.signs 32 0xb064b08380b1b4a0b130b310a0b6b1a4b064b083b3a2a321b4a0b460b140b083a253b3a2b062a3213210b2a6a395a253a3216490a640954021303210a3956052a251a051805140512150954065405310)) = box22706_3_gram21_run0 := by decide +kernel

private def box22706_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram21_run0.bind (run row22706Orientation.signs 8 0xb064b08380b1b4a0b130b310a0b6b1a4))).map Grid.toRows)
private def box22706_3_gram21_run32 : Option (Grid 12) := box22706_3_gram21_run32Rows.map Grid.ofRows
private theorem box22706_3_gram21_run32_eq : (box22706_3_gram21_run0.bind (run row22706Orientation.signs 8 0xb064b08380b1b4a0b130b310a0b6b1a4)) = box22706_3_gram21_run32 := by decide +kernel

private theorem box22706_3_gram21_run : box22706_3_gram20_left.bind (run row22706Orientation.signs 40 0xb064b08380b1b4a0b130b310a0b6b1a4b064b083b3a2a321b4a0b460b140b083a253b3a2b062a3213210b2a6a395a253a3216490a640954021303210a3956052a251a051805140512150954065405310) = box22706_3_gram21_run32 :=
  run_from_eq row22706Orientation.signs 32 8 0xb064b08380b1b4a0b130b310a0b6b1a4b064b083b3a2a321b4a0b460b140b083a253b3a2b062a3213210b2a6a395a253a3216490a640954021303210a3956052a251a051805140512150954065405310 box22706_3_gram21_run0_eq (box22706_3_gram21_run32_eq)

def box22706_3_gram21 : Tree 12 := .close 40 0xb064b08380b1b4a0b130b310a0b6b1a4b064b083b3a2a321b4a0b460b140b083a253b3a2b062a3213210b2a6a395a253a3216490a640954021303210a3956052a251a051805140512150954065405310
private theorem box22706_3_gram21_checked : box22706_3_gram21.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box22706_3_gram21_run (by decide +kernel)

private def box22706_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram20_right.bind (run row22706Orientation.signs 12 0x215332102153321021533210215391434351405121505310))).map Grid.toRows)
private def box22706_3_gram22_run0 : Option (Grid 12) := box22706_3_gram22_run0Rows.map Grid.ofRows
private theorem box22706_3_gram22_run0_eq : (box22706_3_gram20_right.bind (run row22706Orientation.signs 12 0x215332102153321021533210215391434351405121505310)) = box22706_3_gram22_run0 := by decide +kernel

private theorem box22706_3_gram22_run : box22706_3_gram20_right.bind (run row22706Orientation.signs 12 0x215332102153321021533210215391434351405121505310) = box22706_3_gram22_run0 :=
  box22706_3_gram22_run0_eq

private def box22706_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram22_run0 0 0 4 5 (124864017720410) false).map Grid.toRows)
private def box22706_3_gram22_left : Option (Grid 12) := box22706_3_gram22_leftRows.map Grid.ofRows
private theorem box22706_3_gram22_left_eq : splitChild? row22706Orientation.signs box22706_3_gram22_run0 0 0 4 5 (124864017720410) false = box22706_3_gram22_left := by decide +kernel

private def box22706_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram22_run0 0 0 4 5 (124864017720410) true).map Grid.toRows)
private def box22706_3_gram22_right : Option (Grid 12) := box22706_3_gram22_rightRows.map Grid.ofRows
private theorem box22706_3_gram22_right_eq : splitChild? row22706Orientation.signs box22706_3_gram22_run0 0 0 4 5 (124864017720410) true = box22706_3_gram22_right := by decide +kernel

private def box22706_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram22_left.bind (run row22706Orientation.signs 32 0x60b4b083b4a06490b460b34080baa0b660b4b064b083b4a0b34080ba80b4b064b083b3a2b062b4a0b4a9b296b083b3a2b062b9a0843080a9b2a6b083b043b3a2a82192a0a940a64080a9b2a69853a25385718271a351a051a940a6409540a354a1547154a05443514051))).map Grid.toRows)
private def box22706_3_gram23_run0 : Option (Grid 12) := box22706_3_gram23_run0Rows.map Grid.ofRows
private theorem box22706_3_gram23_run0_eq : (box22706_3_gram22_left.bind (run row22706Orientation.signs 32 0x60b4b083b4a06490b460b34080baa0b660b4b064b083b4a0b34080ba80b4b064b083b3a2b062b4a0b4a9b296b083b3a2b062b9a0843080a9b2a6b083b043b3a2a82192a0a940a64080a9b2a69853a25385718271a351a051a940a6409540a354a1547154a05443514051)) = box22706_3_gram23_run0 := by decide +kernel

private def box22706_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram23_run0.bind (run row22706Orientation.signs 21 0x60b4b083b4a06490b460b34080baa0b660b4b064b083b4a0b34080ba80b4b064b083b3a2b062b4a0b4a9))).map Grid.toRows)
private def box22706_3_gram23_run32 : Option (Grid 12) := box22706_3_gram23_run32Rows.map Grid.ofRows
private theorem box22706_3_gram23_run32_eq : (box22706_3_gram23_run0.bind (run row22706Orientation.signs 21 0x60b4b083b4a06490b460b34080baa0b660b4b064b083b4a0b34080ba80b4b064b083b3a2b062b4a0b4a9)) = box22706_3_gram23_run32 := by decide +kernel

private theorem box22706_3_gram23_run : box22706_3_gram22_left.bind (run row22706Orientation.signs 53 0x60b4b083b4a06490b460b34080baa0b660b4b064b083b4a0b34080ba80b4b064b083b3a2b062b4a0b4a9b296b083b3a2b062b9a0843080a9b2a6b083b043b3a2a82192a0a940a64080a9b2a69853a25385718271a351a051a940a6409540a354a1547154a05443514051) = box22706_3_gram23_run32 :=
  run_from_eq row22706Orientation.signs 32 21 0x60b4b083b4a06490b460b34080baa0b660b4b064b083b4a0b34080ba80b4b064b083b3a2b062b4a0b4a9b296b083b3a2b062b9a0843080a9b2a6b083b043b3a2a82192a0a940a64080a9b2a69853a25385718271a351a051a940a6409540a354a1547154a05443514051 box22706_3_gram23_run0_eq (box22706_3_gram23_run32_eq)

def box22706_3_gram23 : Tree 12 := .close 53 0x60b4b083b4a06490b460b34080baa0b660b4b064b083b4a0b34080ba80b4b064b083b3a2b062b4a0b4a9b296b083b3a2b062b9a0843080a9b2a6b083b043b3a2a82192a0a940a64080a9b2a69853a25385718271a351a051a940a6409540a354a1547154a05443514051
private theorem box22706_3_gram23_checked : box22706_3_gram23.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box22706_3_gram23_run (by decide +kernel)

private def box22706_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram22_right.bind (run row22706Orientation.signs 32 0xa0b660b4b08380b1a6b0b4a0b460b340b130b310b1a4b064b083b3a2b4a0b4603240b14080a9b2a6b0834253b043b3a2a940a640324080a9b2a6a0959853a2534253a351a0519541a940a640a395a095a354a154a05491434351405195419540))).map Grid.toRows)
private def box22706_3_gram24_run0 : Option (Grid 12) := box22706_3_gram24_run0Rows.map Grid.ofRows
private theorem box22706_3_gram24_run0_eq : (box22706_3_gram22_right.bind (run row22706Orientation.signs 32 0xa0b660b4b08380b1a6b0b4a0b460b340b130b310b1a4b064b083b3a2b4a0b4603240b14080a9b2a6b0834253b043b3a2a940a640324080a9b2a6a0959853a2534253a351a0519541a940a640a395a095a354a154a05491434351405195419540)) = box22706_3_gram24_run0 := by decide +kernel

private def box22706_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram24_run0.bind (run row22706Orientation.signs 16 0xa0b660b4b08380b1a6b0b4a0b460b340b130b310b1a4b064b083b3a2b4a0b460))).map Grid.toRows)
private def box22706_3_gram24_run32 : Option (Grid 12) := box22706_3_gram24_run32Rows.map Grid.ofRows
private theorem box22706_3_gram24_run32_eq : (box22706_3_gram24_run0.bind (run row22706Orientation.signs 16 0xa0b660b4b08380b1a6b0b4a0b460b340b130b310b1a4b064b083b3a2b4a0b460)) = box22706_3_gram24_run32 := by decide +kernel

private theorem box22706_3_gram24_run : box22706_3_gram22_right.bind (run row22706Orientation.signs 48 0xa0b660b4b08380b1a6b0b4a0b460b340b130b310b1a4b064b083b3a2b4a0b4603240b14080a9b2a6b0834253b043b3a2a940a640324080a9b2a6a0959853a2534253a351a0519541a940a640a395a095a354a154a05491434351405195419540) = box22706_3_gram24_run32 :=
  run_from_eq row22706Orientation.signs 32 16 0xa0b660b4b08380b1a6b0b4a0b460b340b130b310b1a4b064b083b3a2b4a0b4603240b14080a9b2a6b0834253b043b3a2a940a640324080a9b2a6a0959853a2534253a351a0519541a940a640a395a095a354a154a05491434351405195419540 box22706_3_gram24_run0_eq (box22706_3_gram24_run32_eq)

def box22706_3_gram24 : Tree 12 := .close 48 0xa0b660b4b08380b1a6b0b4a0b460b340b130b310b1a4b064b083b3a2b4a0b4603240b14080a9b2a6b0834253b043b3a2a940a640324080a9b2a6a0959853a2534253a351a0519541a940a640a395a095a354a154a05491434351405195419540
private theorem box22706_3_gram24_checked : box22706_3_gram24.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box22706_3_gram24_run (by decide +kernel)

def box22706_3_gram22 : Tree 12 := .split 12 0x215332102153321021533210215391434351405121505310 4 5 (124864017720410) box22706_3_gram23 box22706_3_gram24
private theorem box22706_3_gram22_checked : box22706_3_gram22.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box22706_3_gram22_run box22706_3_gram22_left_eq box22706_3_gram22_right_eq box22706_3_gram23_checked box22706_3_gram24_checked

def box22706_3_gram20 : Tree 12 := .split 3 0xa240a1549541 0 5 (183703308021025) box22706_3_gram21 box22706_3_gram22
private theorem box22706_3_gram20_checked : box22706_3_gram20.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box22706_3_gram20_run box22706_3_gram20_left_eq box22706_3_gram20_right_eq box22706_3_gram21_checked box22706_3_gram22_checked

private def box22706_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram19_right.bind (run row22706Orientation.signs 7 0x4390a2409140a154a05440519541))).map Grid.toRows)
private def box22706_3_gram25_run0 : Option (Grid 12) := box22706_3_gram25_run0Rows.map Grid.ofRows
private theorem box22706_3_gram25_run0_eq : (box22706_3_gram19_right.bind (run row22706Orientation.signs 7 0x4390a2409140a154a05440519541)) = box22706_3_gram25_run0 := by decide +kernel

private theorem box22706_3_gram25_run : box22706_3_gram19_right.bind (run row22706Orientation.signs 7 0x4390a2409140a154a05440519541) = box22706_3_gram25_run0 :=
  box22706_3_gram25_run0_eq

private def box22706_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram25_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box22706_3_gram25_left : Option (Grid 12) := box22706_3_gram25_leftRows.map Grid.ofRows
private theorem box22706_3_gram25_left_eq : splitChild? row22706Orientation.signs box22706_3_gram25_run0 0 0 0 5 (183703308021025) false = box22706_3_gram25_left := by decide +kernel

private def box22706_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram25_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box22706_3_gram25_right : Option (Grid 12) := box22706_3_gram25_rightRows.map Grid.ofRows
private theorem box22706_3_gram25_right_eq : splitChild? row22706Orientation.signs box22706_3_gram25_run0 0 0 0 5 (183703308021025) true = box22706_3_gram25_right := by decide +kernel

private def box22706_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram25_left.bind (run row22706Orientation.signs 32 0xb0a4b064b083b3a2b4a0b460a3b8b083b3a2b062a321a890321080a9b2a6a253a321a940a640a395a0959853954164909540a24021303210a05460524051215065405310))).map Grid.toRows)
private def box22706_3_gram26_run0 : Option (Grid 12) := box22706_3_gram26_run0Rows.map Grid.ofRows
private theorem box22706_3_gram26_run0_eq : (box22706_3_gram25_left.bind (run row22706Orientation.signs 32 0xb0a4b064b083b3a2b4a0b460a3b8b083b3a2b062a321a890321080a9b2a6a253a321a940a640a395a0959853954164909540a24021303210a05460524051215065405310)) = box22706_3_gram26_run0 := by decide +kernel

private def box22706_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram26_run0.bind (run row22706Orientation.signs 2 0xb0a4b064))).map Grid.toRows)
private def box22706_3_gram26_run32 : Option (Grid 12) := box22706_3_gram26_run32Rows.map Grid.ofRows
private theorem box22706_3_gram26_run32_eq : (box22706_3_gram26_run0.bind (run row22706Orientation.signs 2 0xb0a4b064)) = box22706_3_gram26_run32 := by decide +kernel

private theorem box22706_3_gram26_run : box22706_3_gram25_left.bind (run row22706Orientation.signs 34 0xb0a4b064b083b3a2b4a0b460a3b8b083b3a2b062a321a890321080a9b2a6a253a321a940a640a395a0959853954164909540a24021303210a05460524051215065405310) = box22706_3_gram26_run32 :=
  run_from_eq row22706Orientation.signs 32 2 0xb0a4b064b083b3a2b4a0b460a3b8b083b3a2b062a321a890321080a9b2a6a253a321a940a640a395a0959853954164909540a24021303210a05460524051215065405310 box22706_3_gram26_run0_eq (box22706_3_gram26_run32_eq)

def box22706_3_gram26 : Tree 12 := .close 34 0xb0a4b064b083b3a2b4a0b460a3b8b083b3a2b062a321a890321080a9b2a6a253a321a940a640a395a0959853954164909540a24021303210a05460524051215065405310
private theorem box22706_3_gram26_checked : box22706_3_gram26.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box22706_3_gram26_run (by decide +kernel)

private def box22706_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram25_right.bind (run row22706Orientation.signs 32 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a980a9a3b8b2a6b4a5a895a0956593b583b0839853a253b043b3a26352b460a940a640324085a980a9a3b8b2a6a895a095a3546593b0839853a2534253b3a26352a940a64085a980a9a3b8b2a6a895a0959853a253b3a2954164904390a940324085a9a3b8b2a6a895a0959853a253425391439043b3a295414390a940a6406340324085a9b2a6a895a395a095a35465939853a253425391439043954164904390a940a64063403240a395a095a354425395439143904343519541915095405310))).map Grid.toRows)
private def box22706_3_gram27_run0 : Option (Grid 12) := box22706_3_gram27_run0Rows.map Grid.ofRows
private theorem box22706_3_gram27_run0_eq : (box22706_3_gram25_right.bind (run row22706Orientation.signs 32 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a980a9a3b8b2a6b4a5a895a0956593b583b0839853a253b043b3a26352b460a940a640324085a980a9a3b8b2a6a895a095a3546593b0839853a2534253b3a26352a940a64085a980a9a3b8b2a6a895a0959853a253b3a2954164904390a940324085a9a3b8b2a6a895a0959853a253425391439043b3a295414390a940a6406340324085a9b2a6a895a395a095a35465939853a253425391439043954164904390a940a64063403240a395a095a354425395439143904343519541915095405310)) = box22706_3_gram27_run0 := by decide +kernel

private def box22706_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram27_run0.bind (run row22706Orientation.signs 32 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a980a9a3b8b2a6b4a5a895a0956593b583b0839853a253b043b3a26352b460a940a640324085a980a9a3b8b2a6a895a095a3546593b0839853a2534253b3a26352a940a64085a980a9a3b8b2a6a895a0959853a253b3a2954164904390a940324085a9a3b8b2a6a895a0959853a253425391439043b3a295414390a940a6406340))).map Grid.toRows)
private def box22706_3_gram27_run32 : Option (Grid 12) := box22706_3_gram27_run32Rows.map Grid.ofRows
private theorem box22706_3_gram27_run32_eq : (box22706_3_gram27_run0.bind (run row22706Orientation.signs 32 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a980a9a3b8b2a6b4a5a895a0956593b583b0839853a253b043b3a26352b460a940a640324085a980a9a3b8b2a6a895a095a3546593b0839853a2534253b3a26352a940a64085a980a9a3b8b2a6a895a0959853a253b3a2954164904390a940324085a9a3b8b2a6a895a0959853a253425391439043b3a295414390a940a6406340)) = box22706_3_gram27_run32 := by decide +kernel

private def box22706_3_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram27_run32.bind (run row22706Orientation.signs 32 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a980a9a3b8b2a6b4a5a895a0956593b583b0839853a253b043b3a26352b460a940a640324085a980a9a3b8b2a6a895a095a3546593b0839853a2534253b3a26352))).map Grid.toRows)
private def box22706_3_gram27_run64 : Option (Grid 12) := box22706_3_gram27_run64Rows.map Grid.ofRows
private theorem box22706_3_gram27_run64_eq : (box22706_3_gram27_run32.bind (run row22706Orientation.signs 32 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a980a9a3b8b2a6b4a5a895a0956593b583b0839853a253b043b3a26352b460a940a640324085a980a9a3b8b2a6a895a095a3546593b0839853a2534253b3a26352)) = box22706_3_gram27_run64 := by decide +kernel

private def box22706_3_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram27_run64.bind (run row22706Orientation.signs 32 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a9))).map Grid.toRows)
private def box22706_3_gram27_run96 : Option (Grid 12) := box22706_3_gram27_run96Rows.map Grid.ofRows
private theorem box22706_3_gram27_run96_eq : (box22706_3_gram27_run64.bind (run row22706Orientation.signs 32 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a9)) = box22706_3_gram27_run96 := by decide +kernel

private def box22706_3_gram27_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram27_run96.bind (run row22706Orientation.signs 13 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5))).map Grid.toRows)
private def box22706_3_gram27_run128 : Option (Grid 12) := box22706_3_gram27_run128Rows.map Grid.ofRows
private theorem box22706_3_gram27_run128_eq : (box22706_3_gram27_run96.bind (run row22706Orientation.signs 13 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5)) = box22706_3_gram27_run128 := by decide +kernel

private theorem box22706_3_gram27_run : box22706_3_gram25_right.bind (run row22706Orientation.signs 141 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a980a9a3b8b2a6b4a5a895a0956593b583b0839853a253b043b3a26352b460a940a640324085a980a9a3b8b2a6a895a095a3546593b0839853a2534253b3a26352a940a64085a980a9a3b8b2a6a895a0959853a253b3a2954164904390a940324085a9a3b8b2a6a895a0959853a253425391439043b3a295414390a940a6406340324085a9b2a6a895a395a095a35465939853a253425391439043954164904390a940a64063403240a395a095a354425395439143904343519541915095405310) = box22706_3_gram27_run128 :=
  run_from_eq row22706Orientation.signs 32 109 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a980a9a3b8b2a6b4a5a895a0956593b583b0839853a253b043b3a26352b460a940a640324085a980a9a3b8b2a6a895a095a3546593b0839853a2534253b3a26352a940a64085a980a9a3b8b2a6a895a0959853a253b3a2954164904390a940324085a9a3b8b2a6a895a0959853a253425391439043b3a295414390a940a6406340324085a9b2a6a895a395a095a35465939853a253425391439043954164904390a940a64063403240a395a095a354425395439143904343519541915095405310 box22706_3_gram27_run0_eq (run_from_eq row22706Orientation.signs 32 77 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a980a9a3b8b2a6b4a5a895a0956593b583b0839853a253b043b3a26352b460a940a640324085a980a9a3b8b2a6a895a095a3546593b0839853a2534253b3a26352a940a64085a980a9a3b8b2a6a895a0959853a253b3a2954164904390a940324085a9a3b8b2a6a895a0959853a253425391439043b3a295414390a940a6406340 box22706_3_gram27_run32_eq (run_from_eq row22706Orientation.signs 32 45 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a980a9a3b8b2a6b4a5a895a0956593b583b0839853a253b043b3a26352b460a940a640324085a980a9a3b8b2a6a895a095a3546593b0839853a2534253b3a26352 box22706_3_gram27_run64_eq (run_from_eq row22706Orientation.signs 32 13 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a9 box22706_3_gram27_run96_eq (box22706_3_gram27_run128_eq))))

def box22706_3_gram27 : Tree 12 := .close 141 0x764276b1b78164b042b061b06490b140b13090b640b6b296b4a5b1a5b98560b4b5a4b0646193b583b0839853b3a263528051b4a092a0b960b46085baa3b8a895b5a4b264b0646593b583b0839853a253b3a26352b4a0b46085a980a9a3b8b2a6b4a5a895a0956593b583b0839853a253b043b3a26352b460a940a640324085a980a9a3b8b2a6a895a095a3546593b0839853a2534253b3a26352a940a64085a980a9a3b8b2a6a895a0959853a253b3a2954164904390a940324085a9a3b8b2a6a895a0959853a253425391439043b3a295414390a940a6406340324085a9b2a6a895a395a095a35465939853a253425391439043954164904390a940a64063403240a395a095a354425395439143904343519541915095405310
private theorem box22706_3_gram27_checked : box22706_3_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box22706_3_gram27_run (by decide +kernel)

def box22706_3_gram25 : Tree 12 := .split 7 0x4390a2409140a154a05440519541 0 5 (183703308021025) box22706_3_gram26 box22706_3_gram27
private theorem box22706_3_gram25_checked : box22706_3_gram25.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box22706_3_gram25_run box22706_3_gram25_left_eq box22706_3_gram25_right_eq box22706_3_gram26_checked box22706_3_gram27_checked

def box22706_3_gram19 : Tree 12 := .split 3 0x6490a0514051 4 5 (136349961869815) box22706_3_gram20 box22706_3_gram25
private theorem box22706_3_gram19_checked : box22706_3_gram19.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box22706_3_gram19_run box22706_3_gram19_left_eq box22706_3_gram19_right_eq box22706_3_gram20_checked box22706_3_gram25_checked

def box22706_3_gram17 : Tree 12 := .split 2 0xa341a154 0 5 (162140989275806) box22706_3_gram18 box22706_3_gram19
private theorem box22706_3_gram17_checked : box22706_3_gram17.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box22706_3_gram17_run box22706_3_gram17_left_eq box22706_3_gram17_right_eq box22706_3_gram18_checked box22706_3_gram19_checked

private def box22706_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram16_right.bind (run row22706Orientation.signs 3 0xa3414375a154))).map Grid.toRows)
private def box22706_3_gram28_run0 : Option (Grid 12) := box22706_3_gram28_run0Rows.map Grid.ofRows
private theorem box22706_3_gram28_run0_eq : (box22706_3_gram16_right.bind (run row22706Orientation.signs 3 0xa3414375a154)) = box22706_3_gram28_run0 := by decide +kernel

private theorem box22706_3_gram28_run : box22706_3_gram16_right.bind (run row22706Orientation.signs 3 0xa3414375a154) = box22706_3_gram28_run0 :=
  box22706_3_gram28_run0_eq

private def box22706_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram28_run0 0 0 0 5 (162140989275806) false).map Grid.toRows)
private def box22706_3_gram28_left : Option (Grid 12) := box22706_3_gram28_leftRows.map Grid.ofRows
private theorem box22706_3_gram28_left_eq : splitChild? row22706Orientation.signs box22706_3_gram28_run0 0 0 0 5 (162140989275806) false = box22706_3_gram28_left := by decide +kernel

private def box22706_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram28_run0 0 0 0 5 (162140989275806) true).map Grid.toRows)
private def box22706_3_gram28_right : Option (Grid 12) := box22706_3_gram28_rightRows.map Grid.ofRows
private theorem box22706_3_gram28_right_eq : splitChild? row22706Orientation.signs box22706_3_gram28_run0 0 0 0 5 (162140989275806) true = box22706_3_gram28_right := by decide +kernel

private def box22706_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram28_left.bind (run row22706Orientation.signs 32 0x86a0a89086909860a940a64086ba80a9a6b8a098a8b6a895a09586749574985397539053805376429532853275325432827173514251405185319231432150218690649043902150a940a6409540843021305420532053103210a095738584759574a054985397539253425380536052753273514051954185315021649021509540654021305420531032107385914360524051432150214390215065408530213054203210425360424251a05180514051502121505310))).map Grid.toRows)
private def box22706_3_gram29_run0 : Option (Grid 12) := box22706_3_gram29_run0Rows.map Grid.ofRows
private theorem box22706_3_gram29_run0_eq : (box22706_3_gram28_left.bind (run row22706Orientation.signs 32 0x86a0a89086909860a940a64086ba80a9a6b8a098a8b6a895a09586749574985397539053805376429532853275325432827173514251405185319231432150218690649043902150a940a6409540843021305420532053103210a095738584759574a054985397539253425380536052753273514051954185315021649021509540654021305420531032107385914360524051432150214390215065408530213054203210425360424251a05180514051502121505310)) = box22706_3_gram29_run0 := by decide +kernel

private def box22706_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram29_run0.bind (run row22706Orientation.signs 32 0x86a0a89086909860a940a64086ba80a9a6b8a098a8b6a895a09586749574985397539053805376429532853275325432827173514251405185319231432150218690649043902150a940a6409540843021305420532053103210a095738584759574a0549853975392534253805360527532735140519541))).map Grid.toRows)
private def box22706_3_gram29_run32 : Option (Grid 12) := box22706_3_gram29_run32Rows.map Grid.ofRows
private theorem box22706_3_gram29_run32_eq : (box22706_3_gram29_run0.bind (run row22706Orientation.signs 32 0x86a0a89086909860a940a64086ba80a9a6b8a098a8b6a895a09586749574985397539053805376429532853275325432827173514251405185319231432150218690649043902150a940a6409540843021305420532053103210a095738584759574a0549853975392534253805360527532735140519541)) = box22706_3_gram29_run32 := by decide +kernel

private def box22706_3_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram29_run32.bind (run row22706Orientation.signs 28 0x86a0a89086909860a940a64086ba80a9a6b8a098a8b6a895a095867495749853975390538053764295328532753254328271735142514051))).map Grid.toRows)
private def box22706_3_gram29_run64 : Option (Grid 12) := box22706_3_gram29_run64Rows.map Grid.ofRows
private theorem box22706_3_gram29_run64_eq : (box22706_3_gram29_run32.bind (run row22706Orientation.signs 28 0x86a0a89086909860a940a64086ba80a9a6b8a098a8b6a895a095867495749853975390538053764295328532753254328271735142514051)) = box22706_3_gram29_run64 := by decide +kernel

private theorem box22706_3_gram29_run : box22706_3_gram28_left.bind (run row22706Orientation.signs 92 0x86a0a89086909860a940a64086ba80a9a6b8a098a8b6a895a09586749574985397539053805376429532853275325432827173514251405185319231432150218690649043902150a940a6409540843021305420532053103210a095738584759574a054985397539253425380536052753273514051954185315021649021509540654021305420531032107385914360524051432150214390215065408530213054203210425360424251a05180514051502121505310) = box22706_3_gram29_run64 :=
  run_from_eq row22706Orientation.signs 32 60 0x86a0a89086909860a940a64086ba80a9a6b8a098a8b6a895a09586749574985397539053805376429532853275325432827173514251405185319231432150218690649043902150a940a6409540843021305420532053103210a095738584759574a054985397539253425380536052753273514051954185315021649021509540654021305420531032107385914360524051432150214390215065408530213054203210425360424251a05180514051502121505310 box22706_3_gram29_run0_eq (run_from_eq row22706Orientation.signs 32 28 0x86a0a89086909860a940a64086ba80a9a6b8a098a8b6a895a09586749574985397539053805376429532853275325432827173514251405185319231432150218690649043902150a940a6409540843021305420532053103210a095738584759574a0549853975392534253805360527532735140519541 box22706_3_gram29_run32_eq (box22706_3_gram29_run64_eq))

def box22706_3_gram29 : Tree 12 := .close 92 0x86a0a89086909860a940a64086ba80a9a6b8a098a8b6a895a09586749574985397539053805376429532853275325432827173514251405185319231432150218690649043902150a940a6409540843021305420532053103210a095738584759574a054985397539253425380536052753273514051954185315021649021509540654021305420531032107385914360524051432150214390215065408530213054203210425360424251a05180514051502121505310
private theorem box22706_3_gram29_checked : box22706_3_gram29.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box22706_3_gram29_run (by decide +kernel)

private def box22706_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram28_right.bind (run row22706Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22706_3_gram30_run0 : Option (Grid 12) := box22706_3_gram30_run0Rows.map Grid.ofRows
private theorem box22706_3_gram30_run0_eq : (box22706_3_gram28_right.bind (run row22706Orientation.signs 1 0x5310)) = box22706_3_gram30_run0 := by decide +kernel

private theorem box22706_3_gram30_run : box22706_3_gram28_right.bind (run row22706Orientation.signs 1 0x5310) = box22706_3_gram30_run0 :=
  box22706_3_gram30_run0_eq

private def box22706_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram30_run0 0 0 4 5 (182293738467435) false).map Grid.toRows)
private def box22706_3_gram30_left : Option (Grid 12) := box22706_3_gram30_leftRows.map Grid.ofRows
private theorem box22706_3_gram30_left_eq : splitChild? row22706Orientation.signs box22706_3_gram30_run0 0 0 4 5 (182293738467435) false = box22706_3_gram30_left := by decide +kernel

private def box22706_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram30_run0 0 0 4 5 (182293738467435) true).map Grid.toRows)
private def box22706_3_gram30_right : Option (Grid 12) := box22706_3_gram30_rightRows.map Grid.ofRows
private theorem box22706_3_gram30_right_eq : splitChild? row22706Orientation.signs box22706_3_gram30_run0 0 0 4 5 (182293738467435) true = box22706_3_gram30_right := by decide +kernel

private def box22706_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram30_left.bind (run row22706Orientation.signs 11 0x97544253954164903240604243904253914343514051))).map Grid.toRows)
private def box22706_3_gram31_run0 : Option (Grid 12) := box22706_3_gram31_run0Rows.map Grid.ofRows
private theorem box22706_3_gram31_run0_eq : (box22706_3_gram30_left.bind (run row22706Orientation.signs 11 0x97544253954164903240604243904253914343514051)) = box22706_3_gram31_run0 := by decide +kernel

private theorem box22706_3_gram31_run : box22706_3_gram30_left.bind (run row22706Orientation.signs 11 0x97544253954164903240604243904253914343514051) = box22706_3_gram31_run0 :=
  box22706_3_gram31_run0_eq

private def box22706_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram31_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box22706_3_gram31_left : Option (Grid 12) := box22706_3_gram31_leftRows.map Grid.ofRows
private theorem box22706_3_gram31_left_eq : splitChild? row22706Orientation.signs box22706_3_gram31_run0 0 0 0 5 (183703308021025) false = box22706_3_gram31_left := by decide +kernel

private def box22706_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_3_gram31_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box22706_3_gram31_right : Option (Grid 12) := box22706_3_gram31_rightRows.map Grid.ofRows
private theorem box22706_3_gram31_right_eq : splitChild? row22706Orientation.signs box22706_3_gram31_run0 0 0 0 5 (183703308021025) true = box22706_3_gram31_right := by decide +kernel

private def box22706_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram31_left.bind (run row22706Orientation.signs 32 0x986086baa6b8a8b6a89598538690a940a64086ba85a980a9a8b6a895a09598536042954186906490a940a64086ba85a980a9a895a09598534253914360428571954164904390a940a6403240a0957194a05497534253954391436042753273514351a051405185315310))).map Grid.toRows)
private def box22706_3_gram32_run0 : Option (Grid 12) := box22706_3_gram32_run0Rows.map Grid.ofRows
private theorem box22706_3_gram32_run0_eq : (box22706_3_gram31_left.bind (run row22706Orientation.signs 32 0x986086baa6b8a8b6a89598538690a940a64086ba85a980a9a8b6a895a09598536042954186906490a940a64086ba85a980a9a895a09598534253914360428571954164904390a940a6403240a0957194a05497534253954391436042753273514351a051405185315310)) = box22706_3_gram32_run0 := by decide +kernel

private def box22706_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram32_run0.bind (run row22706Orientation.signs 21 0x986086baa6b8a8b6a89598538690a940a64086ba85a980a9a8b6a895a09598536042954186906490a940))).map Grid.toRows)
private def box22706_3_gram32_run32 : Option (Grid 12) := box22706_3_gram32_run32Rows.map Grid.ofRows
private theorem box22706_3_gram32_run32_eq : (box22706_3_gram32_run0.bind (run row22706Orientation.signs 21 0x986086baa6b8a8b6a89598538690a940a64086ba85a980a9a8b6a895a09598536042954186906490a940)) = box22706_3_gram32_run32 := by decide +kernel

private theorem box22706_3_gram32_run : box22706_3_gram31_left.bind (run row22706Orientation.signs 53 0x986086baa6b8a8b6a89598538690a940a64086ba85a980a9a8b6a895a09598536042954186906490a940a64086ba85a980a9a895a09598534253914360428571954164904390a940a6403240a0957194a05497534253954391436042753273514351a051405185315310) = box22706_3_gram32_run32 :=
  run_from_eq row22706Orientation.signs 32 21 0x986086baa6b8a8b6a89598538690a940a64086ba85a980a9a8b6a895a09598536042954186906490a940a64086ba85a980a9a895a09598534253914360428571954164904390a940a6403240a0957194a05497534253954391436042753273514351a051405185315310 box22706_3_gram32_run0_eq (box22706_3_gram32_run32_eq)

def box22706_3_gram32 : Tree 12 := .close 53 0x986086baa6b8a8b6a89598538690a940a64086ba85a980a9a8b6a895a09598536042954186906490a940a64086ba85a980a9a895a09598534253914360428571954164904390a940a6403240a0957194a05497534253954391436042753273514351a051405185315310
private theorem box22706_3_gram32_checked : box22706_3_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box22706_3_gram32_run (by decide +kernel)

private def box22706_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram31_right.bind (run row22706Orientation.signs 32 0xb0a4a0544093b083b46380535043b3a263526342435153418531543140316490a3904390a240324053104310b4a8b2a6a895a0958475a354859365939853a253425395439043504363426042435195415341543140316490a3904390a940a6406340a2403240843085a9a895a395a09580934093985342539543914390434351405195305310))).map Grid.toRows)
private def box22706_3_gram33_run0 : Option (Grid 12) := box22706_3_gram33_run0Rows.map Grid.ofRows
private theorem box22706_3_gram33_run0_eq : (box22706_3_gram31_right.bind (run row22706Orientation.signs 32 0xb0a4a0544093b083b46380535043b3a263526342435153418531543140316490a3904390a240324053104310b4a8b2a6a895a0958475a354859365939853a253425395439043504363426042435195415341543140316490a3904390a940a6406340a2403240843085a9a895a395a09580934093985342539543914390434351405195305310)) = box22706_3_gram33_run0 := by decide +kernel

private def box22706_3_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram33_run0.bind (run row22706Orientation.signs 32 0xb0a4a0544093b083b46380535043b3a263526342435153418531543140316490a3904390a240324053104310b4a8b2a6a895a0958475a354859365939853a253425395439043))).map Grid.toRows)
private def box22706_3_gram33_run32 : Option (Grid 12) := box22706_3_gram33_run32Rows.map Grid.ofRows
private theorem box22706_3_gram33_run32_eq : (box22706_3_gram33_run0.bind (run row22706Orientation.signs 32 0xb0a4a0544093b083b46380535043b3a263526342435153418531543140316490a3904390a240324053104310b4a8b2a6a895a0958475a354859365939853a253425395439043)) = box22706_3_gram33_run32 := by decide +kernel

private def box22706_3_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram33_run32.bind (run row22706Orientation.signs 3 0xb0a4a0544093))).map Grid.toRows)
private def box22706_3_gram33_run64 : Option (Grid 12) := box22706_3_gram33_run64Rows.map Grid.ofRows
private theorem box22706_3_gram33_run64_eq : (box22706_3_gram33_run32.bind (run row22706Orientation.signs 3 0xb0a4a0544093)) = box22706_3_gram33_run64 := by decide +kernel

private theorem box22706_3_gram33_run : box22706_3_gram31_right.bind (run row22706Orientation.signs 67 0xb0a4a0544093b083b46380535043b3a263526342435153418531543140316490a3904390a240324053104310b4a8b2a6a895a0958475a354859365939853a253425395439043504363426042435195415341543140316490a3904390a940a6406340a2403240843085a9a895a395a09580934093985342539543914390434351405195305310) = box22706_3_gram33_run64 :=
  run_from_eq row22706Orientation.signs 32 35 0xb0a4a0544093b083b46380535043b3a263526342435153418531543140316490a3904390a240324053104310b4a8b2a6a895a0958475a354859365939853a253425395439043504363426042435195415341543140316490a3904390a940a6406340a2403240843085a9a895a395a09580934093985342539543914390434351405195305310 box22706_3_gram33_run0_eq (run_from_eq row22706Orientation.signs 32 3 0xb0a4a0544093b083b46380535043b3a263526342435153418531543140316490a3904390a240324053104310b4a8b2a6a895a0958475a354859365939853a253425395439043 box22706_3_gram33_run32_eq (box22706_3_gram33_run64_eq))

def box22706_3_gram33 : Tree 12 := .close 67 0xb0a4a0544093b083b46380535043b3a263526342435153418531543140316490a3904390a240324053104310b4a8b2a6a895a0958475a354859365939853a253425395439043504363426042435195415341543140316490a3904390a940a6406340a2403240843085a9a895a395a09580934093985342539543914390434351405195305310
private theorem box22706_3_gram33_checked : box22706_3_gram33.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box22706_3_gram33_run (by decide +kernel)

def box22706_3_gram31 : Tree 12 := .split 11 0x97544253954164903240604243904253914343514051 0 5 (183703308021025) box22706_3_gram32 box22706_3_gram33
private theorem box22706_3_gram31_checked : box22706_3_gram31.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box22706_3_gram31_run box22706_3_gram31_left_eq box22706_3_gram31_right_eq box22706_3_gram32_checked box22706_3_gram33_checked

private def box22706_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_3_gram30_right.bind (run row22706Orientation.signs 1 0x5042))).map Grid.toRows)
private def box22706_3_gram34_run0 : Option (Grid 12) := box22706_3_gram34_run0Rows.map Grid.ofRows
private theorem box22706_3_gram34_run0_eq : (box22706_3_gram30_right.bind (run row22706Orientation.signs 1 0x5042)) = box22706_3_gram34_run0 := by decide +kernel

private theorem box22706_3_gram34_run : box22706_3_gram30_right.bind (run row22706Orientation.signs 1 0x5042) = box22706_3_gram34_run0 :=
  box22706_3_gram34_run0_eq

def box22706_3_gram34 : Tree 12 := .close 1 0x5042
private theorem box22706_3_gram34_checked : box22706_3_gram34.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box22706_3_gram34_run (by decide +kernel)

def box22706_3_gram30 : Tree 12 := .split 1 0x5310 4 5 (182293738467435) box22706_3_gram31 box22706_3_gram34
private theorem box22706_3_gram30_checked : box22706_3_gram30.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box22706_3_gram30_run box22706_3_gram30_left_eq box22706_3_gram30_right_eq box22706_3_gram31_checked box22706_3_gram34_checked

def box22706_3_gram28 : Tree 12 := .split 3 0xa3414375a154 0 5 (162140989275806) box22706_3_gram29 box22706_3_gram30
private theorem box22706_3_gram28_checked : box22706_3_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box22706_3_gram28_run box22706_3_gram28_left_eq box22706_3_gram28_right_eq box22706_3_gram29_checked box22706_3_gram30_checked

def box22706_3_gram16 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 4 5 (159321850168625) box22706_3_gram17 box22706_3_gram28
theorem box22706_3_gram16_checked : box22706_3_gram16.checkToFrom row22706Orientation.signs (fun _ => false) box22706_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_3_gram16_run box22706_3_gram16_left_eq box22706_3_gram16_right_eq box22706_3_gram17_checked box22706_3_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

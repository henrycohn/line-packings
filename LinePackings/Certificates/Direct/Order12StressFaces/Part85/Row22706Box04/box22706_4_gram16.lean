module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box04.Bounds

/-! # Gram checks for row 22706 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram0_right.bind (run row22706Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
private def box22706_4_gram16_run0 : Option (Grid 12) := box22706_4_gram16_run0Rows.map Grid.ofRows
private theorem box22706_4_gram16_run0_eq : (box22706_4_gram0_right.bind (run row22706Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box22706_4_gram16_run0 := by decide +kernel

private theorem box22706_4_gram16_run : box22706_4_gram0_right.bind (run row22706Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box22706_4_gram16_run0 :=
  box22706_4_gram16_run0_eq

private def box22706_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram16_run0 0 0 4 5 (159850790940001) false).map Grid.toRows)
private def box22706_4_gram16_left : Option (Grid 12) := box22706_4_gram16_leftRows.map Grid.ofRows
private theorem box22706_4_gram16_left_eq : splitChild? row22706Orientation.signs box22706_4_gram16_run0 0 0 4 5 (159850790940001) false = box22706_4_gram16_left := by decide +kernel

private def box22706_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram16_run0 0 0 4 5 (159850790940001) true).map Grid.toRows)
private def box22706_4_gram16_right : Option (Grid 12) := box22706_4_gram16_rightRows.map Grid.ofRows
private theorem box22706_4_gram16_right_eq : splitChild? row22706Orientation.signs box22706_4_gram16_run0 0 0 4 5 (159850790940001) true = box22706_4_gram16_right := by decide +kernel

private def box22706_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram16_left.bind (run row22706Orientation.signs 3 0xa3414390a154))).map Grid.toRows)
private def box22706_4_gram17_run0 : Option (Grid 12) := box22706_4_gram17_run0Rows.map Grid.ofRows
private theorem box22706_4_gram17_run0_eq : (box22706_4_gram16_left.bind (run row22706Orientation.signs 3 0xa3414390a154)) = box22706_4_gram17_run0 := by decide +kernel

private theorem box22706_4_gram17_run : box22706_4_gram16_left.bind (run row22706Orientation.signs 3 0xa3414390a154) = box22706_4_gram17_run0 :=
  box22706_4_gram17_run0_eq

private def box22706_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram17_run0 0 0 0 5 (162551577998148) false).map Grid.toRows)
private def box22706_4_gram17_left : Option (Grid 12) := box22706_4_gram17_leftRows.map Grid.ofRows
private theorem box22706_4_gram17_left_eq : splitChild? row22706Orientation.signs box22706_4_gram17_run0 0 0 0 5 (162551577998148) false = box22706_4_gram17_left := by decide +kernel

private def box22706_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram17_run0 0 0 0 5 (162551577998148) true).map Grid.toRows)
private def box22706_4_gram17_right : Option (Grid 12) := box22706_4_gram17_rightRows.map Grid.ofRows
private theorem box22706_4_gram17_right_eq : splitChild? row22706Orientation.signs box22706_4_gram17_run0 0 0 0 5 (162551577998148) true = box22706_4_gram17_right := by decide +kernel

private def box22706_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram17_left.bind (run row22706Orientation.signs 32 0x60baa6b8a8b6a0b6a895b08398538053b3a28532827132518531a3215321502186902150a940a64021305320321086baa3b6b2a6a895a0959853a25363528132827185318231a321532150212150a940a64095406540213053203210a395a095a05440515021649021509540a240213032106052a051405150219560215065402130321050212150))).map Grid.toRows)
private def box22706_4_gram18_run0 : Option (Grid 12) := box22706_4_gram18_run0Rows.map Grid.ofRows
private theorem box22706_4_gram18_run0_eq : (box22706_4_gram17_left.bind (run row22706Orientation.signs 32 0x60baa6b8a8b6a0b6a895b08398538053b3a28532827132518531a3215321502186902150a940a64021305320321086baa3b6b2a6a895a0959853a25363528132827185318231a321532150212150a940a64095406540213053203210a395a095a05440515021649021509540a240213032106052a051405150219560215065402130321050212150)) = box22706_4_gram18_run0 := by decide +kernel

private def box22706_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram18_run0.bind (run row22706Orientation.signs 32 0x60baa6b8a8b6a0b6a895b08398538053b3a28532827132518531a3215321502186902150a940a64021305320321086baa3b6b2a6a895a0959853a25363528132827185318231a321))).map Grid.toRows)
private def box22706_4_gram18_run32 : Option (Grid 12) := box22706_4_gram18_run32Rows.map Grid.ofRows
private theorem box22706_4_gram18_run32_eq : (box22706_4_gram18_run0.bind (run row22706Orientation.signs 32 0x60baa6b8a8b6a0b6a895b08398538053b3a28532827132518531a3215321502186902150a940a64021305320321086baa3b6b2a6a895a0959853a25363528132827185318231a321)) = box22706_4_gram18_run32 := by decide +kernel

private def box22706_4_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram18_run32.bind (run row22706Orientation.signs 4 0x60baa6b8a8b6a0b6))).map Grid.toRows)
private def box22706_4_gram18_run64 : Option (Grid 12) := box22706_4_gram18_run64Rows.map Grid.ofRows
private theorem box22706_4_gram18_run64_eq : (box22706_4_gram18_run32.bind (run row22706Orientation.signs 4 0x60baa6b8a8b6a0b6)) = box22706_4_gram18_run64 := by decide +kernel

private theorem box22706_4_gram18_run : box22706_4_gram17_left.bind (run row22706Orientation.signs 68 0x60baa6b8a8b6a0b6a895b08398538053b3a28532827132518531a3215321502186902150a940a64021305320321086baa3b6b2a6a895a0959853a25363528132827185318231a321532150212150a940a64095406540213053203210a395a095a05440515021649021509540a240213032106052a051405150219560215065402130321050212150) = box22706_4_gram18_run64 :=
  run_from_eq row22706Orientation.signs 32 36 0x60baa6b8a8b6a0b6a895b08398538053b3a28532827132518531a3215321502186902150a940a64021305320321086baa3b6b2a6a895a0959853a25363528132827185318231a321532150212150a940a64095406540213053203210a395a095a05440515021649021509540a240213032106052a051405150219560215065402130321050212150 box22706_4_gram18_run0_eq (run_from_eq row22706Orientation.signs 32 4 0x60baa6b8a8b6a0b6a895b08398538053b3a28532827132518531a3215321502186902150a940a64021305320321086baa3b6b2a6a895a0959853a25363528132827185318231a321 box22706_4_gram18_run32_eq (box22706_4_gram18_run64_eq))

def box22706_4_gram18 : Tree 12 := .close 68 0x60baa6b8a8b6a0b6a895b08398538053b3a28532827132518531a3215321502186902150a940a64021305320321086baa3b6b2a6a895a0959853a25363528132827185318231a321532150212150a940a64095406540213053203210a395a095a05440515021649021509540a240213032106052a051405150219560215065402130321050212150
private theorem box22706_4_gram18_checked : box22706_4_gram18.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram18_run (by decide +kernel)

private def box22706_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram17_right.bind (run row22706Orientation.signs 4 0x64904310a0514051))).map Grid.toRows)
private def box22706_4_gram19_run0 : Option (Grid 12) := box22706_4_gram19_run0Rows.map Grid.ofRows
private theorem box22706_4_gram19_run0_eq : (box22706_4_gram17_right.bind (run row22706Orientation.signs 4 0x64904310a0514051)) = box22706_4_gram19_run0 := by decide +kernel

private theorem box22706_4_gram19_run : box22706_4_gram17_right.bind (run row22706Orientation.signs 4 0x64904310a0514051) = box22706_4_gram19_run0 :=
  box22706_4_gram19_run0_eq

private def box22706_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram19_run0 0 0 4 5 (136958655073413) false).map Grid.toRows)
private def box22706_4_gram19_left : Option (Grid 12) := box22706_4_gram19_leftRows.map Grid.ofRows
private theorem box22706_4_gram19_left_eq : splitChild? row22706Orientation.signs box22706_4_gram19_run0 0 0 4 5 (136958655073413) false = box22706_4_gram19_left := by decide +kernel

private def box22706_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram19_run0 0 0 4 5 (136958655073413) true).map Grid.toRows)
private def box22706_4_gram19_right : Option (Grid 12) := box22706_4_gram19_rightRows.map Grid.ofRows
private theorem box22706_4_gram19_right_eq : splitChild? row22706Orientation.signs box22706_4_gram19_run0 0 0 4 5 (136958655073413) true = box22706_4_gram19_right := by decide +kernel

private def box22706_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram19_left.bind (run row22706Orientation.signs 4 0xa240a15440519541))).map Grid.toRows)
private def box22706_4_gram20_run0 : Option (Grid 12) := box22706_4_gram20_run0Rows.map Grid.ofRows
private theorem box22706_4_gram20_run0_eq : (box22706_4_gram19_left.bind (run row22706Orientation.signs 4 0xa240a15440519541)) = box22706_4_gram20_run0 := by decide +kernel

private theorem box22706_4_gram20_run : box22706_4_gram19_left.bind (run row22706Orientation.signs 4 0xa240a15440519541) = box22706_4_gram20_run0 :=
  box22706_4_gram20_run0_eq

private def box22706_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram20_run0 0 0 0 5 (184093320335662) false).map Grid.toRows)
private def box22706_4_gram20_left : Option (Grid 12) := box22706_4_gram20_leftRows.map Grid.ofRows
private theorem box22706_4_gram20_left_eq : splitChild? row22706Orientation.signs box22706_4_gram20_run0 0 0 0 5 (184093320335662) false = box22706_4_gram20_left := by decide +kernel

private def box22706_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram20_run0 0 0 0 5 (184093320335662) true).map Grid.toRows)
private def box22706_4_gram20_right : Option (Grid 12) := box22706_4_gram20_rightRows.map Grid.ofRows
private theorem box22706_4_gram20_right_eq : splitChild? row22706Orientation.signs box22706_4_gram20_run0 0 0 0 5 (184093320335662) true = box22706_4_gram20_right := by decide +kernel

private def box22706_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram20_left.bind (run row22706Orientation.signs 32 0xb064b08364b0b4a0b340a0b680b4b064b083b3a2a321b4a0b460b2a6b083a253b3a2b062a321a64021303210b2a6a395a253a3216490a6409540843021303210a39560524351a251a051805140512150954065405310))).map Grid.toRows)
private def box22706_4_gram21_run0 : Option (Grid 12) := box22706_4_gram21_run0Rows.map Grid.ofRows
private theorem box22706_4_gram21_run0_eq : (box22706_4_gram20_left.bind (run row22706Orientation.signs 32 0xb064b08364b0b4a0b340a0b680b4b064b083b3a2a321b4a0b460b2a6b083a253b3a2b062a321a64021303210b2a6a395a253a3216490a6409540843021303210a39560524351a251a051805140512150954065405310)) = box22706_4_gram21_run0 := by decide +kernel

private def box22706_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram21_run0.bind (run row22706Orientation.signs 11 0xb064b08364b0b4a0b340a0b680b4b064b083b3a2a321))).map Grid.toRows)
private def box22706_4_gram21_run32 : Option (Grid 12) := box22706_4_gram21_run32Rows.map Grid.ofRows
private theorem box22706_4_gram21_run32_eq : (box22706_4_gram21_run0.bind (run row22706Orientation.signs 11 0xb064b08364b0b4a0b340a0b680b4b064b083b3a2a321)) = box22706_4_gram21_run32 := by decide +kernel

private theorem box22706_4_gram21_run : box22706_4_gram20_left.bind (run row22706Orientation.signs 43 0xb064b08364b0b4a0b340a0b680b4b064b083b3a2a321b4a0b460b2a6b083a253b3a2b062a321a64021303210b2a6a395a253a3216490a6409540843021303210a39560524351a251a051805140512150954065405310) = box22706_4_gram21_run32 :=
  run_from_eq row22706Orientation.signs 32 11 0xb064b08364b0b4a0b340a0b680b4b064b083b3a2a321b4a0b460b2a6b083a253b3a2b062a321a64021303210b2a6a395a253a3216490a6409540843021303210a39560524351a251a051805140512150954065405310 box22706_4_gram21_run0_eq (box22706_4_gram21_run32_eq)

def box22706_4_gram21 : Tree 12 := .close 43 0xb064b08364b0b4a0b340a0b680b4b064b083b3a2a321b4a0b460b2a6b083a253b3a2b062a321a64021303210b2a6a395a253a3216490a6409540843021303210a39560524351a251a051805140512150954065405310
private theorem box22706_4_gram21_checked : box22706_4_gram21.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram21_run (by decide +kernel)

private def box22706_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram20_right.bind (run row22706Orientation.signs 9 0x321021533210215391434351405121505310))).map Grid.toRows)
private def box22706_4_gram22_run0 : Option (Grid 12) := box22706_4_gram22_run0Rows.map Grid.ofRows
private theorem box22706_4_gram22_run0_eq : (box22706_4_gram20_right.bind (run row22706Orientation.signs 9 0x321021533210215391434351405121505310)) = box22706_4_gram22_run0 := by decide +kernel

private theorem box22706_4_gram22_run : box22706_4_gram20_right.bind (run row22706Orientation.signs 9 0x321021533210215391434351405121505310) = box22706_4_gram22_run0 :=
  box22706_4_gram22_run0_eq

private def box22706_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram22_run0 0 0 4 5 (125512587140119) false).map Grid.toRows)
private def box22706_4_gram22_left : Option (Grid 12) := box22706_4_gram22_leftRows.map Grid.ofRows
private theorem box22706_4_gram22_left_eq : splitChild? row22706Orientation.signs box22706_4_gram22_run0 0 0 4 5 (125512587140119) false = box22706_4_gram22_left := by decide +kernel

private def box22706_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram22_run0 0 0 4 5 (125512587140119) true).map Grid.toRows)
private def box22706_4_gram22_right : Option (Grid 12) := box22706_4_gram22_rightRows.map Grid.ofRows
private theorem box22706_4_gram22_right_eq : splitChild? row22706Orientation.signs box22706_4_gram22_run0 0 0 4 5 (125512587140119) true = box22706_4_gram22_right := by decide +kernel

private def box22706_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram22_left.bind (run row22706Orientation.signs 32 0xb094b9649064b08364b0b9a0b4a0b960b460b340a0b680b460b4b064b083b4a0b34080b4b064b083b4a0843080b4b064b083b3a2b062b264b4a0b4a9b083b3a2b062b9a0843080a9b2a6b083b3a2b062a940a640b2a69853a253a351a051a6409540a354a154a054425343514051))).map Grid.toRows)
private def box22706_4_gram23_run0 : Option (Grid 12) := box22706_4_gram23_run0Rows.map Grid.ofRows
private theorem box22706_4_gram23_run0_eq : (box22706_4_gram22_left.bind (run row22706Orientation.signs 32 0xb094b9649064b08364b0b9a0b4a0b960b460b340a0b680b460b4b064b083b4a0b34080b4b064b083b4a0843080b4b064b083b3a2b062b264b4a0b4a9b083b3a2b062b9a0843080a9b2a6b083b3a2b062a940a640b2a69853a253a351a051a6409540a354a154a054425343514051)) = box22706_4_gram23_run0 := by decide +kernel

private def box22706_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram23_run0.bind (run row22706Orientation.signs 23 0xb094b9649064b08364b0b9a0b4a0b960b460b340a0b680b460b4b064b083b4a0b34080b4b064b083b4a0843080b4))).map Grid.toRows)
private def box22706_4_gram23_run32 : Option (Grid 12) := box22706_4_gram23_run32Rows.map Grid.ofRows
private theorem box22706_4_gram23_run32_eq : (box22706_4_gram23_run0.bind (run row22706Orientation.signs 23 0xb094b9649064b08364b0b9a0b4a0b960b460b340a0b680b460b4b064b083b4a0b34080b4b064b083b4a0843080b4)) = box22706_4_gram23_run32 := by decide +kernel

private theorem box22706_4_gram23_run : box22706_4_gram22_left.bind (run row22706Orientation.signs 55 0xb094b9649064b08364b0b9a0b4a0b960b460b340a0b680b460b4b064b083b4a0b34080b4b064b083b4a0843080b4b064b083b3a2b062b264b4a0b4a9b083b3a2b062b9a0843080a9b2a6b083b3a2b062a940a640b2a69853a253a351a051a6409540a354a154a054425343514051) = box22706_4_gram23_run32 :=
  run_from_eq row22706Orientation.signs 32 23 0xb094b9649064b08364b0b9a0b4a0b960b460b340a0b680b460b4b064b083b4a0b34080b4b064b083b4a0843080b4b064b083b3a2b062b264b4a0b4a9b083b3a2b062b9a0843080a9b2a6b083b3a2b062a940a640b2a69853a253a351a051a6409540a354a154a054425343514051 box22706_4_gram23_run0_eq (box22706_4_gram23_run32_eq)

def box22706_4_gram23 : Tree 12 := .close 55 0xb094b9649064b08364b0b9a0b4a0b960b460b340a0b680b460b4b064b083b4a0b34080b4b064b083b4a0843080b4b064b083b3a2b062b264b4a0b4a9b083b3a2b062b9a0843080a9b2a6b083b3a2b062a940a640b2a69853a253a351a051a6409540a354a154a054425343514051
private theorem box22706_4_gram23_checked : box22706_4_gram23.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram23_run (by decide +kernel)

private def box22706_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram22_right.bind (run row22706Orientation.signs 32 0xa6b1a6b061b0b1a0a6406140b13060baa0b660b4b064b083b1a2b132a6b0b4a0b34080bab064b083b3a2b4a0b4a980a9b2a6a895b083a253b043b3a2a940a640324080a9b2a6a395a0959853a2534253a351a0519541a940a640a395a095a354a154a05491434351405195419540))).map Grid.toRows)
private def box22706_4_gram24_run0 : Option (Grid 12) := box22706_4_gram24_run0Rows.map Grid.ofRows
private theorem box22706_4_gram24_run0_eq : (box22706_4_gram22_right.bind (run row22706Orientation.signs 32 0xa6b1a6b061b0b1a0a6406140b13060baa0b660b4b064b083b1a2b132a6b0b4a0b34080bab064b083b3a2b4a0b4a980a9b2a6a895b083a253b043b3a2a940a640324080a9b2a6a395a0959853a2534253a351a0519541a940a640a395a095a354a154a05491434351405195419540)) = box22706_4_gram24_run0 := by decide +kernel

private def box22706_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram24_run0.bind (run row22706Orientation.signs 23 0xa6b1a6b061b0b1a0a6406140b13060baa0b660b4b064b083b1a2b132a6b0b4a0b34080bab064b083b3a2b4a0b4a9))).map Grid.toRows)
private def box22706_4_gram24_run32 : Option (Grid 12) := box22706_4_gram24_run32Rows.map Grid.ofRows
private theorem box22706_4_gram24_run32_eq : (box22706_4_gram24_run0.bind (run row22706Orientation.signs 23 0xa6b1a6b061b0b1a0a6406140b13060baa0b660b4b064b083b1a2b132a6b0b4a0b34080bab064b083b3a2b4a0b4a9)) = box22706_4_gram24_run32 := by decide +kernel

private theorem box22706_4_gram24_run : box22706_4_gram22_right.bind (run row22706Orientation.signs 55 0xa6b1a6b061b0b1a0a6406140b13060baa0b660b4b064b083b1a2b132a6b0b4a0b34080bab064b083b3a2b4a0b4a980a9b2a6a895b083a253b043b3a2a940a640324080a9b2a6a395a0959853a2534253a351a0519541a940a640a395a095a354a154a05491434351405195419540) = box22706_4_gram24_run32 :=
  run_from_eq row22706Orientation.signs 32 23 0xa6b1a6b061b0b1a0a6406140b13060baa0b660b4b064b083b1a2b132a6b0b4a0b34080bab064b083b3a2b4a0b4a980a9b2a6a895b083a253b043b3a2a940a640324080a9b2a6a395a0959853a2534253a351a0519541a940a640a395a095a354a154a05491434351405195419540 box22706_4_gram24_run0_eq (box22706_4_gram24_run32_eq)

def box22706_4_gram24 : Tree 12 := .close 55 0xa6b1a6b061b0b1a0a6406140b13060baa0b660b4b064b083b1a2b132a6b0b4a0b34080bab064b083b3a2b4a0b4a980a9b2a6a895b083a253b043b3a2a940a640324080a9b2a6a395a0959853a2534253a351a0519541a940a640a395a095a354a154a05491434351405195419540
private theorem box22706_4_gram24_checked : box22706_4_gram24.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box22706_4_gram24_run (by decide +kernel)

def box22706_4_gram22 : Tree 12 := .split 9 0x321021533210215391434351405121505310 4 5 (125512587140119) box22706_4_gram23 box22706_4_gram24
private theorem box22706_4_gram22_checked : box22706_4_gram22.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box22706_4_gram22_run box22706_4_gram22_left_eq box22706_4_gram22_right_eq box22706_4_gram23_checked box22706_4_gram24_checked

def box22706_4_gram20 : Tree 12 := .split 4 0xa240a15440519541 0 5 (184093320335662) box22706_4_gram21 box22706_4_gram22
private theorem box22706_4_gram20_checked : box22706_4_gram20.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box22706_4_gram20_run box22706_4_gram20_left_eq box22706_4_gram20_right_eq box22706_4_gram21_checked box22706_4_gram22_checked

private def box22706_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram19_right.bind (run row22706Orientation.signs 3 0xa240a1544051))).map Grid.toRows)
private def box22706_4_gram25_run0 : Option (Grid 12) := box22706_4_gram25_run0Rows.map Grid.ofRows
private theorem box22706_4_gram25_run0_eq : (box22706_4_gram19_right.bind (run row22706Orientation.signs 3 0xa240a1544051)) = box22706_4_gram25_run0 := by decide +kernel

private theorem box22706_4_gram25_run : box22706_4_gram19_right.bind (run row22706Orientation.signs 3 0xa240a1544051) = box22706_4_gram25_run0 :=
  box22706_4_gram25_run0_eq

private def box22706_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram25_run0 0 0 0 5 (184093320335662) false).map Grid.toRows)
private def box22706_4_gram25_left : Option (Grid 12) := box22706_4_gram25_leftRows.map Grid.ofRows
private theorem box22706_4_gram25_left_eq : splitChild? row22706Orientation.signs box22706_4_gram25_run0 0 0 0 5 (184093320335662) false = box22706_4_gram25_left := by decide +kernel

private def box22706_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram25_run0 0 0 0 5 (184093320335662) true).map Grid.toRows)
private def box22706_4_gram25_right : Option (Grid 12) := box22706_4_gram25_rightRows.map Grid.ofRows
private theorem box22706_4_gram25_right_eq : splitChild? row22706Orientation.signs box22706_4_gram25_run0 0 0 0 5 (184093320335662) true = box22706_4_gram25_right := by decide +kernel

private def box22706_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram25_left.bind (run row22706Orientation.signs 32 0xb0a4b064b083b3a2a321b4a0b4602130a3b8b083a253b3a2b062a321321080a9b2a6a253a321a890a940a64021303210a395a0959853954164909540a240a0549143605243514051215065405310))).map Grid.toRows)
private def box22706_4_gram26_run0 : Option (Grid 12) := box22706_4_gram26_run0Rows.map Grid.ofRows
private theorem box22706_4_gram26_run0_eq : (box22706_4_gram25_left.bind (run row22706Orientation.signs 32 0xb0a4b064b083b3a2a321b4a0b4602130a3b8b083a253b3a2b062a321321080a9b2a6a253a321a890a940a64021303210a395a0959853954164909540a240a0549143605243514051215065405310)) = box22706_4_gram26_run0 := by decide +kernel

private def box22706_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram26_run0.bind (run row22706Orientation.signs 7 0xb0a4b064b083b3a2a321b4a0b460))).map Grid.toRows)
private def box22706_4_gram26_run32 : Option (Grid 12) := box22706_4_gram26_run32Rows.map Grid.ofRows
private theorem box22706_4_gram26_run32_eq : (box22706_4_gram26_run0.bind (run row22706Orientation.signs 7 0xb0a4b064b083b3a2a321b4a0b460)) = box22706_4_gram26_run32 := by decide +kernel

private theorem box22706_4_gram26_run : box22706_4_gram25_left.bind (run row22706Orientation.signs 39 0xb0a4b064b083b3a2a321b4a0b4602130a3b8b083a253b3a2b062a321321080a9b2a6a253a321a890a940a64021303210a395a0959853954164909540a240a0549143605243514051215065405310) = box22706_4_gram26_run32 :=
  run_from_eq row22706Orientation.signs 32 7 0xb0a4b064b083b3a2a321b4a0b4602130a3b8b083a253b3a2b062a321321080a9b2a6a253a321a890a940a64021303210a395a0959853954164909540a240a0549143605243514051215065405310 box22706_4_gram26_run0_eq (box22706_4_gram26_run32_eq)

def box22706_4_gram26 : Tree 12 := .close 39 0xb0a4b064b083b3a2a321b4a0b4602130a3b8b083a253b3a2b062a321321080a9b2a6a253a321a890a940a64021303210a395a0959853954164909540a240a0549143605243514051215065405310
private theorem box22706_4_gram26_checked : box22706_4_gram26.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram26_run (by decide +kernel)

private def box22706_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram25_right.bind (run row22706Orientation.signs 32 0xb083a253b043b3a2a940a3b8b2a6a253b3a2a3b8b2a6a895a253b3a2a640a3b8b2a6a095a253b3a2a940a640a3b8b2a6a895a095b3a2a940a640b2a6a095a2534390a940a6403240a395a095a354809398534253914390439541649043903210914390434351a05121505310))).map Grid.toRows)
private def box22706_4_gram27_run0 : Option (Grid 12) := box22706_4_gram27_run0Rows.map Grid.ofRows
private theorem box22706_4_gram27_run0_eq : (box22706_4_gram25_right.bind (run row22706Orientation.signs 32 0xb083a253b043b3a2a940a3b8b2a6a253b3a2a3b8b2a6a895a253b3a2a640a3b8b2a6a095a253b3a2a940a640a3b8b2a6a895a095b3a2a940a640b2a6a095a2534390a940a6403240a395a095a354809398534253914390439541649043903210914390434351a05121505310)) = box22706_4_gram27_run0 := by decide +kernel

private def box22706_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram27_run0.bind (run row22706Orientation.signs 22 0xb083a253b043b3a2a940a3b8b2a6a253b3a2a3b8b2a6a895a253b3a2a640a3b8b2a6a095a253b3a2a940a640))).map Grid.toRows)
private def box22706_4_gram27_run32 : Option (Grid 12) := box22706_4_gram27_run32Rows.map Grid.ofRows
private theorem box22706_4_gram27_run32_eq : (box22706_4_gram27_run0.bind (run row22706Orientation.signs 22 0xb083a253b043b3a2a940a3b8b2a6a253b3a2a3b8b2a6a895a253b3a2a640a3b8b2a6a095a253b3a2a940a640)) = box22706_4_gram27_run32 := by decide +kernel

private theorem box22706_4_gram27_run : box22706_4_gram25_right.bind (run row22706Orientation.signs 54 0xb083a253b043b3a2a940a3b8b2a6a253b3a2a3b8b2a6a895a253b3a2a640a3b8b2a6a095a253b3a2a940a640a3b8b2a6a895a095b3a2a940a640b2a6a095a2534390a940a6403240a395a095a354809398534253914390439541649043903210914390434351a05121505310) = box22706_4_gram27_run32 :=
  run_from_eq row22706Orientation.signs 32 22 0xb083a253b043b3a2a940a3b8b2a6a253b3a2a3b8b2a6a895a253b3a2a640a3b8b2a6a095a253b3a2a940a640a3b8b2a6a895a095b3a2a940a640b2a6a095a2534390a940a6403240a395a095a354809398534253914390439541649043903210914390434351a05121505310 box22706_4_gram27_run0_eq (box22706_4_gram27_run32_eq)

private def box22706_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram27_run32 0 0 4 5 (148404723006707) false).map Grid.toRows)
private def box22706_4_gram27_left : Option (Grid 12) := box22706_4_gram27_leftRows.map Grid.ofRows
private theorem box22706_4_gram27_left_eq : splitChild? row22706Orientation.signs box22706_4_gram27_run32 0 0 4 5 (148404723006707) false = box22706_4_gram27_left := by decide +kernel

private def box22706_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram27_run32 0 0 4 5 (148404723006707) true).map Grid.toRows)
private def box22706_4_gram27_right : Option (Grid 12) := box22706_4_gram27_rightRows.map Grid.ofRows
private theorem box22706_4_gram27_right_eq : splitChild? row22706Orientation.signs box22706_4_gram27_run32 0 0 4 5 (148404723006707) true = box22706_4_gram27_right := by decide +kernel

private def box22706_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram27_left.bind (run row22706Orientation.signs 32 0xa640642060baa0b660b4b0836042a6b064b0b4a0a640b34080bab064b0834253b3a2a051b4a064903240b4a980a9a3b8a095a354a154a05498534253b043435140519541b9a0))).map Grid.toRows)
private def box22706_4_gram28_run0 : Option (Grid 12) := box22706_4_gram28_run0Rows.map Grid.ofRows
private theorem box22706_4_gram28_run0_eq : (box22706_4_gram27_left.bind (run row22706Orientation.signs 32 0xa640642060baa0b660b4b0836042a6b064b0b4a0a640b34080bab064b0834253b3a2a051b4a064903240b4a980a9a3b8a095a354a154a05498534253b043435140519541b9a0)) = box22706_4_gram28_run0 := by decide +kernel

private def box22706_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram28_run0.bind (run row22706Orientation.signs 3 0xa640642060ba))).map Grid.toRows)
private def box22706_4_gram28_run32 : Option (Grid 12) := box22706_4_gram28_run32Rows.map Grid.ofRows
private theorem box22706_4_gram28_run32_eq : (box22706_4_gram28_run0.bind (run row22706Orientation.signs 3 0xa640642060ba)) = box22706_4_gram28_run32 := by decide +kernel

private theorem box22706_4_gram28_run : box22706_4_gram27_left.bind (run row22706Orientation.signs 35 0xa640642060baa0b660b4b0836042a6b064b0b4a0a640b34080bab064b0834253b3a2a051b4a064903240b4a980a9a3b8a095a354a154a05498534253b043435140519541b9a0) = box22706_4_gram28_run32 :=
  run_from_eq row22706Orientation.signs 32 3 0xa640642060baa0b660b4b0836042a6b064b0b4a0a640b34080bab064b0834253b3a2a051b4a064903240b4a980a9a3b8a095a354a154a05498534253b043435140519541b9a0 box22706_4_gram28_run0_eq (box22706_4_gram28_run32_eq)

def box22706_4_gram28 : Tree 12 := .close 35 0xa640642060baa0b660b4b0836042a6b064b0b4a0a640b34080bab064b0834253b3a2a051b4a064903240b4a980a9a3b8a095a354a154a05498534253b043435140519541b9a0
private theorem box22706_4_gram28_checked : box22706_4_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram28_run (by decide +kernel)

private def box22706_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram27_right.bind (run row22706Orientation.signs 28 0x32baa3b8a2b6b296b9a5a895b2a3b5839853a253954153414390a9409240324085a9a3b8a895a095a3549853425395439143904343514051))).map Grid.toRows)
private def box22706_4_gram29_run0 : Option (Grid 12) := box22706_4_gram29_run0Rows.map Grid.ofRows
private theorem box22706_4_gram29_run0_eq : (box22706_4_gram27_right.bind (run row22706Orientation.signs 28 0x32baa3b8a2b6b296b9a5a895b2a3b5839853a253954153414390a9409240324085a9a3b8a895a095a3549853425395439143904343514051)) = box22706_4_gram29_run0 := by decide +kernel

private theorem box22706_4_gram29_run : box22706_4_gram27_right.bind (run row22706Orientation.signs 28 0x32baa3b8a2b6b296b9a5a895b2a3b5839853a253954153414390a9409240324085a9a3b8a895a095a3549853425395439143904343514051) = box22706_4_gram29_run0 :=
  box22706_4_gram29_run0_eq

def box22706_4_gram29 : Tree 12 := .close 28 0x32baa3b8a2b6b296b9a5a895b2a3b5839853a253954153414390a9409240324085a9a3b8a895a095a3549853425395439143904343514051
private theorem box22706_4_gram29_checked : box22706_4_gram29.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box22706_4_gram29_run (by decide +kernel)

def box22706_4_gram27 : Tree 12 := .split 54 0xb083a253b043b3a2a940a3b8b2a6a253b3a2a3b8b2a6a895a253b3a2a640a3b8b2a6a095a253b3a2a940a640a3b8b2a6a895a095b3a2a940a640b2a6a095a2534390a940a6403240a395a095a354809398534253914390439541649043903210914390434351a05121505310 4 5 (148404723006707) box22706_4_gram28 box22706_4_gram29
private theorem box22706_4_gram27_checked : box22706_4_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box22706_4_gram27_run box22706_4_gram27_left_eq box22706_4_gram27_right_eq box22706_4_gram28_checked box22706_4_gram29_checked

def box22706_4_gram25 : Tree 12 := .split 3 0xa240a1544051 0 5 (184093320335662) box22706_4_gram26 box22706_4_gram27
private theorem box22706_4_gram25_checked : box22706_4_gram25.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box22706_4_gram25_run box22706_4_gram25_left_eq box22706_4_gram25_right_eq box22706_4_gram26_checked box22706_4_gram27_checked

def box22706_4_gram19 : Tree 12 := .split 4 0x64904310a0514051 4 5 (136958655073413) box22706_4_gram20 box22706_4_gram25
private theorem box22706_4_gram19_checked : box22706_4_gram19.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box22706_4_gram19_run box22706_4_gram19_left_eq box22706_4_gram19_right_eq box22706_4_gram20_checked box22706_4_gram25_checked

def box22706_4_gram17 : Tree 12 := .split 3 0xa3414390a154 0 5 (162551577998148) box22706_4_gram18 box22706_4_gram19
private theorem box22706_4_gram17_checked : box22706_4_gram17.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box22706_4_gram17_run box22706_4_gram17_left_eq box22706_4_gram17_right_eq box22706_4_gram18_checked box22706_4_gram19_checked

private def box22706_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram16_right.bind (run row22706Orientation.signs 2 0xa3414375))).map Grid.toRows)
private def box22706_4_gram30_run0 : Option (Grid 12) := box22706_4_gram30_run0Rows.map Grid.ofRows
private theorem box22706_4_gram30_run0_eq : (box22706_4_gram16_right.bind (run row22706Orientation.signs 2 0xa3414375)) = box22706_4_gram30_run0 := by decide +kernel

private theorem box22706_4_gram30_run : box22706_4_gram16_right.bind (run row22706Orientation.signs 2 0xa3414375) = box22706_4_gram30_run0 :=
  box22706_4_gram30_run0_eq

private def box22706_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram30_run0 0 0 0 5 (162551577998148) false).map Grid.toRows)
private def box22706_4_gram30_left : Option (Grid 12) := box22706_4_gram30_leftRows.map Grid.ofRows
private theorem box22706_4_gram30_left_eq : splitChild? row22706Orientation.signs box22706_4_gram30_run0 0 0 0 5 (162551577998148) false = box22706_4_gram30_left := by decide +kernel

private def box22706_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram30_run0 0 0 0 5 (162551577998148) true).map Grid.toRows)
private def box22706_4_gram30_right : Option (Grid 12) := box22706_4_gram30_rightRows.map Grid.ofRows
private theorem box22706_4_gram30_right_eq : splitChild? row22706Orientation.signs box22706_4_gram30_run0 0 0 0 5 (162551577998148) true = box22706_4_gram30_right := by decide +kernel

private def box22706_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram30_left.bind (run row22706Orientation.signs 32 0xa9809860a94086ba80a9a6b8a098a8b6a895a09595749853975390538642604295328532753282717351425140518531923153215021869064902150a940a64084302130542053203210a095738584759574a0549853975380539143605275327351405195418531432150216490439021509540654021305420531032107385914360524051432150214390215065408530213054203210425360424251a05180514051502121505310))).map Grid.toRows)
private def box22706_4_gram31_run0 : Option (Grid 12) := box22706_4_gram31_run0Rows.map Grid.ofRows
private theorem box22706_4_gram31_run0_eq : (box22706_4_gram30_left.bind (run row22706Orientation.signs 32 0xa9809860a94086ba80a9a6b8a098a8b6a895a09595749853975390538642604295328532753282717351425140518531923153215021869064902150a940a64084302130542053203210a095738584759574a0549853975380539143605275327351405195418531432150216490439021509540654021305420531032107385914360524051432150214390215065408530213054203210425360424251a05180514051502121505310)) = box22706_4_gram31_run0 := by decide +kernel

private def box22706_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram31_run0.bind (run row22706Orientation.signs 32 0xa9809860a94086ba80a9a6b8a098a8b6a895a09595749853975390538642604295328532753282717351425140518531923153215021869064902150a940a64084302130542053203210a095738584759574a05498539753805391436052753273514051954185314321))).map Grid.toRows)
private def box22706_4_gram31_run32 : Option (Grid 12) := box22706_4_gram31_run32Rows.map Grid.ofRows
private theorem box22706_4_gram31_run32_eq : (box22706_4_gram31_run0.bind (run row22706Orientation.signs 32 0xa9809860a94086ba80a9a6b8a098a8b6a895a09595749853975390538642604295328532753282717351425140518531923153215021869064902150a940a64084302130542053203210a095738584759574a05498539753805391436052753273514051954185314321)) = box22706_4_gram31_run32 := by decide +kernel

private def box22706_4_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram31_run32.bind (run row22706Orientation.signs 21 0xa9809860a94086ba80a9a6b8a098a8b6a895a09595749853975390538642604295328532753282717351))).map Grid.toRows)
private def box22706_4_gram31_run64 : Option (Grid 12) := box22706_4_gram31_run64Rows.map Grid.ofRows
private theorem box22706_4_gram31_run64_eq : (box22706_4_gram31_run32.bind (run row22706Orientation.signs 21 0xa9809860a94086ba80a9a6b8a098a8b6a895a09595749853975390538642604295328532753282717351)) = box22706_4_gram31_run64 := by decide +kernel

private theorem box22706_4_gram31_run : box22706_4_gram30_left.bind (run row22706Orientation.signs 85 0xa9809860a94086ba80a9a6b8a098a8b6a895a09595749853975390538642604295328532753282717351425140518531923153215021869064902150a940a64084302130542053203210a095738584759574a0549853975380539143605275327351405195418531432150216490439021509540654021305420531032107385914360524051432150214390215065408530213054203210425360424251a05180514051502121505310) = box22706_4_gram31_run64 :=
  run_from_eq row22706Orientation.signs 32 53 0xa9809860a94086ba80a9a6b8a098a8b6a895a09595749853975390538642604295328532753282717351425140518531923153215021869064902150a940a64084302130542053203210a095738584759574a0549853975380539143605275327351405195418531432150216490439021509540654021305420531032107385914360524051432150214390215065408530213054203210425360424251a05180514051502121505310 box22706_4_gram31_run0_eq (run_from_eq row22706Orientation.signs 32 21 0xa9809860a94086ba80a9a6b8a098a8b6a895a09595749853975390538642604295328532753282717351425140518531923153215021869064902150a940a64084302130542053203210a095738584759574a05498539753805391436052753273514051954185314321 box22706_4_gram31_run32_eq (box22706_4_gram31_run64_eq))

def box22706_4_gram31 : Tree 12 := .close 85 0xa9809860a94086ba80a9a6b8a098a8b6a895a09595749853975390538642604295328532753282717351425140518531923153215021869064902150a940a64084302130542053203210a095738584759574a0549853975380539143605275327351405195418531432150216490439021509540654021305420531032107385914360524051432150214390215065408530213054203210425360424251a05180514051502121505310
private theorem box22706_4_gram31_checked : box22706_4_gram31.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram31_run (by decide +kernel)

private def box22706_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram30_right.bind (run row22706Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22706_4_gram32_run0 : Option (Grid 12) := box22706_4_gram32_run0Rows.map Grid.ofRows
private theorem box22706_4_gram32_run0_eq : (box22706_4_gram30_right.bind (run row22706Orientation.signs 1 0x5310)) = box22706_4_gram32_run0 := by decide +kernel

private theorem box22706_4_gram32_run : box22706_4_gram30_right.bind (run row22706Orientation.signs 1 0x5310) = box22706_4_gram32_run0 :=
  box22706_4_gram32_run0_eq

private def box22706_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram32_run0 0 0 4 5 (182742926806589) false).map Grid.toRows)
private def box22706_4_gram32_left : Option (Grid 12) := box22706_4_gram32_leftRows.map Grid.ofRows
private theorem box22706_4_gram32_left_eq : splitChild? row22706Orientation.signs box22706_4_gram32_run0 0 0 4 5 (182742926806589) false = box22706_4_gram32_left := by decide +kernel

private def box22706_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram32_run0 0 0 4 5 (182742926806589) true).map Grid.toRows)
private def box22706_4_gram32_right : Option (Grid 12) := box22706_4_gram32_rightRows.map Grid.ofRows
private theorem box22706_4_gram32_right_eq : splitChild? row22706Orientation.signs box22706_4_gram32_run0 0 0 4 5 (182742926806589) true = box22706_4_gram32_right := by decide +kernel

private def box22706_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram32_left.bind (run row22706Orientation.signs 7 0x95414390a1544253914343514051))).map Grid.toRows)
private def box22706_4_gram33_run0 : Option (Grid 12) := box22706_4_gram33_run0Rows.map Grid.ofRows
private theorem box22706_4_gram33_run0_eq : (box22706_4_gram32_left.bind (run row22706Orientation.signs 7 0x95414390a1544253914343514051)) = box22706_4_gram33_run0 := by decide +kernel

private theorem box22706_4_gram33_run : box22706_4_gram32_left.bind (run row22706Orientation.signs 7 0x95414390a1544253914343514051) = box22706_4_gram33_run0 :=
  box22706_4_gram33_run0_eq

private def box22706_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram33_run0 0 0 0 5 (184093320335662) false).map Grid.toRows)
private def box22706_4_gram33_left : Option (Grid 12) := box22706_4_gram33_leftRows.map Grid.ofRows
private theorem box22706_4_gram33_left_eq : splitChild? row22706Orientation.signs box22706_4_gram33_run0 0 0 0 5 (184093320335662) false = box22706_4_gram33_left := by decide +kernel

private def box22706_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram33_run0 0 0 0 5 (184093320335662) true).map Grid.toRows)
private def box22706_4_gram33_right : Option (Grid 12) := box22706_4_gram33_rightRows.map Grid.ofRows
private theorem box22706_4_gram33_right_eq : splitChild? row22706Orientation.signs box22706_4_gram33_run0 0 0 0 5 (184093320335662) true = box22706_4_gram33_right := by decide +kernel

private def box22706_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram33_left.bind (run row22706Orientation.signs 32 0xa8b6a89598a1a9818690a64086ba85a981a9a6b8a198a098a8b6a895985386906490a940a64086ba85a9a895a09598538053604295416490a940a64085a980a9a895a09598749754425391436042954164904390a9403240a0958475a05442539543914360424351a051405185315310))).map Grid.toRows)
private def box22706_4_gram34_run0 : Option (Grid 12) := box22706_4_gram34_run0Rows.map Grid.ofRows
private theorem box22706_4_gram34_run0_eq : (box22706_4_gram33_left.bind (run row22706Orientation.signs 32 0xa8b6a89598a1a9818690a64086ba85a981a9a6b8a198a098a8b6a895985386906490a940a64086ba85a9a895a09598538053604295416490a940a64085a980a9a895a09598749754425391436042954164904390a9403240a0958475a05442539543914360424351a051405185315310)) = box22706_4_gram34_run0 := by decide +kernel

private def box22706_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram34_run0.bind (run row22706Orientation.signs 24 0xa8b6a89598a1a9818690a64086ba85a981a9a6b8a198a098a8b6a895985386906490a940a64086ba85a9a895a0959853))).map Grid.toRows)
private def box22706_4_gram34_run32 : Option (Grid 12) := box22706_4_gram34_run32Rows.map Grid.ofRows
private theorem box22706_4_gram34_run32_eq : (box22706_4_gram34_run0.bind (run row22706Orientation.signs 24 0xa8b6a89598a1a9818690a64086ba85a981a9a6b8a198a098a8b6a895985386906490a940a64086ba85a9a895a0959853)) = box22706_4_gram34_run32 := by decide +kernel

private theorem box22706_4_gram34_run : box22706_4_gram33_left.bind (run row22706Orientation.signs 56 0xa8b6a89598a1a9818690a64086ba85a981a9a6b8a198a098a8b6a895985386906490a940a64086ba85a9a895a09598538053604295416490a940a64085a980a9a895a09598749754425391436042954164904390a9403240a0958475a05442539543914360424351a051405185315310) = box22706_4_gram34_run32 :=
  run_from_eq row22706Orientation.signs 32 24 0xa8b6a89598a1a9818690a64086ba85a981a9a6b8a198a098a8b6a895985386906490a940a64086ba85a9a895a09598538053604295416490a940a64085a980a9a895a09598749754425391436042954164904390a9403240a0958475a05442539543914360424351a051405185315310 box22706_4_gram34_run0_eq (box22706_4_gram34_run32_eq)

def box22706_4_gram34 : Tree 12 := .close 56 0xa8b6a89598a1a9818690a64086ba85a981a9a6b8a198a098a8b6a895985386906490a940a64086ba85a9a895a09598538053604295416490a940a64085a980a9a895a09598749754425391436042954164904390a9403240a0958475a05442539543914360424351a051405185315310
private theorem box22706_4_gram34_checked : box22706_4_gram34.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram34_run (by decide +kernel)

private def box22706_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram33_right.bind (run row22706Orientation.signs 32 0xb986b9a5b5a4b583b46398539543b3a2635243515341953185315431869064904390a940a24032405310431086ba85a980a9b4a8b398b2a6a895a395a054859365939853a25342539543904350436342604243515341953154314031a3904390a940a640a2403240843085a9a895a09580934093985342539543914390434351405195305310))).map Grid.toRows)
private def box22706_4_gram35_run0 : Option (Grid 12) := box22706_4_gram35_run0Rows.map Grid.ofRows
private theorem box22706_4_gram35_run0_eq : (box22706_4_gram33_right.bind (run row22706Orientation.signs 32 0xb986b9a5b5a4b583b46398539543b3a2635243515341953185315431869064904390a940a24032405310431086ba85a980a9b4a8b398b2a6a895a395a054859365939853a25342539543904350436342604243515341953154314031a3904390a940a640a2403240843085a9a895a09580934093985342539543914390434351405195305310)) = box22706_4_gram35_run0 := by decide +kernel

private def box22706_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram35_run0.bind (run row22706Orientation.signs 32 0xb986b9a5b5a4b583b46398539543b3a2635243515341953185315431869064904390a940a24032405310431086ba85a980a9b4a8b398b2a6a895a395a054859365939853a253))).map Grid.toRows)
private def box22706_4_gram35_run32 : Option (Grid 12) := box22706_4_gram35_run32Rows.map Grid.ofRows
private theorem box22706_4_gram35_run32_eq : (box22706_4_gram35_run0.bind (run row22706Orientation.signs 32 0xb986b9a5b5a4b583b46398539543b3a2635243515341953185315431869064904390a940a24032405310431086ba85a980a9b4a8b398b2a6a895a395a054859365939853a253)) = box22706_4_gram35_run32 := by decide +kernel

private def box22706_4_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram35_run32.bind (run row22706Orientation.signs 3 0xb986b9a5b5a4))).map Grid.toRows)
private def box22706_4_gram35_run64 : Option (Grid 12) := box22706_4_gram35_run64Rows.map Grid.ofRows
private theorem box22706_4_gram35_run64_eq : (box22706_4_gram35_run32.bind (run row22706Orientation.signs 3 0xb986b9a5b5a4)) = box22706_4_gram35_run64 := by decide +kernel

private theorem box22706_4_gram35_run : box22706_4_gram33_right.bind (run row22706Orientation.signs 67 0xb986b9a5b5a4b583b46398539543b3a2635243515341953185315431869064904390a940a24032405310431086ba85a980a9b4a8b398b2a6a895a395a054859365939853a25342539543904350436342604243515341953154314031a3904390a940a640a2403240843085a9a895a09580934093985342539543914390434351405195305310) = box22706_4_gram35_run64 :=
  run_from_eq row22706Orientation.signs 32 35 0xb986b9a5b5a4b583b46398539543b3a2635243515341953185315431869064904390a940a24032405310431086ba85a980a9b4a8b398b2a6a895a395a054859365939853a25342539543904350436342604243515341953154314031a3904390a940a640a2403240843085a9a895a09580934093985342539543914390434351405195305310 box22706_4_gram35_run0_eq (run_from_eq row22706Orientation.signs 32 3 0xb986b9a5b5a4b583b46398539543b3a2635243515341953185315431869064904390a940a24032405310431086ba85a980a9b4a8b398b2a6a895a395a054859365939853a253 box22706_4_gram35_run32_eq (box22706_4_gram35_run64_eq))

def box22706_4_gram35 : Tree 12 := .close 67 0xb986b9a5b5a4b583b46398539543b3a2635243515341953185315431869064904390a940a24032405310431086ba85a980a9b4a8b398b2a6a895a395a054859365939853a25342539543904350436342604243515341953154314031a3904390a940a640a2403240843085a9a895a09580934093985342539543914390434351405195305310
private theorem box22706_4_gram35_checked : box22706_4_gram35.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box22706_4_gram35_run (by decide +kernel)

def box22706_4_gram33 : Tree 12 := .split 7 0x95414390a1544253914343514051 0 5 (184093320335662) box22706_4_gram34 box22706_4_gram35
private theorem box22706_4_gram33_checked : box22706_4_gram33.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box22706_4_gram33_run box22706_4_gram33_left_eq box22706_4_gram33_right_eq box22706_4_gram34_checked box22706_4_gram35_checked

private def box22706_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram32_right.bind (run row22706Orientation.signs 1 0x5042))).map Grid.toRows)
private def box22706_4_gram36_run0 : Option (Grid 12) := box22706_4_gram36_run0Rows.map Grid.ofRows
private theorem box22706_4_gram36_run0_eq : (box22706_4_gram32_right.bind (run row22706Orientation.signs 1 0x5042)) = box22706_4_gram36_run0 := by decide +kernel

private theorem box22706_4_gram36_run : box22706_4_gram32_right.bind (run row22706Orientation.signs 1 0x5042) = box22706_4_gram36_run0 :=
  box22706_4_gram36_run0_eq

def box22706_4_gram36 : Tree 12 := .close 1 0x5042
private theorem box22706_4_gram36_checked : box22706_4_gram36.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box22706_4_gram36_run (by decide +kernel)

def box22706_4_gram32 : Tree 12 := .split 1 0x5310 4 5 (182742926806589) box22706_4_gram33 box22706_4_gram36
private theorem box22706_4_gram32_checked : box22706_4_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box22706_4_gram32_run box22706_4_gram32_left_eq box22706_4_gram32_right_eq box22706_4_gram33_checked box22706_4_gram36_checked

def box22706_4_gram30 : Tree 12 := .split 2 0xa3414375 0 5 (162551577998148) box22706_4_gram31 box22706_4_gram32
private theorem box22706_4_gram30_checked : box22706_4_gram30.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box22706_4_gram30_run box22706_4_gram30_left_eq box22706_4_gram30_right_eq box22706_4_gram31_checked box22706_4_gram32_checked

def box22706_4_gram16 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 4 5 (159850790940001) box22706_4_gram17 box22706_4_gram30
theorem box22706_4_gram16_checked : box22706_4_gram16.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_4_gram16_run box22706_4_gram16_left_eq box22706_4_gram16_right_eq box22706_4_gram17_checked box22706_4_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

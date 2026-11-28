module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box02.Bounds

/-! # Gram checks for row 22706 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram0_right.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22706_2_gram16_run0 : Option (Grid 12) := box22706_2_gram16_run0Rows.map Grid.ofRows
private theorem box22706_2_gram16_run0_eq : (box22706_2_gram0_right.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box22706_2_gram16_run0 := by decide +kernel

private theorem box22706_2_gram16_run : box22706_2_gram0_right.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box22706_2_gram16_run0 :=
  box22706_2_gram16_run0_eq

private def box22706_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram16_run0 0 0 4 5 (158793572483719) false).map Grid.toRows)
private def box22706_2_gram16_left : Option (Grid 12) := box22706_2_gram16_leftRows.map Grid.ofRows
private theorem box22706_2_gram16_left_eq : splitChild? row22706Orientation.signs box22706_2_gram16_run0 0 0 4 5 (158793572483719) false = box22706_2_gram16_left := by decide +kernel

private def box22706_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram16_run0 0 0 4 5 (158793572483719) true).map Grid.toRows)
private def box22706_2_gram16_right : Option (Grid 12) := box22706_2_gram16_rightRows.map Grid.ofRows
private theorem box22706_2_gram16_right_eq : splitChild? row22706Orientation.signs box22706_2_gram16_run0 0 0 4 5 (158793572483719) true = box22706_2_gram16_right := by decide +kernel

private def box22706_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram16_left.bind (run row22706Orientation.signs 2 0xa341a154))).map Grid.toRows)
private def box22706_2_gram17_run0 : Option (Grid 12) := box22706_2_gram17_run0Rows.map Grid.ofRows
private theorem box22706_2_gram17_run0_eq : (box22706_2_gram16_left.bind (run row22706Orientation.signs 2 0xa341a154)) = box22706_2_gram17_run0 := by decide +kernel

private theorem box22706_2_gram17_run : box22706_2_gram16_left.bind (run row22706Orientation.signs 2 0xa341a154) = box22706_2_gram17_run0 :=
  box22706_2_gram17_run0_eq

private def box22706_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram17_run0 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box22706_2_gram17_left : Option (Grid 12) := box22706_2_gram17_leftRows.map Grid.ofRows
private theorem box22706_2_gram17_left_eq : splitChild? row22706Orientation.signs box22706_2_gram17_run0 0 0 0 5 (161737369898638) false = box22706_2_gram17_left := by decide +kernel

private def box22706_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram17_run0 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box22706_2_gram17_right : Option (Grid 12) := box22706_2_gram17_rightRows.map Grid.ofRows
private theorem box22706_2_gram17_right_eq : splitChild? row22706Orientation.signs box22706_2_gram17_run0 0 0 0 5 (161737369898638) true = box22706_2_gram17_right := by decide +kernel

private def box22706_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram17_left.bind (run row22706Orientation.signs 32 0xa0b6b096b9a5b583b083b963b3a2b0626352a940a64095406540853053203210b2a6a395a095a253502195602150a940a6402130532053103210a395a095a0544051a32150216490956021509540a2402130531032106052405150219560215021303210a054a05180514051502121506540))).map Grid.toRows)
private def box22706_2_gram18_run0 : Option (Grid 12) := box22706_2_gram18_run0Rows.map Grid.ofRows
private theorem box22706_2_gram18_run0_eq : (box22706_2_gram17_left.bind (run row22706Orientation.signs 32 0xa0b6b096b9a5b583b083b963b3a2b0626352a940a64095406540853053203210b2a6a395a095a253502195602150a940a6402130532053103210a395a095a0544051a32150216490956021509540a2402130531032106052405150219560215021303210a054a05180514051502121506540)) = box22706_2_gram18_run0 := by decide +kernel

private def box22706_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram18_run0.bind (run row22706Orientation.signs 25 0xa0b6b096b9a5b583b083b963b3a2b0626352a940a64095406540853053203210b2a6a395a095a253502195602150a940a640))).map Grid.toRows)
private def box22706_2_gram18_run32 : Option (Grid 12) := box22706_2_gram18_run32Rows.map Grid.ofRows
private theorem box22706_2_gram18_run32_eq : (box22706_2_gram18_run0.bind (run row22706Orientation.signs 25 0xa0b6b096b9a5b583b083b963b3a2b0626352a940a64095406540853053203210b2a6a395a095a253502195602150a940a640)) = box22706_2_gram18_run32 := by decide +kernel

private theorem box22706_2_gram18_run : box22706_2_gram17_left.bind (run row22706Orientation.signs 57 0xa0b6b096b9a5b583b083b963b3a2b0626352a940a64095406540853053203210b2a6a395a095a253502195602150a940a6402130532053103210a395a095a0544051a32150216490956021509540a2402130531032106052405150219560215021303210a054a05180514051502121506540) = box22706_2_gram18_run32 :=
  run_from_eq row22706Orientation.signs 32 25 0xa0b6b096b9a5b583b083b963b3a2b0626352a940a64095406540853053203210b2a6a395a095a253502195602150a940a6402130532053103210a395a095a0544051a32150216490956021509540a2402130531032106052405150219560215021303210a054a05180514051502121506540 box22706_2_gram18_run0_eq (box22706_2_gram18_run32_eq)

def box22706_2_gram18 : Tree 12 := .close 57 0xa0b6b096b9a5b583b083b963b3a2b0626352a940a64095406540853053203210b2a6a395a095a253502195602150a940a6402130532053103210a395a095a0544051a32150216490956021509540a2402130531032106052405150219560215021303210a054a05180514051502121506540
private theorem box22706_2_gram18_checked : box22706_2_gram18.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box22706_2_gram18_run (by decide +kernel)

private def box22706_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram17_right.bind (run row22706Orientation.signs 3 0x6490a0514051))).map Grid.toRows)
private def box22706_2_gram19_run0 : Option (Grid 12) := box22706_2_gram19_run0Rows.map Grid.ofRows
private theorem box22706_2_gram19_run0_eq : (box22706_2_gram17_right.bind (run row22706Orientation.signs 3 0x6490a0514051)) = box22706_2_gram19_run0 := by decide +kernel

private theorem box22706_2_gram19_run : box22706_2_gram17_right.bind (run row22706Orientation.signs 3 0x6490a0514051) = box22706_2_gram19_run0 :=
  box22706_2_gram19_run0_eq

private def box22706_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram19_run0 0 0 4 5 (135742263295922) false).map Grid.toRows)
private def box22706_2_gram19_left : Option (Grid 12) := box22706_2_gram19_leftRows.map Grid.ofRows
private theorem box22706_2_gram19_left_eq : splitChild? row22706Orientation.signs box22706_2_gram19_run0 0 0 4 5 (135742263295922) false = box22706_2_gram19_left := by decide +kernel

private def box22706_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram19_run0 0 0 4 5 (135742263295922) true).map Grid.toRows)
private def box22706_2_gram19_right : Option (Grid 12) := box22706_2_gram19_rightRows.map Grid.ofRows
private theorem box22706_2_gram19_right_eq : splitChild? row22706Orientation.signs box22706_2_gram19_run0 0 0 4 5 (135742263295922) true = box22706_2_gram19_right := by decide +kernel

private def box22706_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram19_left.bind (run row22706Orientation.signs 5 0xa240a154a05440519541))).map Grid.toRows)
private def box22706_2_gram20_run0 : Option (Grid 12) := box22706_2_gram20_run0Rows.map Grid.ofRows
private theorem box22706_2_gram20_run0_eq : (box22706_2_gram19_left.bind (run row22706Orientation.signs 5 0xa240a154a05440519541)) = box22706_2_gram20_run0 := by decide +kernel

private theorem box22706_2_gram20_run : box22706_2_gram19_left.bind (run row22706Orientation.signs 5 0xa240a154a05440519541) = box22706_2_gram20_run0 :=
  box22706_2_gram20_run0_eq

private def box22706_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram20_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box22706_2_gram20_left : Option (Grid 12) := box22706_2_gram20_leftRows.map Grid.ofRows
private theorem box22706_2_gram20_left_eq : splitChild? row22706Orientation.signs box22706_2_gram20_run0 0 0 0 5 (183316780378975) false = box22706_2_gram20_left := by decide +kernel

private def box22706_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram20_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box22706_2_gram20_right : Option (Grid 12) := box22706_2_gram20_rightRows.map Grid.ofRows
private theorem box22706_2_gram20_right_eq : splitChild? row22706Orientation.signs box22706_2_gram20_run0 0 0 0 5 (183316780378975) true = box22706_2_gram20_right := by decide +kernel

private def box22706_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram20_left.bind (run row22706Orientation.signs 32 0x40bab064b083b3a2a321b4a0b46021303210a3b8b2a6b083a253b3a2b062a321a890a64021303210b2a6a3959853a2532153a3216490a940a6409540a24021303210a3956052a0518051405142502150954065405310))).map Grid.toRows)
private def box22706_2_gram21_run0 : Option (Grid 12) := box22706_2_gram21_run0Rows.map Grid.ofRows
private theorem box22706_2_gram21_run0_eq : (box22706_2_gram20_left.bind (run row22706Orientation.signs 32 0x40bab064b083b3a2a321b4a0b46021303210a3b8b2a6b083a253b3a2b062a321a890a64021303210b2a6a3959853a2532153a3216490a940a6409540a24021303210a3956052a0518051405142502150954065405310)) = box22706_2_gram21_run0 := by decide +kernel

private def box22706_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram21_run0.bind (run row22706Orientation.signs 11 0x40bab064b083b3a2a321b4a0b46021303210a3b8b2a6))).map Grid.toRows)
private def box22706_2_gram21_run32 : Option (Grid 12) := box22706_2_gram21_run32Rows.map Grid.ofRows
private theorem box22706_2_gram21_run32_eq : (box22706_2_gram21_run0.bind (run row22706Orientation.signs 11 0x40bab064b083b3a2a321b4a0b46021303210a3b8b2a6)) = box22706_2_gram21_run32 := by decide +kernel

private theorem box22706_2_gram21_run : box22706_2_gram20_left.bind (run row22706Orientation.signs 43 0x40bab064b083b3a2a321b4a0b46021303210a3b8b2a6b083a253b3a2b062a321a890a64021303210b2a6a3959853a2532153a3216490a940a6409540a24021303210a3956052a0518051405142502150954065405310) = box22706_2_gram21_run32 :=
  run_from_eq row22706Orientation.signs 32 11 0x40bab064b083b3a2a321b4a0b46021303210a3b8b2a6b083a253b3a2b062a321a890a64021303210b2a6a3959853a2532153a3216490a940a6409540a24021303210a3956052a0518051405142502150954065405310 box22706_2_gram21_run0_eq (box22706_2_gram21_run32_eq)

def box22706_2_gram21 : Tree 12 := .close 43 0x40bab064b083b3a2a321b4a0b46021303210a3b8b2a6b083a253b3a2b062a321a890a64021303210b2a6a3959853a2532153a3216490a940a6409540a24021303210a3956052a0518051405142502150954065405310
private theorem box22706_2_gram21_checked : box22706_2_gram21.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box22706_2_gram21_run (by decide +kernel)

private def box22706_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram20_right.bind (run row22706Orientation.signs 30 0xb083b3a2803282713210b2a6a2532153b062a940a6403210b2a6a395a095a2539541a6409540a39521539143a3514351a0514051a321215095405310))).map Grid.toRows)
private def box22706_2_gram22_run0 : Option (Grid 12) := box22706_2_gram22_run0Rows.map Grid.ofRows
private theorem box22706_2_gram22_run0_eq : (box22706_2_gram20_right.bind (run row22706Orientation.signs 30 0xb083b3a2803282713210b2a6a2532153b062a940a6403210b2a6a395a095a2539541a6409540a39521539143a3514351a0514051a321215095405310)) = box22706_2_gram22_run0 := by decide +kernel

private theorem box22706_2_gram22_run : box22706_2_gram20_right.bind (run row22706Orientation.signs 30 0xb083b3a2803282713210b2a6a2532153b062a940a6403210b2a6a395a095a2539541a6409540a39521539143a3514351a0514051a321215095405310) = box22706_2_gram22_run0 :=
  box22706_2_gram22_run0_eq

private def box22706_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram22_run0 0 0 4 5 (124216608702024) false).map Grid.toRows)
private def box22706_2_gram22_left : Option (Grid 12) := box22706_2_gram22_leftRows.map Grid.ofRows
private theorem box22706_2_gram22_left_eq : splitChild? row22706Orientation.signs box22706_2_gram22_run0 0 0 4 5 (124216608702024) false = box22706_2_gram22_left := by decide +kernel

private def box22706_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram22_run0 0 0 4 5 (124216608702024) true).map Grid.toRows)
private def box22706_2_gram22_right : Option (Grid 12) := box22706_2_gram22_rightRows.map Grid.ofRows
private theorem box22706_2_gram22_right_eq : splitChild? row22706Orientation.signs box22706_2_gram22_run0 0 0 4 5 (124216608702024) true = box22706_2_gram22_right := by decide +kernel

private def box22706_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram22_left.bind (run row22706Orientation.signs 32 0xb472b462b781b281b13042b7b1a4b264b064b781b4a0b1a0b460b7a8b083b043b3a2b1a28072a8718271a821b2a671a470a4a754a253a751a351a051a640b1a4a154a05442534051))).map Grid.toRows)
private def box22706_2_gram23_run0 : Option (Grid 12) := box22706_2_gram23_run0Rows.map Grid.ofRows
private theorem box22706_2_gram23_run0_eq : (box22706_2_gram22_left.bind (run row22706Orientation.signs 32 0xb472b462b781b281b13042b7b1a4b264b064b781b4a0b1a0b460b7a8b083b043b3a2b1a28072a8718271a821b2a671a470a4a754a253a751a351a051a640b1a4a154a05442534051)) = box22706_2_gram23_run0 := by decide +kernel

private def box22706_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram23_run0.bind (run row22706Orientation.signs 4 0xb472b462b781b281))).map Grid.toRows)
private def box22706_2_gram23_run32 : Option (Grid 12) := box22706_2_gram23_run32Rows.map Grid.ofRows
private theorem box22706_2_gram23_run32_eq : (box22706_2_gram23_run0.bind (run row22706Orientation.signs 4 0xb472b462b781b281)) = box22706_2_gram23_run32 := by decide +kernel

private theorem box22706_2_gram23_run : box22706_2_gram22_left.bind (run row22706Orientation.signs 36 0xb472b462b781b281b13042b7b1a4b264b064b781b4a0b1a0b460b7a8b083b043b3a2b1a28072a8718271a821b2a671a470a4a754a253a751a351a051a640b1a4a154a05442534051) = box22706_2_gram23_run32 :=
  run_from_eq row22706Orientation.signs 32 4 0xb472b462b781b281b13042b7b1a4b264b064b781b4a0b1a0b460b7a8b083b043b3a2b1a28072a8718271a821b2a671a470a4a754a253a751a351a051a640b1a4a154a05442534051 box22706_2_gram23_run0_eq (box22706_2_gram23_run32_eq)

def box22706_2_gram23 : Tree 12 := .close 36 0xb472b462b781b281b13042b7b1a4b264b064b781b4a0b1a0b460b7a8b083b043b3a2b1a28072a8718271a821b2a671a470a4a754a253a751a351a051a640b1a4a154a05442534051
private theorem box22706_2_gram23_checked : box22706_2_gram23.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box22706_2_gram23_run (by decide +kernel)

private def box22706_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram22_right.bind (run row22706Orientation.signs 32 0x40b6b083b4a0b34080bab064b083b043b3a2b4a0b4a980a9b2a6b0839853a253b043b3a2a351a0519541a821b9a0a940a640324080a9a395a095a154a0549853425391434351405195419540))).map Grid.toRows)
private def box22706_2_gram24_run0 : Option (Grid 12) := box22706_2_gram24_run0Rows.map Grid.ofRows
private theorem box22706_2_gram24_run0_eq : (box22706_2_gram22_right.bind (run row22706Orientation.signs 32 0x40b6b083b4a0b34080bab064b083b043b3a2b4a0b4a980a9b2a6b0839853a253b043b3a2a351a0519541a821b9a0a940a640324080a9a395a095a154a0549853425391434351405195419540)) = box22706_2_gram24_run0 := by decide +kernel

private def box22706_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram24_run0.bind (run row22706Orientation.signs 6 0x40b6b083b4a0b34080bab064))).map Grid.toRows)
private def box22706_2_gram24_run32 : Option (Grid 12) := box22706_2_gram24_run32Rows.map Grid.ofRows
private theorem box22706_2_gram24_run32_eq : (box22706_2_gram24_run0.bind (run row22706Orientation.signs 6 0x40b6b083b4a0b34080bab064)) = box22706_2_gram24_run32 := by decide +kernel

private theorem box22706_2_gram24_run : box22706_2_gram22_right.bind (run row22706Orientation.signs 38 0x40b6b083b4a0b34080bab064b083b043b3a2b4a0b4a980a9b2a6b0839853a253b043b3a2a351a0519541a821b9a0a940a640324080a9a395a095a154a0549853425391434351405195419540) = box22706_2_gram24_run32 :=
  run_from_eq row22706Orientation.signs 32 6 0x40b6b083b4a0b34080bab064b083b043b3a2b4a0b4a980a9b2a6b0839853a253b043b3a2a351a0519541a821b9a0a940a640324080a9a395a095a154a0549853425391434351405195419540 box22706_2_gram24_run0_eq (box22706_2_gram24_run32_eq)

def box22706_2_gram24 : Tree 12 := .close 38 0x40b6b083b4a0b34080bab064b083b043b3a2b4a0b4a980a9b2a6b0839853a253b043b3a2a351a0519541a821b9a0a940a640324080a9a395a095a154a0549853425391434351405195419540
private theorem box22706_2_gram24_checked : box22706_2_gram24.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box22706_2_gram24_run (by decide +kernel)

def box22706_2_gram22 : Tree 12 := .split 30 0xb083b3a2803282713210b2a6a2532153b062a940a6403210b2a6a395a095a2539541a6409540a39521539143a3514351a0514051a321215095405310 4 5 (124216608702024) box22706_2_gram23 box22706_2_gram24
private theorem box22706_2_gram22_checked : box22706_2_gram22.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box22706_2_gram22_run box22706_2_gram22_left_eq box22706_2_gram22_right_eq box22706_2_gram23_checked box22706_2_gram24_checked

def box22706_2_gram20 : Tree 12 := .split 5 0xa240a154a05440519541 0 5 (183316780378975) box22706_2_gram21 box22706_2_gram22
private theorem box22706_2_gram20_checked : box22706_2_gram20.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box22706_2_gram20_run box22706_2_gram20_left_eq box22706_2_gram20_right_eq box22706_2_gram21_checked box22706_2_gram22_checked

private def box22706_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram19_right.bind (run row22706Orientation.signs 7 0x9541a24091404375a154a0544051))).map Grid.toRows)
private def box22706_2_gram25_run0 : Option (Grid 12) := box22706_2_gram25_run0Rows.map Grid.ofRows
private theorem box22706_2_gram25_run0_eq : (box22706_2_gram19_right.bind (run row22706Orientation.signs 7 0x9541a24091404375a154a0544051)) = box22706_2_gram25_run0 := by decide +kernel

private theorem box22706_2_gram25_run : box22706_2_gram19_right.bind (run row22706Orientation.signs 7 0x9541a24091404375a154a0544051) = box22706_2_gram25_run0 :=
  box22706_2_gram25_run0_eq

private def box22706_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram25_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box22706_2_gram25_left : Option (Grid 12) := box22706_2_gram25_leftRows.map Grid.ofRows
private theorem box22706_2_gram25_left_eq : splitChild? row22706Orientation.signs box22706_2_gram25_run0 0 0 0 5 (183316780378975) false = box22706_2_gram25_left := by decide +kernel

private def box22706_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram25_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box22706_2_gram25_right : Option (Grid 12) := box22706_2_gram25_rightRows.map Grid.ofRows
private theorem box22706_2_gram25_right_eq : splitChild? row22706Orientation.signs box22706_2_gram25_run0 0 0 0 5 (183316780378975) true = box22706_2_gram25_right := by decide +kernel

private def box22706_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram25_left.bind (run row22706Orientation.signs 32 0xb4a0b460a098a8b6b0839853b3a2a32186902130321086ba85a980a9a8b6b2a6a2532153a321a8908690a940a6402130321086ba80a9a895a395a0959853215395416490a940a6409540a095a05491436052435140518531954065405310))).map Grid.toRows)
private def box22706_2_gram26_run0 : Option (Grid 12) := box22706_2_gram26_run0Rows.map Grid.ofRows
private theorem box22706_2_gram26_run0_eq : (box22706_2_gram25_left.bind (run row22706Orientation.signs 32 0xb4a0b460a098a8b6b0839853b3a2a32186902130321086ba85a980a9a8b6b2a6a2532153a321a8908690a940a6402130321086ba80a9a895a395a0959853215395416490a940a6409540a095a05491436052435140518531954065405310)) = box22706_2_gram26_run0 := by decide +kernel

private def box22706_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram26_run0.bind (run row22706Orientation.signs 15 0xb4a0b460a098a8b6b0839853b3a2a32186902130321086ba85a980a9a8b6))).map Grid.toRows)
private def box22706_2_gram26_run32 : Option (Grid 12) := box22706_2_gram26_run32Rows.map Grid.ofRows
private theorem box22706_2_gram26_run32_eq : (box22706_2_gram26_run0.bind (run row22706Orientation.signs 15 0xb4a0b460a098a8b6b0839853b3a2a32186902130321086ba85a980a9a8b6)) = box22706_2_gram26_run32 := by decide +kernel

private theorem box22706_2_gram26_run : box22706_2_gram25_left.bind (run row22706Orientation.signs 47 0xb4a0b460a098a8b6b0839853b3a2a32186902130321086ba85a980a9a8b6b2a6a2532153a321a8908690a940a6402130321086ba80a9a895a395a0959853215395416490a940a6409540a095a05491436052435140518531954065405310) = box22706_2_gram26_run32 :=
  run_from_eq row22706Orientation.signs 32 15 0xb4a0b460a098a8b6b0839853b3a2a32186902130321086ba85a980a9a8b6b2a6a2532153a321a8908690a940a6402130321086ba80a9a895a395a0959853215395416490a940a6409540a095a05491436052435140518531954065405310 box22706_2_gram26_run0_eq (box22706_2_gram26_run32_eq)

def box22706_2_gram26 : Tree 12 := .close 47 0xb4a0b460a098a8b6b0839853b3a2a32186902130321086ba85a980a9a8b6b2a6a2532153a321a8908690a940a6402130321086ba80a9a895a395a0959853215395416490a940a6409540a095a05491436052435140518531954065405310
private theorem box22706_2_gram26_checked : box22706_2_gram26.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box22706_2_gram26_run (by decide +kernel)

private def box22706_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram25_right.bind (run row22706Orientation.signs 32 0x54bab583b46085a9b0839853b3a2324085a980a9a3b8b2a6a895a0959853a253a940a64085a9a3b8a895a09598534253b3a295416490a940324085a9b2a6a895a395a095a3549853a25342539143904395414390a940a6403210a395a095a354954391439043435195419150215095405310))).map Grid.toRows)
private def box22706_2_gram27_run0 : Option (Grid 12) := box22706_2_gram27_run0Rows.map Grid.ofRows
private theorem box22706_2_gram27_run0_eq : (box22706_2_gram25_right.bind (run row22706Orientation.signs 32 0x54bab583b46085a9b0839853b3a2324085a980a9a3b8b2a6a895a0959853a253a940a64085a9a3b8a895a09598534253b3a295416490a940324085a9b2a6a895a395a095a3549853a25342539143904395414390a940a6403210a395a095a354954391439043435195419150215095405310)) = box22706_2_gram27_run0 := by decide +kernel

private def box22706_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram27_run0.bind (run row22706Orientation.signs 25 0x54bab583b46085a9b0839853b3a2324085a980a9a3b8b2a6a895a0959853a253a940a64085a9a3b8a895a09598534253b3a2))).map Grid.toRows)
private def box22706_2_gram27_run32 : Option (Grid 12) := box22706_2_gram27_run32Rows.map Grid.ofRows
private theorem box22706_2_gram27_run32_eq : (box22706_2_gram27_run0.bind (run row22706Orientation.signs 25 0x54bab583b46085a9b0839853b3a2324085a980a9a3b8b2a6a895a0959853a253a940a64085a9a3b8a895a09598534253b3a2)) = box22706_2_gram27_run32 := by decide +kernel

private theorem box22706_2_gram27_run : box22706_2_gram25_right.bind (run row22706Orientation.signs 57 0x54bab583b46085a9b0839853b3a2324085a980a9a3b8b2a6a895a0959853a253a940a64085a9a3b8a895a09598534253b3a295416490a940324085a9b2a6a895a395a095a3549853a25342539143904395414390a940a6403210a395a095a354954391439043435195419150215095405310) = box22706_2_gram27_run32 :=
  run_from_eq row22706Orientation.signs 32 25 0x54bab583b46085a9b0839853b3a2324085a980a9a3b8b2a6a895a0959853a253a940a64085a9a3b8a895a09598534253b3a295416490a940324085a9b2a6a895a395a095a3549853a25342539143904395414390a940a6403210a395a095a354954391439043435195419150215095405310 box22706_2_gram27_run0_eq (box22706_2_gram27_run32_eq)

def box22706_2_gram27 : Tree 12 := .close 57 0x54bab583b46085a9b0839853b3a2324085a980a9a3b8b2a6a895a0959853a253a940a64085a9a3b8a895a09598534253b3a295416490a940324085a9b2a6a895a395a095a3549853a25342539143904395414390a940a6403210a395a095a354954391439043435195419150215095405310
private theorem box22706_2_gram27_checked : box22706_2_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box22706_2_gram27_run (by decide +kernel)

def box22706_2_gram25 : Tree 12 := .split 7 0x9541a24091404375a154a0544051 0 5 (183316780378975) box22706_2_gram26 box22706_2_gram27
private theorem box22706_2_gram25_checked : box22706_2_gram25.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box22706_2_gram25_run box22706_2_gram25_left_eq box22706_2_gram25_right_eq box22706_2_gram26_checked box22706_2_gram27_checked

def box22706_2_gram19 : Tree 12 := .split 3 0x6490a0514051 4 5 (135742263295922) box22706_2_gram20 box22706_2_gram25
private theorem box22706_2_gram19_checked : box22706_2_gram19.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box22706_2_gram19_run box22706_2_gram19_left_eq box22706_2_gram19_right_eq box22706_2_gram20_checked box22706_2_gram25_checked

def box22706_2_gram17 : Tree 12 := .split 2 0xa341a154 0 5 (161737369898638) box22706_2_gram18 box22706_2_gram19
private theorem box22706_2_gram17_checked : box22706_2_gram17.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box22706_2_gram17_run box22706_2_gram17_left_eq box22706_2_gram17_right_eq box22706_2_gram18_checked box22706_2_gram19_checked

private def box22706_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram16_right.bind (run row22706Orientation.signs 2 0x4375a154))).map Grid.toRows)
private def box22706_2_gram28_run0 : Option (Grid 12) := box22706_2_gram28_run0Rows.map Grid.ofRows
private theorem box22706_2_gram28_run0_eq : (box22706_2_gram16_right.bind (run row22706Orientation.signs 2 0x4375a154)) = box22706_2_gram28_run0 := by decide +kernel

private theorem box22706_2_gram28_run : box22706_2_gram16_right.bind (run row22706Orientation.signs 2 0x4375a154) = box22706_2_gram28_run0 :=
  box22706_2_gram28_run0_eq

private def box22706_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram28_run0 0 0 0 5 (161737369898638) false).map Grid.toRows)
private def box22706_2_gram28_left : Option (Grid 12) := box22706_2_gram28_leftRows.map Grid.ofRows
private theorem box22706_2_gram28_left_eq : splitChild? row22706Orientation.signs box22706_2_gram28_run0 0 0 0 5 (161737369898638) false = box22706_2_gram28_left := by decide +kernel

private def box22706_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram28_run0 0 0 0 5 (161737369898638) true).map Grid.toRows)
private def box22706_2_gram28_right : Option (Grid 12) := box22706_2_gram28_rightRows.map Grid.ofRows
private theorem box22706_2_gram28_right_eq : splitChild? row22706Orientation.signs box22706_2_gram28_run0 0 0 0 5 (161737369898638) true = box22706_2_gram28_right := by decide +kernel

private def box22706_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram28_left.bind (run row22706Orientation.signs 32 0xb064b083b4a2b3a2a382a3526042a281a25142518231a32164a0a3902150213053203210a6b8b4a8a198a098a8b6b2a6a8958674a154985391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a240924084302130532053103210a0958475a0549853425380536052405195415021649043902150954065408530213054205310321091436052405143215021649043902150984065402130542032108475425360424251a05180514051502121505310))).map Grid.toRows)
private def box22706_2_gram29_run0 : Option (Grid 12) := box22706_2_gram29_run0Rows.map Grid.ofRows
private theorem box22706_2_gram29_run0_eq : (box22706_2_gram28_left.bind (run row22706Orientation.signs 32 0xb064b083b4a2b3a2a382a3526042a281a25142518231a32164a0a3902150213053203210a6b8b4a8a198a098a8b6b2a6a8958674a154985391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a240924084302130532053103210a0958475a0549853425380536052405195415021649043902150954065408530213054205310321091436052405143215021649043902150984065402130542032108475425360424251a05180514051502121505310)) = box22706_2_gram29_run0 := by decide +kernel

private def box22706_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram29_run0.bind (run row22706Orientation.signs 32 0xb064b083b4a2b3a2a382a3526042a281a25142518231a32164a0a3902150213053203210a6b8b4a8a198a098a8b6b2a6a8958674a154985391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a240924084302130532053103210a0958475a05498534253805360524051954150216490))).map Grid.toRows)
private def box22706_2_gram29_run32 : Option (Grid 12) := box22706_2_gram29_run32Rows.map Grid.ofRows
private theorem box22706_2_gram29_run32_eq : (box22706_2_gram29_run0.bind (run row22706Orientation.signs 32 0xb064b083b4a2b3a2a382a3526042a281a25142518231a32164a0a3902150213053203210a6b8b4a8a198a098a8b6b2a6a8958674a154985391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a240924084302130532053103210a0958475a05498534253805360524051954150216490)) = box22706_2_gram29_run32 := by decide +kernel

private def box22706_2_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram29_run32.bind (run row22706Orientation.signs 32 0xb064b083b4a2b3a2a382a3526042a281a25142518231a32164a0a3902150213053203210a6b8b4a8a198a098a8b6b2a6a8958674a1549853914376429532853254328132))).map Grid.toRows)
private def box22706_2_gram29_run64 : Option (Grid 12) := box22706_2_gram29_run64Rows.map Grid.ofRows
private theorem box22706_2_gram29_run64_eq : (box22706_2_gram29_run32.bind (run row22706Orientation.signs 32 0xb064b083b4a2b3a2a382a3526042a281a25142518231a32164a0a3902150213053203210a6b8b4a8a198a098a8b6b2a6a8958674a1549853914376429532853254328132)) = box22706_2_gram29_run64 := by decide +kernel

private def box22706_2_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram29_run64.bind (run row22706Orientation.signs 2 0xb064b083))).map Grid.toRows)
private def box22706_2_gram29_run96 : Option (Grid 12) := box22706_2_gram29_run96Rows.map Grid.ofRows
private theorem box22706_2_gram29_run96_eq : (box22706_2_gram29_run64.bind (run row22706Orientation.signs 2 0xb064b083)) = box22706_2_gram29_run96 := by decide +kernel

private theorem box22706_2_gram29_run : box22706_2_gram28_left.bind (run row22706Orientation.signs 98 0xb064b083b4a2b3a2a382a3526042a281a25142518231a32164a0a3902150213053203210a6b8b4a8a198a098a8b6b2a6a8958674a154985391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a240924084302130532053103210a0958475a0549853425380536052405195415021649043902150954065408530213054205310321091436052405143215021649043902150984065402130542032108475425360424251a05180514051502121505310) = box22706_2_gram29_run96 :=
  run_from_eq row22706Orientation.signs 32 66 0xb064b083b4a2b3a2a382a3526042a281a25142518231a32164a0a3902150213053203210a6b8b4a8a198a098a8b6b2a6a8958674a154985391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a240924084302130532053103210a0958475a0549853425380536052405195415021649043902150954065408530213054205310321091436052405143215021649043902150984065402130542032108475425360424251a05180514051502121505310 box22706_2_gram29_run0_eq (run_from_eq row22706Orientation.signs 32 34 0xb064b083b4a2b3a2a382a3526042a281a25142518231a32164a0a3902150213053203210a6b8b4a8a198a098a8b6b2a6a8958674a154985391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a240924084302130532053103210a0958475a05498534253805360524051954150216490 box22706_2_gram29_run32_eq (run_from_eq row22706Orientation.signs 32 2 0xb064b083b4a2b3a2a382a3526042a281a25142518231a32164a0a3902150213053203210a6b8b4a8a198a098a8b6b2a6a8958674a1549853914376429532853254328132 box22706_2_gram29_run64_eq (box22706_2_gram29_run96_eq)))

def box22706_2_gram29 : Tree 12 := .close 98 0xb064b083b4a2b3a2a382a3526042a281a25142518231a32164a0a3902150213053203210a6b8b4a8a198a098a8b6b2a6a8958674a154985391437642953285325432813282714251853192318231432150218690649043902150a940a6409540a240924084302130532053103210a0958475a0549853425380536052405195415021649043902150954065408530213054205310321091436052405143215021649043902150984065402130542032108475425360424251a05180514051502121505310
private theorem box22706_2_gram29_checked : box22706_2_gram29.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box22706_2_gram29_run (by decide +kernel)

private def box22706_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram28_right.bind (run row22706Orientation.signs 2 0xa3415310))).map Grid.toRows)
private def box22706_2_gram30_run0 : Option (Grid 12) := box22706_2_gram30_run0Rows.map Grid.ofRows
private theorem box22706_2_gram30_run0_eq : (box22706_2_gram28_right.bind (run row22706Orientation.signs 2 0xa3415310)) = box22706_2_gram30_run0 := by decide +kernel

private theorem box22706_2_gram30_run : box22706_2_gram28_right.bind (run row22706Orientation.signs 2 0xa3415310) = box22706_2_gram30_run0 :=
  box22706_2_gram30_run0_eq

private def box22706_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram30_run0 0 0 4 5 (181844881671515) false).map Grid.toRows)
private def box22706_2_gram30_left : Option (Grid 12) := box22706_2_gram30_leftRows.map Grid.ofRows
private theorem box22706_2_gram30_left_eq : splitChild? row22706Orientation.signs box22706_2_gram30_run0 0 0 4 5 (181844881671515) false = box22706_2_gram30_left := by decide +kernel

private def box22706_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram30_run0 0 0 4 5 (181844881671515) true).map Grid.toRows)
private def box22706_2_gram30_right : Option (Grid 12) := box22706_2_gram30_rightRows.map Grid.ofRows
private theorem box22706_2_gram30_right_eq : splitChild? row22706Orientation.signs box22706_2_gram30_run0 0 0 4 5 (181844881671515) true = box22706_2_gram30_right := by decide +kernel

private def box22706_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram30_left.bind (run row22706Orientation.signs 10 0x9754425395416490324060424253914343514051))).map Grid.toRows)
private def box22706_2_gram31_run0 : Option (Grid 12) := box22706_2_gram31_run0Rows.map Grid.ofRows
private theorem box22706_2_gram31_run0_eq : (box22706_2_gram30_left.bind (run row22706Orientation.signs 10 0x9754425395416490324060424253914343514051)) = box22706_2_gram31_run0 := by decide +kernel

private theorem box22706_2_gram31_run : box22706_2_gram30_left.bind (run row22706Orientation.signs 10 0x9754425395416490324060424253914343514051) = box22706_2_gram31_run0 :=
  box22706_2_gram31_run0_eq

private def box22706_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram31_run0 0 0 0 5 (183316780378975) false).map Grid.toRows)
private def box22706_2_gram31_left : Option (Grid 12) := box22706_2_gram31_leftRows.map Grid.ofRows
private theorem box22706_2_gram31_left_eq : splitChild? row22706Orientation.signs box22706_2_gram31_run0 0 0 0 5 (183316780378975) false = box22706_2_gram31_left := by decide +kernel

private def box22706_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_2_gram31_run0 0 0 0 5 (183316780378975) true).map Grid.toRows)
private def box22706_2_gram31_right : Option (Grid 12) := box22706_2_gram31_rightRows.map Grid.ofRows
private theorem box22706_2_gram31_right_eq : splitChild? row22706Orientation.signs box22706_2_gram31_run0 0 0 0 5 (183316780378975) true = box22706_2_gram31_right := by decide +kernel

private def box22706_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram31_left.bind (run row22706Orientation.signs 32 0xa8b6a89586909860a940a64086ba85a980a9a6b8a098a8b6a895a095985380536042954186906490a940a64086ba85a980a9a895a09598534253914360428571954164904390a940a6403240a0957194a05497534253954391436042753273514351a051405185315310))).map Grid.toRows)
private def box22706_2_gram32_run0 : Option (Grid 12) := box22706_2_gram32_run0Rows.map Grid.ofRows
private theorem box22706_2_gram32_run0_eq : (box22706_2_gram31_left.bind (run row22706Orientation.signs 32 0xa8b6a89586909860a940a64086ba85a980a9a6b8a098a8b6a895a095985380536042954186906490a940a64086ba85a980a9a895a09598534253914360428571954164904390a940a6403240a0957194a05497534253954391436042753273514351a051405185315310)) = box22706_2_gram32_run0 := by decide +kernel

private def box22706_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram32_run0.bind (run row22706Orientation.signs 21 0xa8b6a89586909860a940a64086ba85a980a9a6b8a098a8b6a895a095985380536042954186906490a940))).map Grid.toRows)
private def box22706_2_gram32_run32 : Option (Grid 12) := box22706_2_gram32_run32Rows.map Grid.ofRows
private theorem box22706_2_gram32_run32_eq : (box22706_2_gram32_run0.bind (run row22706Orientation.signs 21 0xa8b6a89586909860a940a64086ba85a980a9a6b8a098a8b6a895a095985380536042954186906490a940)) = box22706_2_gram32_run32 := by decide +kernel

private theorem box22706_2_gram32_run : box22706_2_gram31_left.bind (run row22706Orientation.signs 53 0xa8b6a89586909860a940a64086ba85a980a9a6b8a098a8b6a895a095985380536042954186906490a940a64086ba85a980a9a895a09598534253914360428571954164904390a940a6403240a0957194a05497534253954391436042753273514351a051405185315310) = box22706_2_gram32_run32 :=
  run_from_eq row22706Orientation.signs 32 21 0xa8b6a89586909860a940a64086ba85a980a9a6b8a098a8b6a895a095985380536042954186906490a940a64086ba85a980a9a895a09598534253914360428571954164904390a940a6403240a0957194a05497534253954391436042753273514351a051405185315310 box22706_2_gram32_run0_eq (box22706_2_gram32_run32_eq)

def box22706_2_gram32 : Tree 12 := .close 53 0xa8b6a89586909860a940a64086ba85a980a9a6b8a098a8b6a895a095985380536042954186906490a940a64086ba85a980a9a895a09598534253914360428571954164904390a940a6403240a0957194a05497534253954391436042753273514351a051405185315310
private theorem box22706_2_gram32_checked : box22706_2_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box22706_2_gram32_run (by decide +kernel)

private def box22706_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram31_right.bind (run row22706Orientation.signs 32 0xb0a4a0544093b083b46380535043b3a263526342435153415431403164904390a24032405310431085a9b2a6a895a395a095a354659380939853a25342539543904350436342604243519541534154314031a3904390a6406340a2403240a395a09540934253954391439043435140515310))).map Grid.toRows)
private def box22706_2_gram33_run0 : Option (Grid 12) := box22706_2_gram33_run0Rows.map Grid.ofRows
private theorem box22706_2_gram33_run0_eq : (box22706_2_gram31_right.bind (run row22706Orientation.signs 32 0xb0a4a0544093b083b46380535043b3a263526342435153415431403164904390a24032405310431085a9b2a6a895a395a095a354659380939853a25342539543904350436342604243519541534154314031a3904390a6406340a2403240a395a09540934253954391439043435140515310)) = box22706_2_gram33_run0 := by decide +kernel

private def box22706_2_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram33_run0.bind (run row22706Orientation.signs 25 0xb0a4a0544093b083b46380535043b3a263526342435153415431403164904390a24032405310431085a9b2a6a895a395a095))).map Grid.toRows)
private def box22706_2_gram33_run32 : Option (Grid 12) := box22706_2_gram33_run32Rows.map Grid.ofRows
private theorem box22706_2_gram33_run32_eq : (box22706_2_gram33_run0.bind (run row22706Orientation.signs 25 0xb0a4a0544093b083b46380535043b3a263526342435153415431403164904390a24032405310431085a9b2a6a895a395a095)) = box22706_2_gram33_run32 := by decide +kernel

private theorem box22706_2_gram33_run : box22706_2_gram31_right.bind (run row22706Orientation.signs 57 0xb0a4a0544093b083b46380535043b3a263526342435153415431403164904390a24032405310431085a9b2a6a895a395a095a354659380939853a25342539543904350436342604243519541534154314031a3904390a6406340a2403240a395a09540934253954391439043435140515310) = box22706_2_gram33_run32 :=
  run_from_eq row22706Orientation.signs 32 25 0xb0a4a0544093b083b46380535043b3a263526342435153415431403164904390a24032405310431085a9b2a6a895a395a095a354659380939853a25342539543904350436342604243519541534154314031a3904390a6406340a2403240a395a09540934253954391439043435140515310 box22706_2_gram33_run0_eq (box22706_2_gram33_run32_eq)

def box22706_2_gram33 : Tree 12 := .close 57 0xb0a4a0544093b083b46380535043b3a263526342435153415431403164904390a24032405310431085a9b2a6a895a395a095a354659380939853a25342539543904350436342604243519541534154314031a3904390a6406340a2403240a395a09540934253954391439043435140515310
private theorem box22706_2_gram33_checked : box22706_2_gram33.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box22706_2_gram33_run (by decide +kernel)

def box22706_2_gram31 : Tree 12 := .split 10 0x9754425395416490324060424253914343514051 0 5 (183316780378975) box22706_2_gram32 box22706_2_gram33
private theorem box22706_2_gram31_checked : box22706_2_gram31.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box22706_2_gram31_run box22706_2_gram31_left_eq box22706_2_gram31_right_eq box22706_2_gram32_checked box22706_2_gram33_checked

private def box22706_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_2_gram30_right.bind (run row22706Orientation.signs 1 0x5042))).map Grid.toRows)
private def box22706_2_gram34_run0 : Option (Grid 12) := box22706_2_gram34_run0Rows.map Grid.ofRows
private theorem box22706_2_gram34_run0_eq : (box22706_2_gram30_right.bind (run row22706Orientation.signs 1 0x5042)) = box22706_2_gram34_run0 := by decide +kernel

private theorem box22706_2_gram34_run : box22706_2_gram30_right.bind (run row22706Orientation.signs 1 0x5042) = box22706_2_gram34_run0 :=
  box22706_2_gram34_run0_eq

def box22706_2_gram34 : Tree 12 := .close 1 0x5042
private theorem box22706_2_gram34_checked : box22706_2_gram34.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box22706_2_gram34_run (by decide +kernel)

def box22706_2_gram30 : Tree 12 := .split 2 0xa3415310 4 5 (181844881671515) box22706_2_gram31 box22706_2_gram34
private theorem box22706_2_gram30_checked : box22706_2_gram30.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box22706_2_gram30_run box22706_2_gram30_left_eq box22706_2_gram30_right_eq box22706_2_gram31_checked box22706_2_gram34_checked

def box22706_2_gram28 : Tree 12 := .split 2 0x4375a154 0 5 (161737369898638) box22706_2_gram29 box22706_2_gram30
private theorem box22706_2_gram28_checked : box22706_2_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box22706_2_gram28_run box22706_2_gram28_left_eq box22706_2_gram28_right_eq box22706_2_gram29_checked box22706_2_gram30_checked

def box22706_2_gram16 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 4 5 (158793572483719) box22706_2_gram17 box22706_2_gram28
theorem box22706_2_gram16_checked : box22706_2_gram16.checkToFrom row22706Orientation.signs (fun _ => false) box22706_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_2_gram16_run box22706_2_gram16_left_eq box22706_2_gram16_right_eq box22706_2_gram17_checked box22706_2_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

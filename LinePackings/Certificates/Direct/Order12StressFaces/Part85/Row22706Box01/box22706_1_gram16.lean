module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box01.Bounds

/-! # Gram checks for row 22706 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram0_right.bind (run row22706Orientation.signs 16 0x5021213032102153321021303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22706_1_gram16_run0 : Option (Grid 12) := box22706_1_gram16_run0Rows.map Grid.ofRows
private theorem box22706_1_gram16_run0_eq : (box22706_1_gram0_right.bind (run row22706Orientation.signs 16 0x5021213032102153321021303210215321303210215321303210215321303210)) = box22706_1_gram16_run0 := by decide +kernel

private theorem box22706_1_gram16_run : box22706_1_gram0_right.bind (run row22706Orientation.signs 16 0x5021213032102153321021303210215321303210215321303210215321303210) = box22706_1_gram16_run0 :=
  box22706_1_gram16_run0_eq

private def box22706_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram16_run0 0 0 4 5 (158265958901298) false).map Grid.toRows)
private def box22706_1_gram16_left : Option (Grid 12) := box22706_1_gram16_leftRows.map Grid.ofRows
private theorem box22706_1_gram16_left_eq : splitChild? row22706Orientation.signs box22706_1_gram16_run0 0 0 4 5 (158265958901298) false = box22706_1_gram16_left := by decide +kernel

private def box22706_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram16_run0 0 0 4 5 (158265958901298) true).map Grid.toRows)
private def box22706_1_gram16_right : Option (Grid 12) := box22706_1_gram16_rightRows.map Grid.ofRows
private theorem box22706_1_gram16_right_eq : splitChild? row22706Orientation.signs box22706_1_gram16_run0 0 0 4 5 (158265958901298) true = box22706_1_gram16_right := by decide +kernel

private def box22706_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram16_left.bind (run row22706Orientation.signs 2 0xa341a154))).map Grid.toRows)
private def box22706_1_gram17_run0 : Option (Grid 12) := box22706_1_gram17_run0Rows.map Grid.ofRows
private theorem box22706_1_gram17_run0_eq : (box22706_1_gram16_left.bind (run row22706Orientation.signs 2 0xa341a154)) = box22706_1_gram17_run0 := by decide +kernel

private theorem box22706_1_gram17_run : box22706_1_gram16_left.bind (run row22706Orientation.signs 2 0xa341a154) = box22706_1_gram17_run0 :=
  box22706_1_gram17_run0_eq

private def box22706_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram17_run0 0 0 0 5 (161330786046403) false).map Grid.toRows)
private def box22706_1_gram17_left : Option (Grid 12) := box22706_1_gram17_leftRows.map Grid.ofRows
private theorem box22706_1_gram17_left_eq : splitChild? row22706Orientation.signs box22706_1_gram17_run0 0 0 0 5 (161330786046403) false = box22706_1_gram17_left := by decide +kernel

private def box22706_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram17_run0 0 0 0 5 (161330786046403) true).map Grid.toRows)
private def box22706_1_gram17_right : Option (Grid 12) := box22706_1_gram17_rightRows.map Grid.ofRows
private theorem box22706_1_gram17_right_eq : splitChild? row22706Orientation.signs box22706_1_gram17_run0 0 0 0 5 (161330786046403) true = box22706_1_gram17_right := by decide +kernel

private def box22706_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram17_left.bind (run row22706Orientation.signs 32 0xa0b6b096b9a5b583b083b963b3a2b06263528532827185318231a32195602150a940a640954065402130532053103210b2a6a395a095a054a253a32150212150a6402130532053103210a395a095405150216490956021509540a2406052a0514051502195602150654021303210805150212150))).map Grid.toRows)
private def box22706_1_gram18_run0 : Option (Grid 12) := box22706_1_gram18_run0Rows.map Grid.ofRows
private theorem box22706_1_gram18_run0_eq : (box22706_1_gram17_left.bind (run row22706Orientation.signs 32 0xa0b6b096b9a5b583b083b963b3a2b06263528532827185318231a32195602150a940a640954065402130532053103210b2a6a395a095a054a253a32150212150a6402130532053103210a395a095405150216490956021509540a2406052a0514051502195602150654021303210805150212150)) = box22706_1_gram18_run0 := by decide +kernel

private def box22706_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram18_run0.bind (run row22706Orientation.signs 26 0xa0b6b096b9a5b583b083b963b3a2b06263528532827185318231a32195602150a940a640954065402130532053103210b2a6a395))).map Grid.toRows)
private def box22706_1_gram18_run32 : Option (Grid 12) := box22706_1_gram18_run32Rows.map Grid.ofRows
private theorem box22706_1_gram18_run32_eq : (box22706_1_gram18_run0.bind (run row22706Orientation.signs 26 0xa0b6b096b9a5b583b083b963b3a2b06263528532827185318231a32195602150a940a640954065402130532053103210b2a6a395)) = box22706_1_gram18_run32 := by decide +kernel

private theorem box22706_1_gram18_run : box22706_1_gram17_left.bind (run row22706Orientation.signs 58 0xa0b6b096b9a5b583b083b963b3a2b06263528532827185318231a32195602150a940a640954065402130532053103210b2a6a395a095a054a253a32150212150a6402130532053103210a395a095405150216490956021509540a2406052a0514051502195602150654021303210805150212150) = box22706_1_gram18_run32 :=
  run_from_eq row22706Orientation.signs 32 26 0xa0b6b096b9a5b583b083b963b3a2b06263528532827185318231a32195602150a940a640954065402130532053103210b2a6a395a095a054a253a32150212150a6402130532053103210a395a095405150216490956021509540a2406052a0514051502195602150654021303210805150212150 box22706_1_gram18_run0_eq (box22706_1_gram18_run32_eq)

def box22706_1_gram18 : Tree 12 := .close 58 0xa0b6b096b9a5b583b083b963b3a2b06263528532827185318231a32195602150a940a640954065402130532053103210b2a6a395a095a054a253a32150212150a6402130532053103210a395a095405150216490956021509540a2406052a0514051502195602150654021303210805150212150
private theorem box22706_1_gram18_checked : box22706_1_gram18.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box22706_1_gram18_run (by decide +kernel)

private def box22706_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram17_right.bind (run row22706Orientation.signs 3 0x6490a0514051))).map Grid.toRows)
private def box22706_1_gram19_run0 : Option (Grid 12) := box22706_1_gram19_run0Rows.map Grid.ofRows
private theorem box22706_1_gram19_run0_eq : (box22706_1_gram17_right.bind (run row22706Orientation.signs 3 0x6490a0514051)) = box22706_1_gram19_run0 := by decide +kernel

private theorem box22706_1_gram19_run : box22706_1_gram17_right.bind (run row22706Orientation.signs 3 0x6490a0514051) = box22706_1_gram19_run0 :=
  box22706_1_gram19_run0_eq

private def box22706_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram19_run0 0 0 4 5 (135135560875757) false).map Grid.toRows)
private def box22706_1_gram19_left : Option (Grid 12) := box22706_1_gram19_leftRows.map Grid.ofRows
private theorem box22706_1_gram19_left_eq : splitChild? row22706Orientation.signs box22706_1_gram19_run0 0 0 4 5 (135135560875757) false = box22706_1_gram19_left := by decide +kernel

private def box22706_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram19_run0 0 0 4 5 (135135560875757) true).map Grid.toRows)
private def box22706_1_gram19_right : Option (Grid 12) := box22706_1_gram19_rightRows.map Grid.ofRows
private theorem box22706_1_gram19_right_eq : splitChild? row22706Orientation.signs box22706_1_gram19_run0 0 0 4 5 (135135560875757) true = box22706_1_gram19_right := by decide +kernel

private def box22706_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram19_left.bind (run row22706Orientation.signs 5 0xa240a154a05440519541))).map Grid.toRows)
private def box22706_1_gram20_run0 : Option (Grid 12) := box22706_1_gram20_run0Rows.map Grid.ofRows
private theorem box22706_1_gram20_run0_eq : (box22706_1_gram19_left.bind (run row22706Orientation.signs 5 0xa240a154a05440519541)) = box22706_1_gram20_run0 := by decide +kernel

private theorem box22706_1_gram20_run : box22706_1_gram19_left.bind (run row22706Orientation.signs 5 0xa240a154a05440519541) = box22706_1_gram20_run0 :=
  box22706_1_gram20_run0_eq

private def box22706_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram20_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box22706_1_gram20_left : Option (Grid 12) := box22706_1_gram20_leftRows.map Grid.ofRows
private theorem box22706_1_gram20_left_eq : splitChild? row22706Orientation.signs box22706_1_gram20_run0 0 0 0 5 (182928770499391) false = box22706_1_gram20_left := by decide +kernel

private def box22706_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram20_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box22706_1_gram20_right : Option (Grid 12) := box22706_1_gram20_rightRows.map Grid.ofRows
private theorem box22706_1_gram20_right_eq : splitChild? row22706Orientation.signs box22706_1_gram20_run0 0 0 0 5 (182928770499391) true = box22706_1_gram20_right := by decide +kernel

private def box22706_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram20_left.bind (run row22706Orientation.signs 32 0xb0a4b064b083b3a2a321b4a0b4603210b2a6b083a2532153b3a2b062a321a64021303210b2a6a395a253a3216490a6409540a24021303210a3956052a051805140512150954065405310))).map Grid.toRows)
private def box22706_1_gram21_run0 : Option (Grid 12) := box22706_1_gram21_run0Rows.map Grid.ofRows
private theorem box22706_1_gram21_run0_eq : (box22706_1_gram20_left.bind (run row22706Orientation.signs 32 0xb0a4b064b083b3a2a321b4a0b4603210b2a6b083a2532153b3a2b062a321a64021303210b2a6a395a253a3216490a6409540a24021303210a3956052a051805140512150954065405310)) = box22706_1_gram21_run0 := by decide +kernel

private def box22706_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram21_run0.bind (run row22706Orientation.signs 5 0xb0a4b064b083b3a2a321))).map Grid.toRows)
private def box22706_1_gram21_run32 : Option (Grid 12) := box22706_1_gram21_run32Rows.map Grid.ofRows
private theorem box22706_1_gram21_run32_eq : (box22706_1_gram21_run0.bind (run row22706Orientation.signs 5 0xb0a4b064b083b3a2a321)) = box22706_1_gram21_run32 := by decide +kernel

private theorem box22706_1_gram21_run : box22706_1_gram20_left.bind (run row22706Orientation.signs 37 0xb0a4b064b083b3a2a321b4a0b4603210b2a6b083a2532153b3a2b062a321a64021303210b2a6a395a253a3216490a6409540a24021303210a3956052a051805140512150954065405310) = box22706_1_gram21_run32 :=
  run_from_eq row22706Orientation.signs 32 5 0xb0a4b064b083b3a2a321b4a0b4603210b2a6b083a2532153b3a2b062a321a64021303210b2a6a395a253a3216490a6409540a24021303210a3956052a051805140512150954065405310 box22706_1_gram21_run0_eq (box22706_1_gram21_run32_eq)

def box22706_1_gram21 : Tree 12 := .close 37 0xb0a4b064b083b3a2a321b4a0b4603210b2a6b083a2532153b3a2b062a321a64021303210b2a6a395a253a3216490a6409540a24021303210a3956052a051805140512150954065405310
private theorem box22706_1_gram21_checked : box22706_1_gram21.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box22706_1_gram21_run (by decide +kernel)

private def box22706_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram20_right.bind (run row22706Orientation.signs 24 0xb083b3a2b062803282713210b2a6a2532153a6403210a395a0959541954021539143a3514351a0514051a32121505310))).map Grid.toRows)
private def box22706_1_gram22_run0 : Option (Grid 12) := box22706_1_gram22_run0Rows.map Grid.ofRows
private theorem box22706_1_gram22_run0_eq : (box22706_1_gram20_right.bind (run row22706Orientation.signs 24 0xb083b3a2b062803282713210b2a6a2532153a6403210a395a0959541954021539143a3514351a0514051a32121505310)) = box22706_1_gram22_run0 := by decide +kernel

private theorem box22706_1_gram22_run : box22706_1_gram20_right.bind (run row22706Orientation.signs 24 0xb083b3a2b062803282713210b2a6a2532153a6403210a395a0959541954021539143a3514351a0514051a32121505310) = box22706_1_gram22_run0 :=
  box22706_1_gram22_run0_eq

private def box22706_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram22_run0 0 0 4 5 (123570361862987) false).map Grid.toRows)
private def box22706_1_gram22_left : Option (Grid 12) := box22706_1_gram22_leftRows.map Grid.ofRows
private theorem box22706_1_gram22_left_eq : splitChild? row22706Orientation.signs box22706_1_gram22_run0 0 0 4 5 (123570361862987) false = box22706_1_gram22_left := by decide +kernel

private def box22706_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram22_run0 0 0 4 5 (123570361862987) true).map Grid.toRows)
private def box22706_1_gram22_right : Option (Grid 12) := box22706_1_gram22_rightRows.map Grid.ofRows
private theorem box22706_1_gram22_right_eq : splitChild? row22706Orientation.signs box22706_1_gram22_run0 0 0 4 5 (123570361862987) true = box22706_1_gram22_right := by decide +kernel

private def box22706_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram22_left.bind (run row22706Orientation.signs 32 0xb064b083b3a2a352b4a080baa2b6b264b064b283b083b3a28072b0628271a821b4a0b4a9b2a671a470a4a754b083a253b3a280328271a751a351a051b9a0a940a640a1547154a05442534051))).map Grid.toRows)
private def box22706_1_gram23_run0 : Option (Grid 12) := box22706_1_gram23_run0Rows.map Grid.ofRows
private theorem box22706_1_gram23_run0_eq : (box22706_1_gram22_left.bind (run row22706Orientation.signs 32 0xb064b083b3a2a352b4a080baa2b6b264b064b283b083b3a28072b0628271a821b4a0b4a9b2a671a470a4a754b083a253b3a280328271a751a351a051b9a0a940a640a1547154a05442534051)) = box22706_1_gram23_run0 := by decide +kernel

private def box22706_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram23_run0.bind (run row22706Orientation.signs 6 0xb064b083b3a2a352b4a080ba))).map Grid.toRows)
private def box22706_1_gram23_run32 : Option (Grid 12) := box22706_1_gram23_run32Rows.map Grid.ofRows
private theorem box22706_1_gram23_run32_eq : (box22706_1_gram23_run0.bind (run row22706Orientation.signs 6 0xb064b083b3a2a352b4a080ba)) = box22706_1_gram23_run32 := by decide +kernel

private theorem box22706_1_gram23_run : box22706_1_gram22_left.bind (run row22706Orientation.signs 38 0xb064b083b3a2a352b4a080baa2b6b264b064b283b083b3a28072b0628271a821b4a0b4a9b2a671a470a4a754b083a253b3a280328271a751a351a051b9a0a940a640a1547154a05442534051) = box22706_1_gram23_run32 :=
  run_from_eq row22706Orientation.signs 32 6 0xb064b083b3a2a352b4a080baa2b6b264b064b283b083b3a28072b0628271a821b4a0b4a9b2a671a470a4a754b083a253b3a280328271a751a351a051b9a0a940a640a1547154a05442534051 box22706_1_gram23_run0_eq (box22706_1_gram23_run32_eq)

def box22706_1_gram23 : Tree 12 := .close 38 0xb064b083b3a2a352b4a080baa2b6b264b064b283b083b3a28072b0628271a821b4a0b4a9b2a671a470a4a754b083a253b3a280328271a751a351a051b9a0a940a640a1547154a05442534051
private theorem box22706_1_gram23_checked : box22706_1_gram23.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box22706_1_gram23_run (by decide +kernel)

private def box22706_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram22_right.bind (run row22706Orientation.signs 29 0xb064b083b4a0b34080bab064b083b043b3a2b4a0b4a980a9a3b8b2a6b0839853b3a2a351a0519541a821b9a0a940a640a154a054914343514051))).map Grid.toRows)
private def box22706_1_gram24_run0 : Option (Grid 12) := box22706_1_gram24_run0Rows.map Grid.ofRows
private theorem box22706_1_gram24_run0_eq : (box22706_1_gram22_right.bind (run row22706Orientation.signs 29 0xb064b083b4a0b34080bab064b083b043b3a2b4a0b4a980a9a3b8b2a6b0839853b3a2a351a0519541a821b9a0a940a640a154a054914343514051)) = box22706_1_gram24_run0 := by decide +kernel

private theorem box22706_1_gram24_run : box22706_1_gram22_right.bind (run row22706Orientation.signs 29 0xb064b083b4a0b34080bab064b083b043b3a2b4a0b4a980a9a3b8b2a6b0839853b3a2a351a0519541a821b9a0a940a640a154a054914343514051) = box22706_1_gram24_run0 :=
  box22706_1_gram24_run0_eq

def box22706_1_gram24 : Tree 12 := .close 29 0xb064b083b4a0b34080bab064b083b043b3a2b4a0b4a980a9a3b8b2a6b0839853b3a2a351a0519541a821b9a0a940a640a154a054914343514051
private theorem box22706_1_gram24_checked : box22706_1_gram24.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box22706_1_gram24_run (by decide +kernel)

def box22706_1_gram22 : Tree 12 := .split 24 0xb083b3a2b062803282713210b2a6a2532153a6403210a395a0959541954021539143a3514351a0514051a32121505310 4 5 (123570361862987) box22706_1_gram23 box22706_1_gram24
private theorem box22706_1_gram22_checked : box22706_1_gram22.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box22706_1_gram22_run box22706_1_gram22_left_eq box22706_1_gram22_right_eq box22706_1_gram23_checked box22706_1_gram24_checked

def box22706_1_gram20 : Tree 12 := .split 5 0xa240a154a05440519541 0 5 (182928770499391) box22706_1_gram21 box22706_1_gram22
private theorem box22706_1_gram20_checked : box22706_1_gram20.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box22706_1_gram20_run box22706_1_gram20_left_eq box22706_1_gram20_right_eq box22706_1_gram21_checked box22706_1_gram22_checked

private def box22706_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram19_right.bind (run row22706Orientation.signs 4 0xa2409140a0544051))).map Grid.toRows)
private def box22706_1_gram25_run0 : Option (Grid 12) := box22706_1_gram25_run0Rows.map Grid.ofRows
private theorem box22706_1_gram25_run0_eq : (box22706_1_gram19_right.bind (run row22706Orientation.signs 4 0xa2409140a0544051)) = box22706_1_gram25_run0 := by decide +kernel

private theorem box22706_1_gram25_run : box22706_1_gram19_right.bind (run row22706Orientation.signs 4 0xa2409140a0544051) = box22706_1_gram25_run0 :=
  box22706_1_gram25_run0_eq

private def box22706_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram25_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box22706_1_gram25_left : Option (Grid 12) := box22706_1_gram25_leftRows.map Grid.ofRows
private theorem box22706_1_gram25_left_eq : splitChild? row22706Orientation.signs box22706_1_gram25_run0 0 0 0 5 (182928770499391) false = box22706_1_gram25_left := by decide +kernel

private def box22706_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram25_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box22706_1_gram25_right : Option (Grid 12) := box22706_1_gram25_rightRows.map Grid.ofRows
private theorem box22706_1_gram25_right_eq : splitChild? row22706Orientation.signs box22706_1_gram25_run0 0 0 0 5 (182928770499391) true = box22706_1_gram25_right := by decide +kernel

private def box22706_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram25_left.bind (run row22706Orientation.signs 32 0xa0b6b096b9a5b583b083b3a2b06285a980a9a8b6b2a6a2538690a940a640321086baa895a395a095a35498532153954164904390a940a6409540a05491436052435140518531435065405310))).map Grid.toRows)
private def box22706_1_gram26_run0 : Option (Grid 12) := box22706_1_gram26_run0Rows.map Grid.ofRows
private theorem box22706_1_gram26_run0_eq : (box22706_1_gram25_left.bind (run row22706Orientation.signs 32 0xa0b6b096b9a5b583b083b3a2b06285a980a9a8b6b2a6a2538690a940a640321086baa895a395a095a35498532153954164904390a940a6409540a05491436052435140518531435065405310)) = box22706_1_gram26_run0 := by decide +kernel

private def box22706_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram26_run0.bind (run row22706Orientation.signs 6 0xa0b6b096b9a5b583b083b3a2))).map Grid.toRows)
private def box22706_1_gram26_run32 : Option (Grid 12) := box22706_1_gram26_run32Rows.map Grid.ofRows
private theorem box22706_1_gram26_run32_eq : (box22706_1_gram26_run0.bind (run row22706Orientation.signs 6 0xa0b6b096b9a5b583b083b3a2)) = box22706_1_gram26_run32 := by decide +kernel

private theorem box22706_1_gram26_run : box22706_1_gram25_left.bind (run row22706Orientation.signs 38 0xa0b6b096b9a5b583b083b3a2b06285a980a9a8b6b2a6a2538690a940a640321086baa895a395a095a35498532153954164904390a940a6409540a05491436052435140518531435065405310) = box22706_1_gram26_run32 :=
  run_from_eq row22706Orientation.signs 32 6 0xa0b6b096b9a5b583b083b3a2b06285a980a9a8b6b2a6a2538690a940a640321086baa895a395a095a35498532153954164904390a940a6409540a05491436052435140518531435065405310 box22706_1_gram26_run0_eq (box22706_1_gram26_run32_eq)

def box22706_1_gram26 : Tree 12 := .close 38 0xa0b6b096b9a5b583b083b3a2b06285a980a9a8b6b2a6a2538690a940a640321086baa895a395a095a35498532153954164904390a940a6409540a05491436052435140518531435065405310
private theorem box22706_1_gram26_checked : box22706_1_gram26.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box22706_1_gram26_run (by decide +kernel)

private def box22706_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram25_right.bind (run row22706Orientation.signs 32 0x43b5b4a5b5a4b583b4a0b46085a9b4a5b583b0839853b043b3a285a980a9a3b8b2a6a895a0959853a253b3a264904390a940a640324085a9b2a6a895a395a095a3549853a25342539043954164904390a940a640a395a095a354954391439043435195415310))).map Grid.toRows)
private def box22706_1_gram27_run0 : Option (Grid 12) := box22706_1_gram27_run0Rows.map Grid.ofRows
private theorem box22706_1_gram27_run0_eq : (box22706_1_gram25_right.bind (run row22706Orientation.signs 32 0x43b5b4a5b5a4b583b4a0b46085a9b4a5b583b0839853b043b3a285a980a9a3b8b2a6a895a0959853a253b3a264904390a940a640324085a9b2a6a895a395a095a3549853a25342539043954164904390a940a640a395a095a354954391439043435195415310)) = box22706_1_gram27_run0 := by decide +kernel

private def box22706_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram27_run0.bind (run row22706Orientation.signs 19 0x43b5b4a5b5a4b583b4a0b46085a9b4a5b583b0839853b043b3a285a980a9a3b8b2a6a895a095))).map Grid.toRows)
private def box22706_1_gram27_run32 : Option (Grid 12) := box22706_1_gram27_run32Rows.map Grid.ofRows
private theorem box22706_1_gram27_run32_eq : (box22706_1_gram27_run0.bind (run row22706Orientation.signs 19 0x43b5b4a5b5a4b583b4a0b46085a9b4a5b583b0839853b043b3a285a980a9a3b8b2a6a895a095)) = box22706_1_gram27_run32 := by decide +kernel

private theorem box22706_1_gram27_run : box22706_1_gram25_right.bind (run row22706Orientation.signs 51 0x43b5b4a5b5a4b583b4a0b46085a9b4a5b583b0839853b043b3a285a980a9a3b8b2a6a895a0959853a253b3a264904390a940a640324085a9b2a6a895a395a095a3549853a25342539043954164904390a940a640a395a095a354954391439043435195415310) = box22706_1_gram27_run32 :=
  run_from_eq row22706Orientation.signs 32 19 0x43b5b4a5b5a4b583b4a0b46085a9b4a5b583b0839853b043b3a285a980a9a3b8b2a6a895a0959853a253b3a264904390a940a640324085a9b2a6a895a395a095a3549853a25342539043954164904390a940a640a395a095a354954391439043435195415310 box22706_1_gram27_run0_eq (box22706_1_gram27_run32_eq)

def box22706_1_gram27 : Tree 12 := .close 51 0x43b5b4a5b5a4b583b4a0b46085a9b4a5b583b0839853b043b3a285a980a9a3b8b2a6a895a0959853a253b3a264904390a940a640324085a9b2a6a895a395a095a3549853a25342539043954164904390a940a640a395a095a354954391439043435195415310
private theorem box22706_1_gram27_checked : box22706_1_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box22706_1_gram27_run (by decide +kernel)

def box22706_1_gram25 : Tree 12 := .split 4 0xa2409140a0544051 0 5 (182928770499391) box22706_1_gram26 box22706_1_gram27
private theorem box22706_1_gram25_checked : box22706_1_gram25.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box22706_1_gram25_run box22706_1_gram25_left_eq box22706_1_gram25_right_eq box22706_1_gram26_checked box22706_1_gram27_checked

def box22706_1_gram19 : Tree 12 := .split 3 0x6490a0514051 4 5 (135135560875757) box22706_1_gram20 box22706_1_gram25
private theorem box22706_1_gram19_checked : box22706_1_gram19.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box22706_1_gram19_run box22706_1_gram19_left_eq box22706_1_gram19_right_eq box22706_1_gram20_checked box22706_1_gram25_checked

def box22706_1_gram17 : Tree 12 := .split 2 0xa341a154 0 5 (161330786046403) box22706_1_gram18 box22706_1_gram19
private theorem box22706_1_gram17_checked : box22706_1_gram17.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box22706_1_gram17_run box22706_1_gram17_left_eq box22706_1_gram17_right_eq box22706_1_gram18_checked box22706_1_gram19_checked

private def box22706_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram16_right.bind (run row22706Orientation.signs 5 0x4253432142534375a154))).map Grid.toRows)
private def box22706_1_gram28_run0 : Option (Grid 12) := box22706_1_gram28_run0Rows.map Grid.ofRows
private theorem box22706_1_gram28_run0_eq : (box22706_1_gram16_right.bind (run row22706Orientation.signs 5 0x4253432142534375a154)) = box22706_1_gram28_run0 := by decide +kernel

private theorem box22706_1_gram28_run : box22706_1_gram16_right.bind (run row22706Orientation.signs 5 0x4253432142534375a154) = box22706_1_gram28_run0 :=
  box22706_1_gram28_run0_eq

private def box22706_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram28_run0 0 0 0 5 (161330786046403) false).map Grid.toRows)
private def box22706_1_gram28_left : Option (Grid 12) := box22706_1_gram28_leftRows.map Grid.ofRows
private theorem box22706_1_gram28_left_eq : splitChild? row22706Orientation.signs box22706_1_gram28_run0 0 0 0 5 (161330786046403) false = box22706_1_gram28_left := by decide +kernel

private def box22706_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram28_run0 0 0 0 5 (161330786046403) true).map Grid.toRows)
private def box22706_1_gram28_right : Option (Grid 12) := box22706_1_gram28_rightRows.map Grid.ofRows
private theorem box22706_1_gram28_right_eq : splitChild? row22706Orientation.signs box22706_1_gram28_run0 0 0 0 5 (161330786046403) true = box22706_1_gram28_right := by decide +kernel

private def box22706_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram28_left.bind (run row22706Orientation.signs 32 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a390439021502130532053103210a198a098a8b6a8958674a15498534253914376429532853254328132827142514051853192318231432150218690649043902150a940a6409540a240843021305420532053103210a0958475a05498539253425380536052405195418531432150216490439021509540654021305420531032104253914360524051432150216490439021509840654021305420532032108475425360424251a051805140514321502121505310))).map Grid.toRows)
private def box22706_1_gram29_run0 : Option (Grid 12) := box22706_1_gram29_run0Rows.map Grid.ofRows
private theorem box22706_1_gram29_run0_eq : (box22706_1_gram28_left.bind (run row22706Orientation.signs 32 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a390439021502130532053103210a198a098a8b6a8958674a15498534253914376429532853254328132827142514051853192318231432150218690649043902150a940a6409540a240843021305420532053103210a0958475a05498539253425380536052405195418531432150216490439021509540654021305420531032104253914360524051432150216490439021509840654021305420532032108475425360424251a051805140514321502121505310)) = box22706_1_gram29_run0 := by decide +kernel

private def box22706_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram29_run0.bind (run row22706Orientation.signs 32 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a390439021502130532053103210a198a098a8b6a8958674a15498534253914376429532853254328132827142514051853192318231432150218690649043902150a940a6409540a240843021305420532053103210a0958475a0549853925342538053605240519541853143215021649043902150))).map Grid.toRows)
private def box22706_1_gram29_run32 : Option (Grid 12) := box22706_1_gram29_run32Rows.map Grid.ofRows
private theorem box22706_1_gram29_run32_eq : (box22706_1_gram29_run0.bind (run row22706Orientation.signs 32 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a390439021502130532053103210a198a098a8b6a8958674a15498534253914376429532853254328132827142514051853192318231432150218690649043902150a940a6409540a240843021305420532053103210a0958475a0549853925342538053605240519541853143215021649043902150)) = box22706_1_gram29_run32 := by decide +kernel

private def box22706_1_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram29_run32.bind (run row22706Orientation.signs 32 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a390439021502130532053103210a198a098a8b6a8958674a15498534253914376429532853254328132827142514051853192318231))).map Grid.toRows)
private def box22706_1_gram29_run64 : Option (Grid 12) := box22706_1_gram29_run64Rows.map Grid.ofRows
private theorem box22706_1_gram29_run64_eq : (box22706_1_gram29_run32.bind (run row22706Orientation.signs 32 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a390439021502130532053103210a198a098a8b6a8958674a15498534253914376429532853254328132827142514051853192318231)) = box22706_1_gram29_run64 := by decide +kernel

private def box22706_1_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram29_run64.bind (run row22706Orientation.signs 9 0x50a4a083a382a352543282a1a281a2514251))).map Grid.toRows)
private def box22706_1_gram29_run96 : Option (Grid 12) := box22706_1_gram29_run96Rows.map Grid.ofRows
private theorem box22706_1_gram29_run96_eq : (box22706_1_gram29_run64.bind (run row22706Orientation.signs 9 0x50a4a083a382a352543282a1a281a2514251)) = box22706_1_gram29_run96 := by decide +kernel

private theorem box22706_1_gram29_run : box22706_1_gram28_left.bind (run row22706Orientation.signs 105 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a390439021502130532053103210a198a098a8b6a8958674a15498534253914376429532853254328132827142514051853192318231432150218690649043902150a940a6409540a240843021305420532053103210a0958475a05498539253425380536052405195418531432150216490439021509540654021305420531032104253914360524051432150216490439021509840654021305420532032108475425360424251a051805140514321502121505310) = box22706_1_gram29_run96 :=
  run_from_eq row22706Orientation.signs 32 73 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a390439021502130532053103210a198a098a8b6a8958674a15498534253914376429532853254328132827142514051853192318231432150218690649043902150a940a6409540a240843021305420532053103210a0958475a05498539253425380536052405195418531432150216490439021509540654021305420531032104253914360524051432150216490439021509840654021305420532032108475425360424251a051805140514321502121505310 box22706_1_gram29_run0_eq (run_from_eq row22706Orientation.signs 32 41 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a390439021502130532053103210a198a098a8b6a8958674a15498534253914376429532853254328132827142514051853192318231432150218690649043902150a940a6409540a240843021305420532053103210a0958475a0549853925342538053605240519541853143215021649043902150 box22706_1_gram29_run32_eq (run_from_eq row22706Orientation.signs 32 9 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a390439021502130532053103210a198a098a8b6a8958674a15498534253914376429532853254328132827142514051853192318231 box22706_1_gram29_run64_eq (box22706_1_gram29_run96_eq)))

def box22706_1_gram29 : Tree 12 := .close 105 0x50a4a083a382a352543282a1a281a251425140518231a32143215021a390439021502130532053103210a198a098a8b6a8958674a15498534253914376429532853254328132827142514051853192318231432150218690649043902150a940a6409540a240843021305420532053103210a0958475a05498539253425380536052405195418531432150216490439021509540654021305420531032104253914360524051432150216490439021509840654021305420532032108475425360424251a051805140514321502121505310
private theorem box22706_1_gram29_checked : box22706_1_gram29.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box22706_1_gram29_run (by decide +kernel)

private def box22706_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram28_right.bind (run row22706Orientation.signs 2 0xa3415310))).map Grid.toRows)
private def box22706_1_gram30_run0 : Option (Grid 12) := box22706_1_gram30_run0Rows.map Grid.ofRows
private theorem box22706_1_gram30_run0_eq : (box22706_1_gram28_right.bind (run row22706Orientation.signs 2 0xa3415310)) = box22706_1_gram30_run0 := by decide +kernel

private theorem box22706_1_gram30_run : box22706_1_gram28_right.bind (run row22706Orientation.signs 2 0xa3415310) = box22706_1_gram30_run0 :=
  box22706_1_gram30_run0_eq

private def box22706_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram30_run0 0 0 4 5 (181396356926838) false).map Grid.toRows)
private def box22706_1_gram30_left : Option (Grid 12) := box22706_1_gram30_leftRows.map Grid.ofRows
private theorem box22706_1_gram30_left_eq : splitChild? row22706Orientation.signs box22706_1_gram30_run0 0 0 4 5 (181396356926838) false = box22706_1_gram30_left := by decide +kernel

private def box22706_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram30_run0 0 0 4 5 (181396356926838) true).map Grid.toRows)
private def box22706_1_gram30_right : Option (Grid 12) := box22706_1_gram30_rightRows.map Grid.ofRows
private theorem box22706_1_gram30_right_eq : splitChild? row22706Orientation.signs box22706_1_gram30_run0 0 0 4 5 (181396356926838) true = box22706_1_gram30_right := by decide +kernel

private def box22706_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram30_left.bind (run row22706Orientation.signs 8 0x954164904390a1544253914343514051))).map Grid.toRows)
private def box22706_1_gram31_run0 : Option (Grid 12) := box22706_1_gram31_run0Rows.map Grid.ofRows
private theorem box22706_1_gram31_run0_eq : (box22706_1_gram30_left.bind (run row22706Orientation.signs 8 0x954164904390a1544253914343514051)) = box22706_1_gram31_run0 := by decide +kernel

private theorem box22706_1_gram31_run : box22706_1_gram30_left.bind (run row22706Orientation.signs 8 0x954164904390a1544253914343514051) = box22706_1_gram31_run0 :=
  box22706_1_gram31_run0_eq

private def box22706_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram31_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box22706_1_gram31_left : Option (Grid 12) := box22706_1_gram31_leftRows.map Grid.ofRows
private theorem box22706_1_gram31_left_eq : splitChild? row22706Orientation.signs box22706_1_gram31_run0 0 0 0 5 (182928770499391) false = box22706_1_gram31_left := by decide +kernel

private def box22706_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram31_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box22706_1_gram31_right : Option (Grid 12) := box22706_1_gram31_rightRows.map Grid.ofRows
private theorem box22706_1_gram31_right_eq : splitChild? row22706Orientation.signs box22706_1_gram31_run0 0 0 0 5 (182928770499391) true = box22706_1_gram31_right := by decide +kernel

private def box22706_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram31_left.bind (run row22706Orientation.signs 32 0xa981986086ba81a9a6b8a8b6a89598536042954186906490a940a64086ba85a980a9a895a0959853425391436042954164904390a940a6403240a095a05442539543914360424351a051405185315310))).map Grid.toRows)
private def box22706_1_gram32_run0 : Option (Grid 12) := box22706_1_gram32_run0Rows.map Grid.ofRows
private theorem box22706_1_gram32_run0_eq : (box22706_1_gram31_left.bind (run row22706Orientation.signs 32 0xa981986086ba81a9a6b8a8b6a89598536042954186906490a940a64086ba85a980a9a895a0959853425391436042954164904390a940a6403240a095a05442539543914360424351a051405185315310)) = box22706_1_gram32_run0 := by decide +kernel

private def box22706_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram32_run0.bind (run row22706Orientation.signs 8 0xa981986086ba81a9a6b8a8b6a8959853))).map Grid.toRows)
private def box22706_1_gram32_run32 : Option (Grid 12) := box22706_1_gram32_run32Rows.map Grid.ofRows
private theorem box22706_1_gram32_run32_eq : (box22706_1_gram32_run0.bind (run row22706Orientation.signs 8 0xa981986086ba81a9a6b8a8b6a8959853)) = box22706_1_gram32_run32 := by decide +kernel

private theorem box22706_1_gram32_run : box22706_1_gram31_left.bind (run row22706Orientation.signs 40 0xa981986086ba81a9a6b8a8b6a89598536042954186906490a940a64086ba85a980a9a895a0959853425391436042954164904390a940a6403240a095a05442539543914360424351a051405185315310) = box22706_1_gram32_run32 :=
  run_from_eq row22706Orientation.signs 32 8 0xa981986086ba81a9a6b8a8b6a89598536042954186906490a940a64086ba85a980a9a895a0959853425391436042954164904390a940a6403240a095a05442539543914360424351a051405185315310 box22706_1_gram32_run0_eq (box22706_1_gram32_run32_eq)

def box22706_1_gram32 : Tree 12 := .close 40 0xa981986086ba81a9a6b8a8b6a89598536042954186906490a940a64086ba85a980a9a895a0959853425391436042954164904390a940a6403240a095a05442539543914360424351a051405185315310
private theorem box22706_1_gram32_checked : box22706_1_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box22706_1_gram32_run (by decide +kernel)

private def box22706_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram31_right.bind (run row22706Orientation.signs 32 0xb0a4a0544093b083b4638053b3a263526342435153415431503164904390a2403240531085a9b2a6a895a395a095a354659380939853a2534253954390435043604243519541534154314031a3904390a6406340a2403240a395a0954093954391439043435140515310))).map Grid.toRows)
private def box22706_1_gram33_run0 : Option (Grid 12) := box22706_1_gram33_run0Rows.map Grid.ofRows
private theorem box22706_1_gram33_run0_eq : (box22706_1_gram31_right.bind (run row22706Orientation.signs 32 0xb0a4a0544093b083b4638053b3a263526342435153415431503164904390a2403240531085a9b2a6a895a395a095a354659380939853a2534253954390435043604243519541534154314031a3904390a6406340a2403240a395a0954093954391439043435140515310)) = box22706_1_gram33_run0 := by decide +kernel

private def box22706_1_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram33_run0.bind (run row22706Orientation.signs 21 0xb0a4a0544093b083b4638053b3a263526342435153415431503164904390a2403240531085a9b2a6a895))).map Grid.toRows)
private def box22706_1_gram33_run32 : Option (Grid 12) := box22706_1_gram33_run32Rows.map Grid.ofRows
private theorem box22706_1_gram33_run32_eq : (box22706_1_gram33_run0.bind (run row22706Orientation.signs 21 0xb0a4a0544093b083b4638053b3a263526342435153415431503164904390a2403240531085a9b2a6a895)) = box22706_1_gram33_run32 := by decide +kernel

private theorem box22706_1_gram33_run : box22706_1_gram31_right.bind (run row22706Orientation.signs 53 0xb0a4a0544093b083b4638053b3a263526342435153415431503164904390a2403240531085a9b2a6a895a395a095a354659380939853a2534253954390435043604243519541534154314031a3904390a6406340a2403240a395a0954093954391439043435140515310) = box22706_1_gram33_run32 :=
  run_from_eq row22706Orientation.signs 32 21 0xb0a4a0544093b083b4638053b3a263526342435153415431503164904390a2403240531085a9b2a6a895a395a095a354659380939853a2534253954390435043604243519541534154314031a3904390a6406340a2403240a395a0954093954391439043435140515310 box22706_1_gram33_run0_eq (box22706_1_gram33_run32_eq)

def box22706_1_gram33 : Tree 12 := .close 53 0xb0a4a0544093b083b4638053b3a263526342435153415431503164904390a2403240531085a9b2a6a895a395a095a354659380939853a2534253954390435043604243519541534154314031a3904390a6406340a2403240a395a0954093954391439043435140515310
private theorem box22706_1_gram33_checked : box22706_1_gram33.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram31_right = true :=
  Tree.checkToFrom_close_eq box22706_1_gram33_run (by decide +kernel)

def box22706_1_gram31 : Tree 12 := .split 8 0x954164904390a1544253914343514051 0 5 (182928770499391) box22706_1_gram32 box22706_1_gram33
private theorem box22706_1_gram31_checked : box22706_1_gram31.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram30_left = true :=
  Tree.checkToFrom_split_eq box22706_1_gram31_run box22706_1_gram31_left_eq box22706_1_gram31_right_eq box22706_1_gram32_checked box22706_1_gram33_checked

private def box22706_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram30_right.bind (run row22706Orientation.signs 1 0x5174))).map Grid.toRows)
private def box22706_1_gram34_run0 : Option (Grid 12) := box22706_1_gram34_run0Rows.map Grid.ofRows
private theorem box22706_1_gram34_run0_eq : (box22706_1_gram30_right.bind (run row22706Orientation.signs 1 0x5174)) = box22706_1_gram34_run0 := by decide +kernel

private theorem box22706_1_gram34_run : box22706_1_gram30_right.bind (run row22706Orientation.signs 1 0x5174) = box22706_1_gram34_run0 :=
  box22706_1_gram34_run0_eq

def box22706_1_gram34 : Tree 12 := .close 1 0x5174
private theorem box22706_1_gram34_checked : box22706_1_gram34.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box22706_1_gram34_run (by decide +kernel)

def box22706_1_gram30 : Tree 12 := .split 2 0xa3415310 4 5 (181396356926838) box22706_1_gram31 box22706_1_gram34
private theorem box22706_1_gram30_checked : box22706_1_gram30.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box22706_1_gram30_run box22706_1_gram30_left_eq box22706_1_gram30_right_eq box22706_1_gram31_checked box22706_1_gram34_checked

def box22706_1_gram28 : Tree 12 := .split 5 0x4253432142534375a154 0 5 (161330786046403) box22706_1_gram29 box22706_1_gram30
private theorem box22706_1_gram28_checked : box22706_1_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box22706_1_gram28_run box22706_1_gram28_left_eq box22706_1_gram28_right_eq box22706_1_gram29_checked box22706_1_gram30_checked

def box22706_1_gram16 : Tree 12 := .split 16 0x5021213032102153321021303210215321303210215321303210215321303210 4 5 (158265958901298) box22706_1_gram17 box22706_1_gram28
theorem box22706_1_gram16_checked : box22706_1_gram16.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_1_gram16_run box22706_1_gram16_left_eq box22706_1_gram16_right_eq box22706_1_gram17_checked box22706_1_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

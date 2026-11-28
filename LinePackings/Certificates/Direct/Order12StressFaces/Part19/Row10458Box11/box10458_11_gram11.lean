module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box11.Bounds

/-! # Gram checks for row 10458 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10458_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram10_left.bind (run row10458Orientation.signs 6 0x4380904140314380a3414031))).map Grid.toRows)
private def box10458_11_gram11_run0 : Option (Grid 12) := box10458_11_gram11_run0Rows.map Grid.ofRows
private theorem box10458_11_gram11_run0_eq : (box10458_11_gram10_left.bind (run row10458Orientation.signs 6 0x4380904140314380a3414031)) = box10458_11_gram11_run0 := by decide +kernel

private theorem box10458_11_gram11_run : box10458_11_gram10_left.bind (run row10458Orientation.signs 6 0x4380904140314380a3414031) = box10458_11_gram11_run0 :=
  box10458_11_gram11_run0_eq

private def box10458_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram11_run0 0 0 3 9 (-85501580066698) false).map Grid.toRows)
private def box10458_11_gram11_left : Option (Grid 12) := box10458_11_gram11_leftRows.map Grid.ofRows
private theorem box10458_11_gram11_left_eq : splitChild? row10458Orientation.signs box10458_11_gram11_run0 0 0 3 9 (-85501580066698) false = box10458_11_gram11_left := by decide +kernel

private def box10458_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram11_run0 0 0 3 9 (-85501580066698) true).map Grid.toRows)
private def box10458_11_gram11_right : Option (Grid 12) := box10458_11_gram11_rightRows.map Grid.ofRows
private theorem box10458_11_gram11_right_eq : splitChild? row10458Orientation.signs box10458_11_gram11_run0 0 0 3 9 (-85501580066698) true = box10458_11_gram11_right := by decide +kernel

private theorem box10458_11_gram12_run : box10458_11_gram11_left.bind (run row10458Orientation.signs 0 0x0) = box10458_11_gram11_left :=
  run_from_zero row10458Orientation.signs 0 box10458_11_gram11_left

private def box10458_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram11_left 0 0 3 4 (75475717586077) false).map Grid.toRows)
private def box10458_11_gram12_left : Option (Grid 12) := box10458_11_gram12_leftRows.map Grid.ofRows
private theorem box10458_11_gram12_left_eq : splitChild? row10458Orientation.signs box10458_11_gram11_left 0 0 3 4 (75475717586077) false = box10458_11_gram12_left := by decide +kernel

private def box10458_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram11_left 0 0 3 4 (75475717586077) true).map Grid.toRows)
private def box10458_11_gram12_right : Option (Grid 12) := box10458_11_gram12_rightRows.map Grid.ofRows
private theorem box10458_11_gram12_right_eq : splitChild? row10458Orientation.signs box10458_11_gram11_left 0 0 3 4 (75475717586077) true = box10458_11_gram12_right := by decide +kernel

private def box10458_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram12_left.bind (run row10458Orientation.signs 32 0xb184b084b4a3b9a8b3a8a397b0a6a09490739840a740a04380437043a0428291824190414380427021709840874060a8a097a384a0844083907398438143804370434031))).map Grid.toRows)
private def box10458_11_gram13_run0 : Option (Grid 12) := box10458_11_gram13_run0Rows.map Grid.ofRows
private theorem box10458_11_gram13_run0_eq : (box10458_11_gram12_left.bind (run row10458Orientation.signs 32 0xb184b084b4a3b9a8b3a8a397b0a6a09490739840a740a04380437043a0428291824190414380427021709840874060a8a097a384a0844083907398438143804370434031)) = box10458_11_gram13_run0 := by decide +kernel

private def box10458_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram13_run0.bind (run row10458Orientation.signs 2 0xb184b084))).map Grid.toRows)
private def box10458_11_gram13_run32 : Option (Grid 12) := box10458_11_gram13_run32Rows.map Grid.ofRows
private theorem box10458_11_gram13_run32_eq : (box10458_11_gram13_run0.bind (run row10458Orientation.signs 2 0xb184b084)) = box10458_11_gram13_run32 := by decide +kernel

private theorem box10458_11_gram13_run : box10458_11_gram12_left.bind (run row10458Orientation.signs 34 0xb184b084b4a3b9a8b3a8a397b0a6a09490739840a740a04380437043a0428291824190414380427021709840874060a8a097a384a0844083907398438143804370434031) = box10458_11_gram13_run32 :=
  run_from_eq row10458Orientation.signs 32 2 0xb184b084b4a3b9a8b3a8a397b0a6a09490739840a740a04380437043a0428291824190414380427021709840874060a8a097a384a0844083907398438143804370434031 box10458_11_gram13_run0_eq (box10458_11_gram13_run32_eq)

private def box10458_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram13_run32 0 0 3 9 (-106077981028177) false).map Grid.toRows)
private def box10458_11_gram13_left : Option (Grid 12) := box10458_11_gram13_leftRows.map Grid.ofRows
private theorem box10458_11_gram13_left_eq : splitChild? row10458Orientation.signs box10458_11_gram13_run32 0 0 3 9 (-106077981028177) false = box10458_11_gram13_left := by decide +kernel

private def box10458_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram13_run32 0 0 3 9 (-106077981028177) true).map Grid.toRows)
private def box10458_11_gram13_right : Option (Grid 12) := box10458_11_gram13_rightRows.map Grid.ofRows
private theorem box10458_11_gram13_right_eq : splitChild? row10458Orientation.signs box10458_11_gram13_run32 0 0 3 9 (-106077981028177) true = box10458_11_gram13_right := by decide +kernel

private def box10458_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram13_left.bind (run row10458Orientation.signs 24 0xb062b29192868743704343808270b19882b6b9a3b291803142702170b9a8b3a860a8b198a39771839873874381434380))).map Grid.toRows)
private def box10458_11_gram14_run0 : Option (Grid 12) := box10458_11_gram14_run0Rows.map Grid.ofRows
private theorem box10458_11_gram14_run0_eq : (box10458_11_gram13_left.bind (run row10458Orientation.signs 24 0xb062b29192868743704343808270b19882b6b9a3b291803142702170b9a8b3a860a8b198a39771839873874381434380)) = box10458_11_gram14_run0 := by decide +kernel

private theorem box10458_11_gram14_run : box10458_11_gram13_left.bind (run row10458Orientation.signs 24 0xb062b29192868743704343808270b19882b6b9a3b291803142702170b9a8b3a860a8b198a39771839873874381434380) = box10458_11_gram14_run0 :=
  box10458_11_gram14_run0_eq

private def box10458_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram14_run0 0 0 3 9 (-116366181508917) false).map Grid.toRows)
private def box10458_11_gram14_left : Option (Grid 12) := box10458_11_gram14_leftRows.map Grid.ofRows
private theorem box10458_11_gram14_left_eq : splitChild? row10458Orientation.signs box10458_11_gram14_run0 0 0 3 9 (-116366181508917) false = box10458_11_gram14_left := by decide +kernel

private def box10458_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram14_run0 0 0 3 9 (-116366181508917) true).map Grid.toRows)
private def box10458_11_gram14_right : Option (Grid 12) := box10458_11_gram14_rightRows.map Grid.ofRows
private theorem box10458_11_gram14_right_eq : splitChild? row10458Orientation.signs box10458_11_gram14_run0 0 0 3 9 (-116366181508917) true = box10458_11_gram14_right := by decide +kernel

private def box10458_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram14_left.bind (run row10458Orientation.signs 32 0x829692b4b4a3b24398b292b1b291b921b980b480b940b340b24082403240b19842b69286b984b062b291b4808270427021706420b0a860a8b19842969286b9a3b4a37083a043b062b2918270b3a860a8b198a397a094b9a3a793879390839873))).map Grid.toRows)
private def box10458_11_gram15_run0 : Option (Grid 12) := box10458_11_gram15_run0Rows.map Grid.ofRows
private theorem box10458_11_gram15_run0_eq : (box10458_11_gram14_left.bind (run row10458Orientation.signs 32 0x829692b4b4a3b24398b292b1b291b921b980b480b940b340b24082403240b19842b69286b984b062b291b4808270427021706420b0a860a8b19842969286b9a3b4a37083a043b062b2918270b3a860a8b198a397a094b9a3a793879390839873)) = box10458_11_gram15_run0 := by decide +kernel

private def box10458_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram15_run0.bind (run row10458Orientation.signs 16 0x829692b4b4a3b24398b292b1b291b921b980b480b940b340b24082403240b198))).map Grid.toRows)
private def box10458_11_gram15_run32 : Option (Grid 12) := box10458_11_gram15_run32Rows.map Grid.ofRows
private theorem box10458_11_gram15_run32_eq : (box10458_11_gram15_run0.bind (run row10458Orientation.signs 16 0x829692b4b4a3b24398b292b1b291b921b980b480b940b340b24082403240b198)) = box10458_11_gram15_run32 := by decide +kernel

private theorem box10458_11_gram15_run : box10458_11_gram14_left.bind (run row10458Orientation.signs 48 0x829692b4b4a3b24398b292b1b291b921b980b480b940b340b24082403240b19842b69286b984b062b291b4808270427021706420b0a860a8b19842969286b9a3b4a37083a043b062b2918270b3a860a8b198a397a094b9a3a793879390839873) = box10458_11_gram15_run32 :=
  run_from_eq row10458Orientation.signs 32 16 0x829692b4b4a3b24398b292b1b291b921b980b480b940b340b24082403240b19842b69286b984b062b291b4808270427021706420b0a860a8b19842969286b9a3b4a37083a043b062b2918270b3a860a8b198a397a094b9a3a793879390839873 box10458_11_gram15_run0_eq (box10458_11_gram15_run32_eq)

def box10458_11_gram15 : Tree 12 := .close 48 0x829692b4b4a3b24398b292b1b291b921b980b480b940b340b24082403240b19842b69286b984b062b291b4808270427021706420b0a860a8b19842969286b9a3b4a37083a043b062b2918270b3a860a8b198a397a094b9a3a793879390839873
private theorem box10458_11_gram15_checked : box10458_11_gram15.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box10458_11_gram15_run (by decide +kernel)

private def box10458_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram14_right.bind (run row10458Orientation.signs 8 0x90b8b9a898a4a843904343a9a3949073))).map Grid.toRows)
private def box10458_11_gram16_run0 : Option (Grid 12) := box10458_11_gram16_run0Rows.map Grid.ofRows
private theorem box10458_11_gram16_run0_eq : (box10458_11_gram14_right.bind (run row10458Orientation.signs 8 0x90b8b9a898a4a843904343a9a3949073)) = box10458_11_gram16_run0 := by decide +kernel

private theorem box10458_11_gram16_run : box10458_11_gram14_right.bind (run row10458Orientation.signs 8 0x90b8b9a898a4a843904343a9a3949073) = box10458_11_gram16_run0 :=
  box10458_11_gram16_run0_eq

def box10458_11_gram16 : Tree 12 := .close 8 0x90b8b9a898a4a843904343a9a3949073
private theorem box10458_11_gram16_checked : box10458_11_gram16.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box10458_11_gram16_run (by decide +kernel)

def box10458_11_gram14 : Tree 12 := .split 24 0xb062b29192868743704343808270b19882b6b9a3b291803142702170b9a8b3a860a8b198a39771839873874381434380 3 9 (-116366181508917) box10458_11_gram15 box10458_11_gram16
private theorem box10458_11_gram14_checked : box10458_11_gram14.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box10458_11_gram14_run box10458_11_gram14_left_eq box10458_11_gram14_right_eq box10458_11_gram15_checked box10458_11_gram16_checked

private def box10458_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram13_right.bind (run row10458Orientation.signs 2 0x90739043))).map Grid.toRows)
private def box10458_11_gram17_run0 : Option (Grid 12) := box10458_11_gram17_run0Rows.map Grid.ofRows
private theorem box10458_11_gram17_run0_eq : (box10458_11_gram13_right.bind (run row10458Orientation.signs 2 0x90739043)) = box10458_11_gram17_run0 := by decide +kernel

private theorem box10458_11_gram17_run : box10458_11_gram13_right.bind (run row10458Orientation.signs 2 0x90739043) = box10458_11_gram17_run0 :=
  box10458_11_gram17_run0_eq

def box10458_11_gram17 : Tree 12 := .close 2 0x90739043
private theorem box10458_11_gram17_checked : box10458_11_gram17.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box10458_11_gram17_run (by decide +kernel)

def box10458_11_gram13 : Tree 12 := .split 34 0xb184b084b4a3b9a8b3a8a397b0a6a09490739840a740a04380437043a0428291824190414380427021709840874060a8a097a384a0844083907398438143804370434031 3 9 (-106077981028177) box10458_11_gram14 box10458_11_gram17
private theorem box10458_11_gram13_checked : box10458_11_gram13.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box10458_11_gram13_run box10458_11_gram13_left_eq box10458_11_gram13_right_eq box10458_11_gram14_checked box10458_11_gram17_checked

private def box10458_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram12_right.bind (run row10458Orientation.signs 6 0x874387408143704390414031))).map Grid.toRows)
private def box10458_11_gram18_run0 : Option (Grid 12) := box10458_11_gram18_run0Rows.map Grid.ofRows
private theorem box10458_11_gram18_run0_eq : (box10458_11_gram12_right.bind (run row10458Orientation.signs 6 0x874387408143704390414031)) = box10458_11_gram18_run0 := by decide +kernel

private theorem box10458_11_gram18_run : box10458_11_gram12_right.bind (run row10458Orientation.signs 6 0x874387408143704390414031) = box10458_11_gram18_run0 :=
  box10458_11_gram18_run0_eq

private def box10458_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram18_run0 0 0 3 9 (-106077981028177) false).map Grid.toRows)
private def box10458_11_gram18_left : Option (Grid 12) := box10458_11_gram18_leftRows.map Grid.ofRows
private theorem box10458_11_gram18_left_eq : splitChild? row10458Orientation.signs box10458_11_gram18_run0 0 0 3 9 (-106077981028177) false = box10458_11_gram18_left := by decide +kernel

private def box10458_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram18_run0 0 0 3 9 (-106077981028177) true).map Grid.toRows)
private def box10458_11_gram18_right : Option (Grid 12) := box10458_11_gram18_rightRows.map Grid.ofRows
private theorem box10458_11_gram18_right_eq : splitChild? row10458Orientation.signs box10458_11_gram18_run0 0 0 3 9 (-106077981028177) true = box10458_11_gram18_right := by decide +kernel

private def box10458_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram18_left.bind (run row10458Orientation.signs 21 0xa183a741b3a860a8a397a183a043a741a397a183a741a341a041a183a341a397a7417183a19887939873))).map Grid.toRows)
private def box10458_11_gram19_run0 : Option (Grid 12) := box10458_11_gram19_run0Rows.map Grid.ofRows
private theorem box10458_11_gram19_run0_eq : (box10458_11_gram18_left.bind (run row10458Orientation.signs 21 0xa183a741b3a860a8a397a183a043a741a397a183a741a341a041a183a341a397a7417183a19887939873)) = box10458_11_gram19_run0 := by decide +kernel

private theorem box10458_11_gram19_run : box10458_11_gram18_left.bind (run row10458Orientation.signs 21 0xa183a741b3a860a8a397a183a043a741a397a183a741a341a041a183a341a397a7417183a19887939873) = box10458_11_gram19_run0 :=
  box10458_11_gram19_run0_eq

private def box10458_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram19_run0 0 0 3 4 (87303557903026) false).map Grid.toRows)
private def box10458_11_gram19_left : Option (Grid 12) := box10458_11_gram19_leftRows.map Grid.ofRows
private theorem box10458_11_gram19_left_eq : splitChild? row10458Orientation.signs box10458_11_gram19_run0 0 0 3 4 (87303557903026) false = box10458_11_gram19_left := by decide +kernel

private def box10458_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram19_run0 0 0 3 4 (87303557903026) true).map Grid.toRows)
private def box10458_11_gram19_right : Option (Grid 12) := box10458_11_gram19_rightRows.map Grid.ofRows
private theorem box10458_11_gram19_right_eq : splitChild? row10458Orientation.signs box10458_11_gram19_run0 0 0 3 4 (87303557903026) true = box10458_11_gram19_right := by decide +kernel

private def box10458_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram19_left.bind (run row10458Orientation.signs 28 0xb27182718231b198b084b9a3b4a3a7418241427032702170b3a8a397b0a6b184b4a371839873a74387438143a043804370435043a3414031))).map Grid.toRows)
private def box10458_11_gram20_run0 : Option (Grid 12) := box10458_11_gram20_run0Rows.map Grid.ofRows
private theorem box10458_11_gram20_run0_eq : (box10458_11_gram19_left.bind (run row10458Orientation.signs 28 0xb27182718231b198b084b9a3b4a3a7418241427032702170b3a8a397b0a6b184b4a371839873a74387438143a043804370435043a3414031)) = box10458_11_gram20_run0 := by decide +kernel

private theorem box10458_11_gram20_run : box10458_11_gram19_left.bind (run row10458Orientation.signs 28 0xb27182718231b198b084b9a3b4a3a7418241427032702170b3a8a397b0a6b184b4a371839873a74387438143a043804370435043a3414031) = box10458_11_gram20_run0 :=
  box10458_11_gram20_run0_eq

private def box10458_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram20_run0 0 0 3 9 (-116366181508917) false).map Grid.toRows)
private def box10458_11_gram20_left : Option (Grid 12) := box10458_11_gram20_leftRows.map Grid.ofRows
private theorem box10458_11_gram20_left_eq : splitChild? row10458Orientation.signs box10458_11_gram20_run0 0 0 3 9 (-116366181508917) false = box10458_11_gram20_left := by decide +kernel

private def box10458_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram20_run0 0 0 3 9 (-116366181508917) true).map Grid.toRows)
private def box10458_11_gram20_right : Option (Grid 12) := box10458_11_gram20_rightRows.map Grid.ofRows
private theorem box10458_11_gram20_right_eq : splitChild? row10458Orientation.signs box10458_11_gram20_run0 0 0 3 9 (-116366181508917) true = box10458_11_gram20_right := by decide +kernel

private def box10458_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram20_left.bind (run row10458Orientation.signs 13 0x928682b654a0b2989286b9a3a0438270b3a8a39782b687939873))).map Grid.toRows)
private def box10458_11_gram21_run0 : Option (Grid 12) := box10458_11_gram21_run0Rows.map Grid.ofRows
private theorem box10458_11_gram21_run0_eq : (box10458_11_gram20_left.bind (run row10458Orientation.signs 13 0x928682b654a0b2989286b9a3a0438270b3a8a39782b687939873)) = box10458_11_gram21_run0 := by decide +kernel

private theorem box10458_11_gram21_run : box10458_11_gram20_left.bind (run row10458Orientation.signs 13 0x928682b654a0b2989286b9a3a0438270b3a8a39782b687939873) = box10458_11_gram21_run0 :=
  box10458_11_gram21_run0_eq

private def box10458_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram21_run0 0 0 3 4 (81389637744551) false).map Grid.toRows)
private def box10458_11_gram21_left : Option (Grid 12) := box10458_11_gram21_leftRows.map Grid.ofRows
private theorem box10458_11_gram21_left_eq : splitChild? row10458Orientation.signs box10458_11_gram21_run0 0 0 3 4 (81389637744551) false = box10458_11_gram21_left := by decide +kernel

private def box10458_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram21_run0 0 0 3 4 (81389637744551) true).map Grid.toRows)
private def box10458_11_gram21_right : Option (Grid 12) := box10458_11_gram21_rightRows.map Grid.ofRows
private theorem box10458_11_gram21_right_eq : splitChild? row10458Orientation.signs box10458_11_gram21_run0 0 0 3 4 (81389637744551) true = box10458_11_gram21_right := by decide +kernel

private def box10458_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram21_left.bind (run row10458Orientation.signs 32 0x829692b4b9a4b4a3b24342b0b480b340b2408240324042b6b984b043b062b4806420b29842969286b062b291827042702170b0a860a8b19891a4b9a3b4a398738743a143a04380437043a3414031))).map Grid.toRows)
private def box10458_11_gram22_run0 : Option (Grid 12) := box10458_11_gram22_run0Rows.map Grid.ofRows
private theorem box10458_11_gram22_run0_eq : (box10458_11_gram21_left.bind (run row10458Orientation.signs 32 0x829692b4b9a4b4a3b24342b0b480b340b2408240324042b6b984b043b062b4806420b29842969286b062b291827042702170b0a860a8b19891a4b9a3b4a398738743a143a04380437043a3414031)) = box10458_11_gram22_run0 := by decide +kernel

private def box10458_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram22_run0.bind (run row10458Orientation.signs 7 0x829692b4b9a4b4a3b24342b0b480))).map Grid.toRows)
private def box10458_11_gram22_run32 : Option (Grid 12) := box10458_11_gram22_run32Rows.map Grid.ofRows
private theorem box10458_11_gram22_run32_eq : (box10458_11_gram22_run0.bind (run row10458Orientation.signs 7 0x829692b4b9a4b4a3b24342b0b480)) = box10458_11_gram22_run32 := by decide +kernel

private theorem box10458_11_gram22_run : box10458_11_gram21_left.bind (run row10458Orientation.signs 39 0x829692b4b9a4b4a3b24342b0b480b340b2408240324042b6b984b043b062b4806420b29842969286b062b291827042702170b0a860a8b19891a4b9a3b4a398738743a143a04380437043a3414031) = box10458_11_gram22_run32 :=
  run_from_eq row10458Orientation.signs 32 7 0x829692b4b9a4b4a3b24342b0b480b340b2408240324042b6b984b043b062b4806420b29842969286b062b291827042702170b0a860a8b19891a4b9a3b4a398738743a143a04380437043a3414031 box10458_11_gram22_run0_eq (box10458_11_gram22_run32_eq)

def box10458_11_gram22 : Tree 12 := .close 39 0x829692b4b9a4b4a3b24342b0b480b340b2408240324042b6b984b043b062b4806420b29842969286b062b291827042702170b0a860a8b19891a4b9a3b4a398738743a143a04380437043a3414031
private theorem box10458_11_gram22_checked : box10458_11_gram22.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box10458_11_gram22_run (by decide +kernel)

private def box10458_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram21_right.bind (run row10458Orientation.signs 20 0xa0b8b052a840a0b8b0a8507454a3b06254a060a8b2985397a394a094957474939043804350434031))).map Grid.toRows)
private def box10458_11_gram23_run0 : Option (Grid 12) := box10458_11_gram23_run0Rows.map Grid.ofRows
private theorem box10458_11_gram23_run0_eq : (box10458_11_gram21_right.bind (run row10458Orientation.signs 20 0xa0b8b052a840a0b8b0a8507454a3b06254a060a8b2985397a394a094957474939043804350434031)) = box10458_11_gram23_run0 := by decide +kernel

private theorem box10458_11_gram23_run : box10458_11_gram21_right.bind (run row10458Orientation.signs 20 0xa0b8b052a840a0b8b0a8507454a3b06254a060a8b2985397a394a094957474939043804350434031) = box10458_11_gram23_run0 :=
  box10458_11_gram23_run0_eq

def box10458_11_gram23 : Tree 12 := .close 20 0xa0b8b052a840a0b8b0a8507454a3b06254a060a8b2985397a394a094957474939043804350434031
private theorem box10458_11_gram23_checked : box10458_11_gram23.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box10458_11_gram23_run (by decide +kernel)

def box10458_11_gram21 : Tree 12 := .split 13 0x928682b654a0b2989286b9a3a0438270b3a8a39782b687939873 3 4 (81389637744551) box10458_11_gram22 box10458_11_gram23
private theorem box10458_11_gram21_checked : box10458_11_gram21.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box10458_11_gram21_run box10458_11_gram21_left_eq box10458_11_gram21_right_eq box10458_11_gram22_checked box10458_11_gram23_checked

private def box10458_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram20_right.bind (run row10458Orientation.signs 6 0x429692868270b3a8a39782b6))).map Grid.toRows)
private def box10458_11_gram24_run0 : Option (Grid 12) := box10458_11_gram24_run0Rows.map Grid.ofRows
private theorem box10458_11_gram24_run0_eq : (box10458_11_gram20_right.bind (run row10458Orientation.signs 6 0x429692868270b3a8a39782b6)) = box10458_11_gram24_run0 := by decide +kernel

private theorem box10458_11_gram24_run : box10458_11_gram20_right.bind (run row10458Orientation.signs 6 0x429692868270b3a8a39782b6) = box10458_11_gram24_run0 :=
  box10458_11_gram24_run0_eq

private def box10458_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram24_run0 0 0 3 4 (81389637744551) false).map Grid.toRows)
private def box10458_11_gram24_left : Option (Grid 12) := box10458_11_gram24_leftRows.map Grid.ofRows
private theorem box10458_11_gram24_left_eq : splitChild? row10458Orientation.signs box10458_11_gram24_run0 0 0 3 4 (81389637744551) false = box10458_11_gram24_left := by decide +kernel

private def box10458_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram24_run0 0 0 3 4 (81389637744551) true).map Grid.toRows)
private def box10458_11_gram24_right : Option (Grid 12) := box10458_11_gram24_rightRows.map Grid.ofRows
private theorem box10458_11_gram24_right_eq : splitChild? row10458Orientation.signs box10458_11_gram24_run0 0 0 3 4 (81389637744551) true = box10458_11_gram24_right := by decide +kernel

private def box10458_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram24_left.bind (run row10458Orientation.signs 32 0xa230a0b8a2b632b5b0845374b4a354a3b2a3a253a843a243a043b062b29154a0427021703240b3a860a8b198539791a4a3949574b9a3749398738743a1438143a04380437043a3414031))).map Grid.toRows)
private def box10458_11_gram25_run0 : Option (Grid 12) := box10458_11_gram25_run0Rows.map Grid.ofRows
private theorem box10458_11_gram25_run0_eq : (box10458_11_gram24_left.bind (run row10458Orientation.signs 32 0xa230a0b8a2b632b5b0845374b4a354a3b2a3a253a843a243a043b062b29154a0427021703240b3a860a8b198539791a4a3949574b9a3749398738743a1438143a04380437043a3414031)) = box10458_11_gram25_run0 := by decide +kernel

private def box10458_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram25_run0.bind (run row10458Orientation.signs 5 0xa230a0b8a2b632b5b084))).map Grid.toRows)
private def box10458_11_gram25_run32 : Option (Grid 12) := box10458_11_gram25_run32Rows.map Grid.ofRows
private theorem box10458_11_gram25_run32_eq : (box10458_11_gram25_run0.bind (run row10458Orientation.signs 5 0xa230a0b8a2b632b5b084)) = box10458_11_gram25_run32 := by decide +kernel

private theorem box10458_11_gram25_run : box10458_11_gram24_left.bind (run row10458Orientation.signs 37 0xa230a0b8a2b632b5b0845374b4a354a3b2a3a253a843a243a043b062b29154a0427021703240b3a860a8b198539791a4a3949574b9a3749398738743a1438143a04380437043a3414031) = box10458_11_gram25_run32 :=
  run_from_eq row10458Orientation.signs 32 5 0xa230a0b8a2b632b5b0845374b4a354a3b2a3a253a843a243a043b062b29154a0427021703240b3a860a8b198539791a4a3949574b9a3749398738743a1438143a04380437043a3414031 box10458_11_gram25_run0_eq (box10458_11_gram25_run32_eq)

def box10458_11_gram25 : Tree 12 := .close 37 0xa230a0b8a2b632b5b0845374b4a354a3b2a3a253a843a243a043b062b29154a0427021703240b3a860a8b198539791a4a3949574b9a3749398738743a1438143a04380437043a3414031
private theorem box10458_11_gram25_checked : box10458_11_gram25.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box10458_11_gram25_run (by decide +kernel)

private def box10458_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram24_right.bind (run row10458Orientation.signs 32 0xb084b052b4a0b480b240a0b842b6507454a3b243b043b052b48032406420b2984296928653745074b05254a05340b29882b65074b2a3a24354a082704270324074a9b0a860a8b9a3b4a3a79398738743a043804370435043a3414031))).map Grid.toRows)
private def box10458_11_gram26_run0 : Option (Grid 12) := box10458_11_gram26_run0Rows.map Grid.ofRows
private theorem box10458_11_gram26_run0_eq : (box10458_11_gram24_right.bind (run row10458Orientation.signs 32 0xb084b052b4a0b480b240a0b842b6507454a3b243b043b052b48032406420b2984296928653745074b05254a05340b29882b65074b2a3a24354a082704270324074a9b0a860a8b9a3b4a3a79398738743a043804370435043a3414031)) = box10458_11_gram26_run0 := by decide +kernel

private def box10458_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram26_run0.bind (run row10458Orientation.signs 14 0xb084b052b4a0b480b240a0b842b6507454a3b243b043b052b4803240))).map Grid.toRows)
private def box10458_11_gram26_run32 : Option (Grid 12) := box10458_11_gram26_run32Rows.map Grid.ofRows
private theorem box10458_11_gram26_run32_eq : (box10458_11_gram26_run0.bind (run row10458Orientation.signs 14 0xb084b052b4a0b480b240a0b842b6507454a3b243b043b052b4803240)) = box10458_11_gram26_run32 := by decide +kernel

private theorem box10458_11_gram26_run : box10458_11_gram24_right.bind (run row10458Orientation.signs 46 0xb084b052b4a0b480b240a0b842b6507454a3b243b043b052b48032406420b2984296928653745074b05254a05340b29882b65074b2a3a24354a082704270324074a9b0a860a8b9a3b4a3a79398738743a043804370435043a3414031) = box10458_11_gram26_run32 :=
  run_from_eq row10458Orientation.signs 32 14 0xb084b052b4a0b480b240a0b842b6507454a3b243b043b052b48032406420b2984296928653745074b05254a05340b29882b65074b2a3a24354a082704270324074a9b0a860a8b9a3b4a3a79398738743a043804370435043a3414031 box10458_11_gram26_run0_eq (box10458_11_gram26_run32_eq)

def box10458_11_gram26 : Tree 12 := .close 46 0xb084b052b4a0b480b240a0b842b6507454a3b243b043b052b48032406420b2984296928653745074b05254a05340b29882b65074b2a3a24354a082704270324074a9b0a860a8b9a3b4a3a79398738743a043804370435043a3414031
private theorem box10458_11_gram26_checked : box10458_11_gram26.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box10458_11_gram26_run (by decide +kernel)

def box10458_11_gram24 : Tree 12 := .split 6 0x429692868270b3a8a39782b6 3 4 (81389637744551) box10458_11_gram25 box10458_11_gram26
private theorem box10458_11_gram24_checked : box10458_11_gram24.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box10458_11_gram24_run box10458_11_gram24_left_eq box10458_11_gram24_right_eq box10458_11_gram25_checked box10458_11_gram26_checked

def box10458_11_gram20 : Tree 12 := .split 28 0xb27182718231b198b084b9a3b4a3a7418241427032702170b3a8a397b0a6b184b4a371839873a74387438143a043804370435043a3414031 3 9 (-116366181508917) box10458_11_gram21 box10458_11_gram24
private theorem box10458_11_gram20_checked : box10458_11_gram20.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box10458_11_gram20_run box10458_11_gram20_left_eq box10458_11_gram20_right_eq box10458_11_gram21_checked box10458_11_gram24_checked

private def box10458_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram19_right.bind (run row10458Orientation.signs 25 0x4271213082733290927690a4b084b4a37693a04363bab3a8a397b0a6a74160a8b183718387438143a04390438043a3414031))).map Grid.toRows)
private def box10458_11_gram27_run0 : Option (Grid 12) := box10458_11_gram27_run0Rows.map Grid.ofRows
private theorem box10458_11_gram27_run0_eq : (box10458_11_gram19_right.bind (run row10458Orientation.signs 25 0x4271213082733290927690a4b084b4a37693a04363bab3a8a397b0a6a74160a8b183718387438143a04390438043a3414031)) = box10458_11_gram27_run0 := by decide +kernel

private theorem box10458_11_gram27_run : box10458_11_gram19_right.bind (run row10458Orientation.signs 25 0x4271213082733290927690a4b084b4a37693a04363bab3a8a397b0a6a74160a8b183718387438143a04390438043a3414031) = box10458_11_gram27_run0 :=
  box10458_11_gram27_run0_eq

private def box10458_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram27_run0 0 0 3 9 (-116366181508917) false).map Grid.toRows)
private def box10458_11_gram27_left : Option (Grid 12) := box10458_11_gram27_leftRows.map Grid.ofRows
private theorem box10458_11_gram27_left_eq : splitChild? row10458Orientation.signs box10458_11_gram27_run0 0 0 3 9 (-116366181508917) false = box10458_11_gram27_left := by decide +kernel

private def box10458_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram27_run0 0 0 3 9 (-116366181508917) true).map Grid.toRows)
private def box10458_11_gram27_right : Option (Grid 12) := box10458_11_gram27_rightRows.map Grid.ofRows
private theorem box10458_11_gram27_right_eq : splitChild? row10458Orientation.signs box10458_11_gram27_run0 0 0 3 9 (-116366181508917) true = box10458_11_gram27_right := by decide +kernel

private def box10458_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram27_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_11_gram28_run0 : Option (Grid 12) := box10458_11_gram28_run0Rows.map Grid.ofRows
private theorem box10458_11_gram28_run0_eq : (box10458_11_gram27_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_11_gram28_run0 := by decide +kernel

private theorem box10458_11_gram28_run : box10458_11_gram27_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_11_gram28_run0 :=
  box10458_11_gram28_run0_eq

def box10458_11_gram28 : Tree 12 := .close 1 0x9043
private theorem box10458_11_gram28_checked : box10458_11_gram28.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box10458_11_gram28_run (by decide +kernel)

private def box10458_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram27_right.bind (run row10458Orientation.signs 28 0x3290928682712130329082b69286b271b7912130b19882b691a490a4b9a37183a143a043b2718271b3a8b198a397b9a38793987382313290))).map Grid.toRows)
private def box10458_11_gram29_run0 : Option (Grid 12) := box10458_11_gram29_run0Rows.map Grid.ofRows
private theorem box10458_11_gram29_run0_eq : (box10458_11_gram27_right.bind (run row10458Orientation.signs 28 0x3290928682712130329082b69286b271b7912130b19882b691a490a4b9a37183a143a043b2718271b3a8b198a397b9a38793987382313290)) = box10458_11_gram29_run0 := by decide +kernel

private theorem box10458_11_gram29_run : box10458_11_gram27_right.bind (run row10458Orientation.signs 28 0x3290928682712130329082b69286b271b7912130b19882b691a490a4b9a37183a143a043b2718271b3a8b198a397b9a38793987382313290) = box10458_11_gram29_run0 :=
  box10458_11_gram29_run0_eq

private def box10458_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram29_run0 0 0 3 4 (93217478061500) false).map Grid.toRows)
private def box10458_11_gram29_left : Option (Grid 12) := box10458_11_gram29_leftRows.map Grid.ofRows
private theorem box10458_11_gram29_left_eq : splitChild? row10458Orientation.signs box10458_11_gram29_run0 0 0 3 4 (93217478061500) false = box10458_11_gram29_left := by decide +kernel

private def box10458_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram29_run0 0 0 3 4 (93217478061500) true).map Grid.toRows)
private def box10458_11_gram29_right : Option (Grid 12) := box10458_11_gram29_rightRows.map Grid.ofRows
private theorem box10458_11_gram29_right_eq : splitChild? row10458Orientation.signs box10458_11_gram29_run0 0 0 3 4 (93217478061500) true = box10458_11_gram29_right := by decide +kernel

private def box10458_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram29_left.bind (run row10458Orientation.signs 29 0xa0b4b062b480b240a0b842b6b062b271b4a0b480427021307043b062b791b2713290b0a8b1987183987387438143a04390438043a34140312130))).map Grid.toRows)
private def box10458_11_gram30_run0 : Option (Grid 12) := box10458_11_gram30_run0Rows.map Grid.ofRows
private theorem box10458_11_gram30_run0_eq : (box10458_11_gram29_left.bind (run row10458Orientation.signs 29 0xa0b4b062b480b240a0b842b6b062b271b4a0b480427021307043b062b791b2713290b0a8b1987183987387438143a04390438043a34140312130)) = box10458_11_gram30_run0 := by decide +kernel

private theorem box10458_11_gram30_run : box10458_11_gram29_left.bind (run row10458Orientation.signs 29 0xa0b4b062b480b240a0b842b6b062b271b4a0b480427021307043b062b791b2713290b0a8b1987183987387438143a04390438043a34140312130) = box10458_11_gram30_run0 :=
  box10458_11_gram30_run0_eq

def box10458_11_gram30 : Tree 12 := .close 29 0xa0b4b062b480b240a0b842b6b062b271b4a0b480427021307043b062b791b2713290b0a8b1987183987387438143a04390438043a34140312130
private theorem box10458_11_gram30_checked : box10458_11_gram30.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box10458_11_gram30_run (by decide +kernel)

private def box10458_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram29_right.bind (run row10458Orientation.signs 32 0xb05454a350a2b052a3425342a042504254b0a2b042b0b4a0b2a042a0ba80b480a840a340a240a0b8b0a850747043b062b271423154a03290a840a0b8b0a8b19891a4a094b9a37493718398438743a1438143a043904380435043b062b271a34140312130))).map Grid.toRows)
private def box10458_11_gram31_run0 : Option (Grid 12) := box10458_11_gram31_run0Rows.map Grid.ofRows
private theorem box10458_11_gram31_run0_eq : (box10458_11_gram29_right.bind (run row10458Orientation.signs 32 0xb05454a350a2b052a3425342a042504254b0a2b042b0b4a0b2a042a0ba80b480a840a340a240a0b8b0a850747043b062b271423154a03290a840a0b8b0a8b19891a4a094b9a37493718398438743a1438143a043904380435043b062b271a34140312130)) = box10458_11_gram31_run0 := by decide +kernel

private def box10458_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram31_run0.bind (run row10458Orientation.signs 18 0xb05454a350a2b052a3425342a042504254b0a2b042b0b4a0b2a042a0ba80b480a840a340))).map Grid.toRows)
private def box10458_11_gram31_run32 : Option (Grid 12) := box10458_11_gram31_run32Rows.map Grid.ofRows
private theorem box10458_11_gram31_run32_eq : (box10458_11_gram31_run0.bind (run row10458Orientation.signs 18 0xb05454a350a2b052a3425342a042504254b0a2b042b0b4a0b2a042a0ba80b480a840a340)) = box10458_11_gram31_run32 := by decide +kernel

private theorem box10458_11_gram31_run : box10458_11_gram29_right.bind (run row10458Orientation.signs 50 0xb05454a350a2b052a3425342a042504254b0a2b042b0b4a0b2a042a0ba80b480a840a340a240a0b8b0a850747043b062b271423154a03290a840a0b8b0a8b19891a4a094b9a37493718398438743a1438143a043904380435043b062b271a34140312130) = box10458_11_gram31_run32 :=
  run_from_eq row10458Orientation.signs 32 18 0xb05454a350a2b052a3425342a042504254b0a2b042b0b4a0b2a042a0ba80b480a840a340a240a0b8b0a850747043b062b271423154a03290a840a0b8b0a8b19891a4a094b9a37493718398438743a1438143a043904380435043b062b271a34140312130 box10458_11_gram31_run0_eq (box10458_11_gram31_run32_eq)

def box10458_11_gram31 : Tree 12 := .close 50 0xb05454a350a2b052a3425342a042504254b0a2b042b0b4a0b2a042a0ba80b480a840a340a240a0b8b0a850747043b062b271423154a03290a840a0b8b0a8b19891a4a094b9a37493718398438743a1438143a043904380435043b062b271a34140312130
private theorem box10458_11_gram31_checked : box10458_11_gram31.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box10458_11_gram31_run (by decide +kernel)

def box10458_11_gram29 : Tree 12 := .split 28 0x3290928682712130329082b69286b271b7912130b19882b691a490a4b9a37183a143a043b2718271b3a8b198a397b9a38793987382313290 3 4 (93217478061500) box10458_11_gram30 box10458_11_gram31
private theorem box10458_11_gram29_checked : box10458_11_gram29.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box10458_11_gram29_run box10458_11_gram29_left_eq box10458_11_gram29_right_eq box10458_11_gram30_checked box10458_11_gram31_checked

def box10458_11_gram27 : Tree 12 := .split 25 0x4271213082733290927690a4b084b4a37693a04363bab3a8a397b0a6a74160a8b183718387438143a04390438043a3414031 3 9 (-116366181508917) box10458_11_gram28 box10458_11_gram29
private theorem box10458_11_gram27_checked : box10458_11_gram27.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box10458_11_gram27_run box10458_11_gram27_left_eq box10458_11_gram27_right_eq box10458_11_gram28_checked box10458_11_gram29_checked

def box10458_11_gram19 : Tree 12 := .split 21 0xa183a741b3a860a8a397a183a043a741a397a183a741a341a041a183a341a397a7417183a19887939873 3 4 (87303557903026) box10458_11_gram20 box10458_11_gram27
private theorem box10458_11_gram19_checked : box10458_11_gram19.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box10458_11_gram19_run box10458_11_gram19_left_eq box10458_11_gram19_right_eq box10458_11_gram20_checked box10458_11_gram27_checked

private def box10458_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram18_right.bind (run row10458Orientation.signs 9 0x8273a04132902130a1983297987390739031))).map Grid.toRows)
private def box10458_11_gram32_run0 : Option (Grid 12) := box10458_11_gram32_run0Rows.map Grid.ofRows
private theorem box10458_11_gram32_run0_eq : (box10458_11_gram18_right.bind (run row10458Orientation.signs 9 0x8273a04132902130a1983297987390739031)) = box10458_11_gram32_run0 := by decide +kernel

private theorem box10458_11_gram32_run : box10458_11_gram18_right.bind (run row10458Orientation.signs 9 0x8273a04132902130a1983297987390739031) = box10458_11_gram32_run0 :=
  box10458_11_gram32_run0_eq

private def box10458_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram32_run0 0 0 3 4 (87303557903026) false).map Grid.toRows)
private def box10458_11_gram32_left : Option (Grid 12) := box10458_11_gram32_leftRows.map Grid.ofRows
private theorem box10458_11_gram32_left_eq : splitChild? row10458Orientation.signs box10458_11_gram32_run0 0 0 3 4 (87303557903026) false = box10458_11_gram32_left := by decide +kernel

private def box10458_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram32_run0 0 0 3 4 (87303557903026) true).map Grid.toRows)
private def box10458_11_gram32_right : Option (Grid 12) := box10458_11_gram32_rightRows.map Grid.ofRows
private theorem box10458_11_gram32_right_eq : splitChild? row10458Orientation.signs box10458_11_gram32_run0 0 0 3 4 (87303557903026) true = box10458_11_gram32_right := by decide +kernel

private def box10458_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram32_left.bind (run row10458Orientation.signs 17 0x1093914343a993a4a394a341a397a197a741a140a098718398739073874370434031))).map Grid.toRows)
private def box10458_11_gram33_run0 : Option (Grid 12) := box10458_11_gram33_run0Rows.map Grid.ofRows
private theorem box10458_11_gram33_run0_eq : (box10458_11_gram32_left.bind (run row10458Orientation.signs 17 0x1093914343a993a4a394a341a397a197a741a140a098718398739073874370434031)) = box10458_11_gram33_run0 := by decide +kernel

private theorem box10458_11_gram33_run : box10458_11_gram32_left.bind (run row10458Orientation.signs 17 0x1093914343a993a4a394a341a397a197a741a140a098718398739073874370434031) = box10458_11_gram33_run0 :=
  box10458_11_gram33_run0_eq

def box10458_11_gram33 : Tree 12 := .close 17 0x1093914343a993a4a394a341a397a197a741a140a098718398739073874370434031
private theorem box10458_11_gram33_checked : box10458_11_gram33.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box10458_11_gram33_run (by decide +kernel)

private def box10458_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram32_right.bind (run row10458Orientation.signs 22 0xb084b0a6b184b4a3a043a341b3a860a8a397a197a043a741a3418231a198a098718398738743814380434031))).map Grid.toRows)
private def box10458_11_gram34_run0 : Option (Grid 12) := box10458_11_gram34_run0Rows.map Grid.ofRows
private theorem box10458_11_gram34_run0_eq : (box10458_11_gram32_right.bind (run row10458Orientation.signs 22 0xb084b0a6b184b4a3a043a341b3a860a8a397a197a043a741a3418231a198a098718398738743814380434031)) = box10458_11_gram34_run0 := by decide +kernel

private theorem box10458_11_gram34_run : box10458_11_gram32_right.bind (run row10458Orientation.signs 22 0xb084b0a6b184b4a3a043a341b3a860a8a397a197a043a741a3418231a198a098718398738743814380434031) = box10458_11_gram34_run0 :=
  box10458_11_gram34_run0_eq

private def box10458_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram34_run0 0 0 3 9 (-95789780547438) false).map Grid.toRows)
private def box10458_11_gram34_left : Option (Grid 12) := box10458_11_gram34_leftRows.map Grid.ofRows
private theorem box10458_11_gram34_left_eq : splitChild? row10458Orientation.signs box10458_11_gram34_run0 0 0 3 9 (-95789780547438) false = box10458_11_gram34_left := by decide +kernel

private def box10458_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram34_run0 0 0 3 9 (-95789780547438) true).map Grid.toRows)
private def box10458_11_gram34_right : Option (Grid 12) := box10458_11_gram34_rightRows.map Grid.ofRows
private theorem box10458_11_gram34_right_eq : splitChild? row10458Orientation.signs box10458_11_gram34_run0 0 0 3 9 (-95789780547438) true = box10458_11_gram34_right := by decide +kernel

private def box10458_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram34_left.bind (run row10458Orientation.signs 17 0x82b6b2713290213090a4b7937183a0433290b3a8b198a397b9a38793709398739031))).map Grid.toRows)
private def box10458_11_gram35_run0 : Option (Grid 12) := box10458_11_gram35_run0Rows.map Grid.ofRows
private theorem box10458_11_gram35_run0_eq : (box10458_11_gram34_left.bind (run row10458Orientation.signs 17 0x82b6b2713290213090a4b7937183a0433290b3a8b198a397b9a38793709398739031)) = box10458_11_gram35_run0 := by decide +kernel

private theorem box10458_11_gram35_run : box10458_11_gram34_left.bind (run row10458Orientation.signs 17 0x82b6b2713290213090a4b7937183a0433290b3a8b198a397b9a38793709398739031) = box10458_11_gram35_run0 :=
  box10458_11_gram35_run0_eq

private def box10458_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram35_run0 0 0 3 4 (93217478061500) false).map Grid.toRows)
private def box10458_11_gram35_left : Option (Grid 12) := box10458_11_gram35_leftRows.map Grid.ofRows
private theorem box10458_11_gram35_left_eq : splitChild? row10458Orientation.signs box10458_11_gram35_run0 0 0 3 4 (93217478061500) false = box10458_11_gram35_left := by decide +kernel

private def box10458_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram35_run0 0 0 3 4 (93217478061500) true).map Grid.toRows)
private def box10458_11_gram35_right : Option (Grid 12) := box10458_11_gram35_rightRows.map Grid.ofRows
private theorem box10458_11_gram35_right_eq : splitChild? row10458Orientation.signs box10458_11_gram35_run0 0 0 3 4 (93217478061500) true = box10458_11_gram35_right := by decide +kernel

private def box10458_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram35_left.bind (run row10458Orientation.signs 32 0xa3b5b3a5b3a4a394b3845374b4a054a0ba80b480a840a340a0b85074b06254a05340b2a3a2433290427074a9b0a860a8928690a4a7939073a0438043704350438271a34140312130))).map Grid.toRows)
private def box10458_11_gram36_run0 : Option (Grid 12) := box10458_11_gram36_run0Rows.map Grid.ofRows
private theorem box10458_11_gram36_run0_eq : (box10458_11_gram35_left.bind (run row10458Orientation.signs 32 0xa3b5b3a5b3a4a394b3845374b4a054a0ba80b480a840a340a0b85074b06254a05340b2a3a2433290427074a9b0a860a8928690a4a7939073a0438043704350438271a34140312130)) = box10458_11_gram36_run0 := by decide +kernel

private def box10458_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram36_run0.bind (run row10458Orientation.signs 4 0xa3b5b3a5b3a4a394))).map Grid.toRows)
private def box10458_11_gram36_run32 : Option (Grid 12) := box10458_11_gram36_run32Rows.map Grid.ofRows
private theorem box10458_11_gram36_run32_eq : (box10458_11_gram36_run0.bind (run row10458Orientation.signs 4 0xa3b5b3a5b3a4a394)) = box10458_11_gram36_run32 := by decide +kernel

private theorem box10458_11_gram36_run : box10458_11_gram35_left.bind (run row10458Orientation.signs 36 0xa3b5b3a5b3a4a394b3845374b4a054a0ba80b480a840a340a0b85074b06254a05340b2a3a2433290427074a9b0a860a8928690a4a7939073a0438043704350438271a34140312130) = box10458_11_gram36_run32 :=
  run_from_eq row10458Orientation.signs 32 4 0xa3b5b3a5b3a4a394b3845374b4a054a0ba80b480a840a340a0b85074b06254a05340b2a3a2433290427074a9b0a860a8928690a4a7939073a0438043704350438271a34140312130 box10458_11_gram36_run0_eq (box10458_11_gram36_run32_eq)

def box10458_11_gram36 : Tree 12 := .close 36 0xa3b5b3a5b3a4a394b3845374b4a054a0ba80b480a840a340a0b85074b06254a05340b2a3a2433290427074a9b0a860a8928690a4a7939073a0438043704350438271a34140312130
private theorem box10458_11_gram36_checked : box10458_11_gram36.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box10458_11_gram36_run (by decide +kernel)

private def box10458_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram35_right.bind (run row10458Orientation.signs 30 0xb0a4b062b4a0b2a0ba80b480a840a240a0b8b062b27142313290a8402130b0a860a8b19891a490a4b9a3718398738743a1438143a0438043a3414031))).map Grid.toRows)
private def box10458_11_gram37_run0 : Option (Grid 12) := box10458_11_gram37_run0Rows.map Grid.ofRows
private theorem box10458_11_gram37_run0_eq : (box10458_11_gram35_right.bind (run row10458Orientation.signs 30 0xb0a4b062b4a0b2a0ba80b480a840a240a0b8b062b27142313290a8402130b0a860a8b19891a490a4b9a3718398738743a1438143a0438043a3414031)) = box10458_11_gram37_run0 := by decide +kernel

private theorem box10458_11_gram37_run : box10458_11_gram35_right.bind (run row10458Orientation.signs 30 0xb0a4b062b4a0b2a0ba80b480a840a240a0b8b062b27142313290a8402130b0a860a8b19891a490a4b9a3718398738743a1438143a0438043a3414031) = box10458_11_gram37_run0 :=
  box10458_11_gram37_run0_eq

def box10458_11_gram37 : Tree 12 := .close 30 0xb0a4b062b4a0b2a0ba80b480a840a240a0b8b062b27142313290a8402130b0a860a8b19891a490a4b9a3718398738743a1438143a0438043a3414031
private theorem box10458_11_gram37_checked : box10458_11_gram37.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box10458_11_gram37_run (by decide +kernel)

def box10458_11_gram35 : Tree 12 := .split 17 0x82b6b2713290213090a4b7937183a0433290b3a8b198a397b9a38793709398739031 3 4 (93217478061500) box10458_11_gram36 box10458_11_gram37
private theorem box10458_11_gram35_checked : box10458_11_gram35.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box10458_11_gram35_run box10458_11_gram35_left_eq box10458_11_gram35_right_eq box10458_11_gram36_checked box10458_11_gram37_checked

private def box10458_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram34_right.bind (run row10458Orientation.signs 3 0xa39793a4a394))).map Grid.toRows)
private def box10458_11_gram38_run0 : Option (Grid 12) := box10458_11_gram38_run0Rows.map Grid.ofRows
private theorem box10458_11_gram38_run0_eq : (box10458_11_gram34_right.bind (run row10458Orientation.signs 3 0xa39793a4a394)) = box10458_11_gram38_run0 := by decide +kernel

private theorem box10458_11_gram38_run : box10458_11_gram34_right.bind (run row10458Orientation.signs 3 0xa39793a4a394) = box10458_11_gram38_run0 :=
  box10458_11_gram38_run0_eq

def box10458_11_gram38 : Tree 12 := .close 3 0xa39793a4a394
private theorem box10458_11_gram38_checked : box10458_11_gram38.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box10458_11_gram38_run (by decide +kernel)

def box10458_11_gram34 : Tree 12 := .split 22 0xb084b0a6b184b4a3a043a341b3a860a8a397a197a043a741a3418231a198a098718398738743814380434031 3 9 (-95789780547438) box10458_11_gram35 box10458_11_gram38
private theorem box10458_11_gram34_checked : box10458_11_gram34.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box10458_11_gram34_run box10458_11_gram34_left_eq box10458_11_gram34_right_eq box10458_11_gram35_checked box10458_11_gram38_checked

def box10458_11_gram32 : Tree 12 := .split 9 0x8273a04132902130a1983297987390739031 3 4 (87303557903026) box10458_11_gram33 box10458_11_gram34
private theorem box10458_11_gram32_checked : box10458_11_gram32.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box10458_11_gram32_run box10458_11_gram32_left_eq box10458_11_gram32_right_eq box10458_11_gram33_checked box10458_11_gram34_checked

def box10458_11_gram18 : Tree 12 := .split 6 0x874387408143704390414031 3 9 (-106077981028177) box10458_11_gram19 box10458_11_gram32
private theorem box10458_11_gram18_checked : box10458_11_gram18.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box10458_11_gram18_run box10458_11_gram18_left_eq box10458_11_gram18_right_eq box10458_11_gram19_checked box10458_11_gram32_checked

def box10458_11_gram12 : Tree 12 := .split 0 0x0 3 4 (75475717586077) box10458_11_gram13 box10458_11_gram18
private theorem box10458_11_gram12_checked : box10458_11_gram12.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box10458_11_gram12_run box10458_11_gram12_left_eq box10458_11_gram12_right_eq box10458_11_gram13_checked box10458_11_gram18_checked

private def box10458_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram11_right.bind (run row10458Orientation.signs 32 0x107370434372714243212130321021747293429392739243937242719231713021303210429621937093927393726432427192319031639091307130213032104296219370939273937264324271923190316390913071302130321063a860a8a397a097a094219370939273a79293729231903191302130421032102193927332902130321021939273907370437032213032979031))).map Grid.toRows)
private def box10458_11_gram39_run0 : Option (Grid 12) := box10458_11_gram39_run0Rows.map Grid.ofRows
private theorem box10458_11_gram39_run0_eq : (box10458_11_gram11_right.bind (run row10458Orientation.signs 32 0x107370434372714243212130321021747293429392739243937242719231713021303210429621937093927393726432427192319031639091307130213032104296219370939273937264324271923190316390913071302130321063a860a8a397a097a094219370939273a79293729231903191302130421032102193927332902130321021939273907370437032213032979031)) = box10458_11_gram39_run0 := by decide +kernel

private def box10458_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram39_run0.bind (run row10458Orientation.signs 32 0x1073704343727142432121303210217472934293927392439372427192317130213032104296219370939273937264324271923190316390913071302130321042962193709392739372643242719231903163909130))).map Grid.toRows)
private def box10458_11_gram39_run32 : Option (Grid 12) := box10458_11_gram39_run32Rows.map Grid.ofRows
private theorem box10458_11_gram39_run32_eq : (box10458_11_gram39_run0.bind (run row10458Orientation.signs 32 0x1073704343727142432121303210217472934293927392439372427192317130213032104296219370939273937264324271923190316390913071302130321042962193709392739372643242719231903163909130)) = box10458_11_gram39_run32 := by decide +kernel

private def box10458_11_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram39_run32.bind (run row10458Orientation.signs 11 0x10737043437271424321213032102174729342939273))).map Grid.toRows)
private def box10458_11_gram39_run64 : Option (Grid 12) := box10458_11_gram39_run64Rows.map Grid.ofRows
private theorem box10458_11_gram39_run64_eq : (box10458_11_gram39_run32.bind (run row10458Orientation.signs 11 0x10737043437271424321213032102174729342939273)) = box10458_11_gram39_run64 := by decide +kernel

private theorem box10458_11_gram39_run : box10458_11_gram11_right.bind (run row10458Orientation.signs 75 0x107370434372714243212130321021747293429392739243937242719231713021303210429621937093927393726432427192319031639091307130213032104296219370939273937264324271923190316390913071302130321063a860a8a397a097a094219370939273a79293729231903191302130421032102193927332902130321021939273907370437032213032979031) = box10458_11_gram39_run64 :=
  run_from_eq row10458Orientation.signs 32 43 0x107370434372714243212130321021747293429392739243937242719231713021303210429621937093927393726432427192319031639091307130213032104296219370939273937264324271923190316390913071302130321063a860a8a397a097a094219370939273a79293729231903191302130421032102193927332902130321021939273907370437032213032979031 box10458_11_gram39_run0_eq (run_from_eq row10458Orientation.signs 32 11 0x1073704343727142432121303210217472934293927392439372427192317130213032104296219370939273937264324271923190316390913071302130321042962193709392739372643242719231903163909130 box10458_11_gram39_run32_eq (box10458_11_gram39_run64_eq))

def box10458_11_gram39 : Tree 12 := .close 75 0x107370434372714243212130321021747293429392739243937242719231713021303210429621937093927393726432427192319031639091307130213032104296219370939273937264324271923190316390913071302130321063a860a8a397a097a094219370939273a79293729231903191302130421032102193927332902130321021939273907370437032213032979031
private theorem box10458_11_gram39_checked : box10458_11_gram39.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box10458_11_gram39_run (by decide +kernel)

def box10458_11_gram11 : Tree 12 := .split 6 0x4380904140314380a3414031 3 9 (-85501580066698) box10458_11_gram12 box10458_11_gram39
theorem box10458_11_gram11_checked : box10458_11_gram11.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box10458_11_gram11_run box10458_11_gram11_left_eq box10458_11_gram11_right_eq box10458_11_gram12_checked box10458_11_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box04.Bounds

/-! # Gram checks for row 22007 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram4_right.bind (run row22007Orientation.signs 11 0x21303210654250212130632032105432432121303210))).map Grid.toRows)
private def box22007_4_gram20_run0 : Option (Grid 12) := box22007_4_gram20_run0Rows.map Grid.ofRows
private theorem box22007_4_gram20_run0_eq : (box22007_4_gram4_right.bind (run row22007Orientation.signs 11 0x21303210654250212130632032105432432121303210)) = box22007_4_gram20_run0 := by decide +kernel

private theorem box22007_4_gram20_run : box22007_4_gram4_right.bind (run row22007Orientation.signs 11 0x21303210654250212130632032105432432121303210) = box22007_4_gram20_run0 :=
  box22007_4_gram20_run0_eq

private def box22007_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram20_run0 0 0 0 7 (178834193599698) false).map Grid.toRows)
private def box22007_4_gram20_left : Option (Grid 12) := box22007_4_gram20_leftRows.map Grid.ofRows
private theorem box22007_4_gram20_left_eq : splitChild? row22007Orientation.signs box22007_4_gram20_run0 0 0 0 7 (178834193599698) false = box22007_4_gram20_left := by decide +kernel

private def box22007_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram20_run0 0 0 0 7 (178834193599698) true).map Grid.toRows)
private def box22007_4_gram20_right : Option (Grid 12) := box22007_4_gram20_rightRows.map Grid.ofRows
private theorem box22007_4_gram20_right_eq : splitChild? row22007Orientation.signs box22007_4_gram20_run0 0 0 0 7 (178834193599698) true = box22007_4_gram20_right := by decide +kernel

private def box22007_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram20_left.bind (run row22007Orientation.signs 3 0x867282717120))).map Grid.toRows)
private def box22007_4_gram21_run0 : Option (Grid 12) := box22007_4_gram21_run0Rows.map Grid.ofRows
private theorem box22007_4_gram21_run0_eq : (box22007_4_gram20_left.bind (run row22007Orientation.signs 3 0x867282717120)) = box22007_4_gram21_run0 := by decide +kernel

private theorem box22007_4_gram21_run : box22007_4_gram20_left.bind (run row22007Orientation.signs 3 0x867282717120) = box22007_4_gram21_run0 :=
  box22007_4_gram21_run0_eq

private def box22007_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram21_run0 0 0 0 7 (165433759062958) false).map Grid.toRows)
private def box22007_4_gram21_left : Option (Grid 12) := box22007_4_gram21_leftRows.map Grid.ofRows
private theorem box22007_4_gram21_left_eq : splitChild? row22007Orientation.signs box22007_4_gram21_run0 0 0 0 7 (165433759062958) false = box22007_4_gram21_left := by decide +kernel

private def box22007_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram21_run0 0 0 0 7 (165433759062958) true).map Grid.toRows)
private def box22007_4_gram21_right : Option (Grid 12) := box22007_4_gram21_rightRows.map Grid.ofRows
private theorem box22007_4_gram21_right_eq : splitChild? row22007Orientation.signs box22007_4_gram21_run0 0 0 0 7 (165433759062958) true = box22007_4_gram21_right := by decide +kernel

private def box22007_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram21_left.bind (run row22007Orientation.signs 9 0x421042764062405154217460426060724051))).map Grid.toRows)
private def box22007_4_gram22_run0 : Option (Grid 12) := box22007_4_gram22_run0Rows.map Grid.ofRows
private theorem box22007_4_gram22_run0_eq : (box22007_4_gram21_left.bind (run row22007Orientation.signs 9 0x421042764062405154217460426060724051)) = box22007_4_gram22_run0 := by decide +kernel

private theorem box22007_4_gram22_run : box22007_4_gram21_left.bind (run row22007Orientation.signs 9 0x421042764062405154217460426060724051) = box22007_4_gram22_run0 :=
  box22007_4_gram22_run0_eq

def box22007_4_gram22 : Tree 12 := .close 9 0x421042764062405154217460426060724051
private theorem box22007_4_gram22_checked : box22007_4_gram22.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box22007_4_gram22_run (by decide +kernel)

private def box22007_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram21_right.bind (run row22007Orientation.signs 32 0xa0874276a7649143405154219760946074604276904340515421432194607460427640515421746042764051542174604276405154217460426060725432813280325371827140515421432173207120))).map Grid.toRows)
private def box22007_4_gram23_run0 : Option (Grid 12) := box22007_4_gram23_run0Rows.map Grid.ofRows
private theorem box22007_4_gram23_run0_eq : (box22007_4_gram21_right.bind (run row22007Orientation.signs 32 0xa0874276a7649143405154219760946074604276904340515421432194607460427640515421746042764051542174604276405154217460426060725432813280325371827140515421432173207120)) = box22007_4_gram23_run0 := by decide +kernel

private def box22007_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram23_run0.bind (run row22007Orientation.signs 8 0xa0874276a76491434051542197609460))).map Grid.toRows)
private def box22007_4_gram23_run32 : Option (Grid 12) := box22007_4_gram23_run32Rows.map Grid.ofRows
private theorem box22007_4_gram23_run32_eq : (box22007_4_gram23_run0.bind (run row22007Orientation.signs 8 0xa0874276a76491434051542197609460)) = box22007_4_gram23_run32 := by decide +kernel

private theorem box22007_4_gram23_run : box22007_4_gram21_right.bind (run row22007Orientation.signs 40 0xa0874276a7649143405154219760946074604276904340515421432194607460427640515421746042764051542174604276405154217460426060725432813280325371827140515421432173207120) = box22007_4_gram23_run32 :=
  run_from_eq row22007Orientation.signs 32 8 0xa0874276a7649143405154219760946074604276904340515421432194607460427640515421746042764051542174604276405154217460426060725432813280325371827140515421432173207120 box22007_4_gram23_run0_eq (box22007_4_gram23_run32_eq)

private def box22007_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram23_run32 0 0 1 2 (89925498974968) false).map Grid.toRows)
private def box22007_4_gram23_left : Option (Grid 12) := box22007_4_gram23_leftRows.map Grid.ofRows
private theorem box22007_4_gram23_left_eq : splitChild? row22007Orientation.signs box22007_4_gram23_run32 0 0 1 2 (89925498974968) false = box22007_4_gram23_left := by decide +kernel

private def box22007_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram23_run32 0 0 1 2 (89925498974968) true).map Grid.toRows)
private def box22007_4_gram23_right : Option (Grid 12) := box22007_4_gram23_rightRows.map Grid.ofRows
private theorem box22007_4_gram23_right_eq : splitChild? row22007Orientation.signs box22007_4_gram23_run32 0 0 1 2 (89925498974968) true = box22007_4_gram23_right := by decide +kernel

private def box22007_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram23_left.bind (run row22007Orientation.signs 32 0x659095baa5b9a586a9b59043853286718271954154214321a560956094604260a940a6406520a0868675a684716484939143904385327532843281328032987186718271405165415421732153214321502194609160712061203210))).map Grid.toRows)
private def box22007_4_gram24_run0 : Option (Grid 12) := box22007_4_gram24_run0Rows.map Grid.ofRows
private theorem box22007_4_gram24_run0_eq : (box22007_4_gram23_left.bind (run row22007Orientation.signs 32 0x659095baa5b9a586a9b59043853286718271954154214321a560956094604260a940a6406520a0868675a684716484939143904385327532843281328032987186718271405165415421732153214321502194609160712061203210)) = box22007_4_gram24_run0 := by decide +kernel

private def box22007_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram24_run0.bind (run row22007Orientation.signs 14 0x659095baa5b9a586a9b59043853286718271954154214321a5609560))).map Grid.toRows)
private def box22007_4_gram24_run32 : Option (Grid 12) := box22007_4_gram24_run32Rows.map Grid.ofRows
private theorem box22007_4_gram24_run32_eq : (box22007_4_gram24_run0.bind (run row22007Orientation.signs 14 0x659095baa5b9a586a9b59043853286718271954154214321a5609560)) = box22007_4_gram24_run32 := by decide +kernel

private theorem box22007_4_gram24_run : box22007_4_gram23_left.bind (run row22007Orientation.signs 46 0x659095baa5b9a586a9b59043853286718271954154214321a560956094604260a940a6406520a0868675a684716484939143904385327532843281328032987186718271405165415421732153214321502194609160712061203210) = box22007_4_gram24_run32 :=
  run_from_eq row22007Orientation.signs 32 14 0x659095baa5b9a586a9b59043853286718271954154214321a560956094604260a940a6406520a0868675a684716484939143904385327532843281328032987186718271405165415421732153214321502194609160712061203210 box22007_4_gram24_run0_eq (box22007_4_gram24_run32_eq)

def box22007_4_gram24 : Tree 12 := .close 46 0x659095baa5b9a586a9b59043853286718271954154214321a560956094604260a940a6406520a0868675a684716484939143904385327532843281328032987186718271405165415421732153214321502194609160712061203210
private theorem box22007_4_gram24_checked : box22007_4_gram24.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box22007_4_gram24_run (by decide +kernel)

private def box22007_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram23_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b586718571a5609560a940a6409540654065207120a086a68490437532843281328032867182714051542173215321432150212130712061203210))).map Grid.toRows)
private def box22007_4_gram25_run0 : Option (Grid 12) := box22007_4_gram25_run0Rows.map Grid.ofRows
private theorem box22007_4_gram25_run0_eq : (box22007_4_gram23_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b586718571a5609560a940a6409540654065207120a086a68490437532843281328032867182714051542173215321432150212130712061203210)) = box22007_4_gram25_run0 := by decide +kernel

private theorem box22007_4_gram25_run : box22007_4_gram23_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b586718571a5609560a940a6409540654065207120a086a68490437532843281328032867182714051542173215321432150212130712061203210) = box22007_4_gram25_run0 :=
  box22007_4_gram25_run0_eq

def box22007_4_gram25 : Tree 12 := .close 32 0xa5b9a586a9b586718571a5609560a940a6409540654065207120a086a68490437532843281328032867182714051542173215321432150212130712061203210
private theorem box22007_4_gram25_checked : box22007_4_gram25.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box22007_4_gram25_run (by decide +kernel)

def box22007_4_gram23 : Tree 12 := .split 40 0xa0874276a7649143405154219760946074604276904340515421432194607460427640515421746042764051542174604276405154217460426060725432813280325371827140515421432173207120 1 2 (89925498974968) box22007_4_gram24 box22007_4_gram25
private theorem box22007_4_gram23_checked : box22007_4_gram23.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box22007_4_gram23_run box22007_4_gram23_left_eq box22007_4_gram23_right_eq box22007_4_gram24_checked box22007_4_gram25_checked

def box22007_4_gram21 : Tree 12 := .split 3 0x867282717120 0 7 (165433759062958) box22007_4_gram22 box22007_4_gram23
private theorem box22007_4_gram21_checked : box22007_4_gram21.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box22007_4_gram21_run box22007_4_gram21_left_eq box22007_4_gram21_right_eq box22007_4_gram22_checked box22007_4_gram23_checked

private def box22007_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram20_right.bind (run row22007Orientation.signs 3 0x863282717120))).map Grid.toRows)
private def box22007_4_gram26_run0 : Option (Grid 12) := box22007_4_gram26_run0Rows.map Grid.ofRows
private theorem box22007_4_gram26_run0_eq : (box22007_4_gram20_right.bind (run row22007Orientation.signs 3 0x863282717120)) = box22007_4_gram26_run0 := by decide +kernel

private theorem box22007_4_gram26_run : box22007_4_gram20_right.bind (run row22007Orientation.signs 3 0x863282717120) = box22007_4_gram26_run0 :=
  box22007_4_gram26_run0_eq

private def box22007_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram26_run0 0 0 0 7 (192234628136437) false).map Grid.toRows)
private def box22007_4_gram26_left : Option (Grid 12) := box22007_4_gram26_leftRows.map Grid.ofRows
private theorem box22007_4_gram26_left_eq : splitChild? row22007Orientation.signs box22007_4_gram26_run0 0 0 0 7 (192234628136437) false = box22007_4_gram26_left := by decide +kernel

private def box22007_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram26_run0 0 0 0 7 (192234628136437) true).map Grid.toRows)
private def box22007_4_gram26_right : Option (Grid 12) := box22007_4_gram26_rightRows.map Grid.ofRows
private theorem box22007_4_gram26_right_eq : splitChild? row22007Orientation.signs box22007_4_gram26_run0 0 0 0 7 (192234628136437) true = box22007_4_gram26_right := by decide +kernel

private def box22007_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram26_left.bind (run row22007Orientation.signs 12 0x427690439460746040515421432142767460405154216072))).map Grid.toRows)
private def box22007_4_gram27_run0 : Option (Grid 12) := box22007_4_gram27_run0Rows.map Grid.ofRows
private theorem box22007_4_gram27_run0_eq : (box22007_4_gram26_left.bind (run row22007Orientation.signs 12 0x427690439460746040515421432142767460405154216072)) = box22007_4_gram27_run0 := by decide +kernel

private theorem box22007_4_gram27_run : box22007_4_gram26_left.bind (run row22007Orientation.signs 12 0x427690439460746040515421432142767460405154216072) = box22007_4_gram27_run0 :=
  box22007_4_gram27_run0_eq

private def box22007_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram27_run0 0 0 1 2 (89925498974968) false).map Grid.toRows)
private def box22007_4_gram27_left : Option (Grid 12) := box22007_4_gram27_leftRows.map Grid.ofRows
private theorem box22007_4_gram27_left_eq : splitChild? row22007Orientation.signs box22007_4_gram27_run0 0 0 1 2 (89925498974968) false = box22007_4_gram27_left := by decide +kernel

private def box22007_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram27_run0 0 0 1 2 (89925498974968) true).map Grid.toRows)
private def box22007_4_gram27_right : Option (Grid 12) := box22007_4_gram27_rightRows.map Grid.ofRows
private theorem box22007_4_gram27_right_eq : splitChild? row22007Orientation.signs box22007_4_gram27_run0 0 0 1 2 (89925498974968) true = box22007_4_gram27_right := by decide +kernel

private def box22007_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram27_left.bind (run row22007Orientation.signs 32 0xa253a243a382a3528271a251a5b9a586a286a186a9b5a264a15481328671827154219560a940a6409510a586a0864276a684a064849391439043853284328132803298718671827140515421432180219460746042606520a684916390436372617284328132867182714051542173215321432150219460712061203210))).map Grid.toRows)
private def box22007_4_gram28_run0 : Option (Grid 12) := box22007_4_gram28_run0Rows.map Grid.ofRows
private theorem box22007_4_gram28_run0_eq : (box22007_4_gram27_left.bind (run row22007Orientation.signs 32 0xa253a243a382a3528271a251a5b9a586a286a186a9b5a264a15481328671827154219560a940a6409510a586a0864276a684a064849391439043853284328132803298718671827140515421432180219460746042606520a684916390436372617284328132867182714051542173215321432150219460712061203210)) = box22007_4_gram28_run0 := by decide +kernel

private def box22007_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram28_run0.bind (run row22007Orientation.signs 31 0xa253a243a382a3528271a251a5b9a586a286a186a9b5a264a15481328671827154219560a940a6409510a586a0864276a684a06484939143904385328432))).map Grid.toRows)
private def box22007_4_gram28_run32 : Option (Grid 12) := box22007_4_gram28_run32Rows.map Grid.ofRows
private theorem box22007_4_gram28_run32_eq : (box22007_4_gram28_run0.bind (run row22007Orientation.signs 31 0xa253a243a382a3528271a251a5b9a586a286a186a9b5a264a15481328671827154219560a940a6409510a586a0864276a684a06484939143904385328432)) = box22007_4_gram28_run32 := by decide +kernel

private theorem box22007_4_gram28_run : box22007_4_gram27_left.bind (run row22007Orientation.signs 63 0xa253a243a382a3528271a251a5b9a586a286a186a9b5a264a15481328671827154219560a940a6409510a586a0864276a684a064849391439043853284328132803298718671827140515421432180219460746042606520a684916390436372617284328132867182714051542173215321432150219460712061203210) = box22007_4_gram28_run32 :=
  run_from_eq row22007Orientation.signs 32 31 0xa253a243a382a3528271a251a5b9a586a286a186a9b5a264a15481328671827154219560a940a6409510a586a0864276a684a064849391439043853284328132803298718671827140515421432180219460746042606520a684916390436372617284328132867182714051542173215321432150219460712061203210 box22007_4_gram28_run0_eq (box22007_4_gram28_run32_eq)

def box22007_4_gram28 : Tree 12 := .close 63 0xa253a243a382a3528271a251a5b9a586a286a186a9b5a264a15481328671827154219560a940a6409510a586a0864276a684a064849391439043853284328132803298718671827140515421432180219460746042606520a684916390436372617284328132867182714051542173215321432150219460712061203210
private theorem box22007_4_gram28_checked : box22007_4_gram28.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box22007_4_gram28_run (by decide +kernel)

private def box22007_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram27_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5853286715321a5609560a940a640a086a684904384328132803286718271a0514051542143218021502194604260954021306520712061203210a586a186a684a1548432813286718571827140515421432150212130712061203210))).map Grid.toRows)
private def box22007_4_gram29_run0 : Option (Grid 12) := box22007_4_gram29_run0Rows.map Grid.ofRows
private theorem box22007_4_gram29_run0_eq : (box22007_4_gram27_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5853286715321a5609560a940a640a086a684904384328132803286718271a0514051542143218021502194604260954021306520712061203210a586a186a684a1548432813286718571827140515421432150212130712061203210)) = box22007_4_gram29_run0 := by decide +kernel

private def box22007_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram29_run0.bind (run row22007Orientation.signs 17 0xa5b9a586a9b5853286715321a5609560a940a640a086a68490438432813280328671))).map Grid.toRows)
private def box22007_4_gram29_run32 : Option (Grid 12) := box22007_4_gram29_run32Rows.map Grid.ofRows
private theorem box22007_4_gram29_run32_eq : (box22007_4_gram29_run0.bind (run row22007Orientation.signs 17 0xa5b9a586a9b5853286715321a5609560a940a640a086a68490438432813280328671)) = box22007_4_gram29_run32 := by decide +kernel

private theorem box22007_4_gram29_run : box22007_4_gram27_right.bind (run row22007Orientation.signs 49 0xa5b9a586a9b5853286715321a5609560a940a640a086a684904384328132803286718271a0514051542143218021502194604260954021306520712061203210a586a186a684a1548432813286718571827140515421432150212130712061203210) = box22007_4_gram29_run32 :=
  run_from_eq row22007Orientation.signs 32 17 0xa5b9a586a9b5853286715321a5609560a940a640a086a684904384328132803286718271a0514051542143218021502194604260954021306520712061203210a586a186a684a1548432813286718571827140515421432150212130712061203210 box22007_4_gram29_run0_eq (box22007_4_gram29_run32_eq)

def box22007_4_gram29 : Tree 12 := .close 49 0xa5b9a586a9b5853286715321a5609560a940a640a086a684904384328132803286718271a0514051542143218021502194604260954021306520712061203210a586a186a684a1548432813286718571827140515421432150212130712061203210
private theorem box22007_4_gram29_checked : box22007_4_gram29.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box22007_4_gram29_run (by decide +kernel)

def box22007_4_gram27 : Tree 12 := .split 12 0x427690439460746040515421432142767460405154216072 1 2 (89925498974968) box22007_4_gram28 box22007_4_gram29
private theorem box22007_4_gram27_checked : box22007_4_gram27.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box22007_4_gram27_run box22007_4_gram27_left_eq box22007_4_gram27_right_eq box22007_4_gram28_checked box22007_4_gram29_checked

private def box22007_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram26_right.bind (run row22007Orientation.signs 22 0x4276904340514321946074605476427675325432537140515476753265327460537140516372607275327320))).map Grid.toRows)
private def box22007_4_gram30_run0 : Option (Grid 12) := box22007_4_gram30_run0Rows.map Grid.ofRows
private theorem box22007_4_gram30_run0_eq : (box22007_4_gram26_right.bind (run row22007Orientation.signs 22 0x4276904340514321946074605476427675325432537140515476753265327460537140516372607275327320)) = box22007_4_gram30_run0 := by decide +kernel

private theorem box22007_4_gram30_run : box22007_4_gram26_right.bind (run row22007Orientation.signs 22 0x4276904340514321946074605476427675325432537140515476753265327460537140516372607275327320) = box22007_4_gram30_run0 :=
  box22007_4_gram30_run0_eq

private def box22007_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram30_run0 0 0 1 2 (89925498974968) false).map Grid.toRows)
private def box22007_4_gram30_left : Option (Grid 12) := box22007_4_gram30_leftRows.map Grid.ofRows
private theorem box22007_4_gram30_left_eq : splitChild? row22007Orientation.signs box22007_4_gram30_run0 0 0 1 2 (89925498974968) false = box22007_4_gram30_left := by decide +kernel

private def box22007_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram30_run0 0 0 1 2 (89925498974968) true).map Grid.toRows)
private def box22007_4_gram30_right : Option (Grid 12) := box22007_4_gram30_rightRows.map Grid.ofRows
private theorem box22007_4_gram30_right_eq : splitChild? row22007Orientation.signs box22007_4_gram30_run0 0 0 1 2 (89925498974968) true = box22007_4_gram30_right := by decide +kernel

private def box22007_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram30_left.bind (run row22007Orientation.signs 32 0xb0a9a086a9b5b065a0659043803286718271b690a56095609460a940a64095baa5b9a586a086a9b5b695a0659043b05285328132803286718271405154214321802195609460a940a640a586a0864276b265b065a684a06490438532843281328032867182718021946074606520a684904361728432813286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_4_gram31_run0 : Option (Grid 12) := box22007_4_gram31_run0Rows.map Grid.ofRows
private theorem box22007_4_gram31_run0_eq : (box22007_4_gram30_left.bind (run row22007Orientation.signs 32 0xb0a9a086a9b5b065a0659043803286718271b690a56095609460a940a64095baa5b9a586a086a9b5b695a0659043b05285328132803286718271405154214321802195609460a940a640a586a0864276b265b065a684a06490438532843281328032867182718021946074606520a684904361728432813286718271405154215321432150219460712061203210)) = box22007_4_gram31_run0 := by decide +kernel

private def box22007_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram31_run0.bind (run row22007Orientation.signs 32 0xb0a9a086a9b5b065a0659043803286718271b690a56095609460a940a64095baa5b9a586a086a9b5b695a0659043b05285328132803286718271405154214321802195609460a940a640a586a086))).map Grid.toRows)
private def box22007_4_gram31_run32 : Option (Grid 12) := box22007_4_gram31_run32Rows.map Grid.ofRows
private theorem box22007_4_gram31_run32_eq : (box22007_4_gram31_run0.bind (run row22007Orientation.signs 32 0xb0a9a086a9b5b065a0659043803286718271b690a56095609460a940a64095baa5b9a586a086a9b5b695a0659043b05285328132803286718271405154214321802195609460a940a640a586a086)) = box22007_4_gram31_run32 := by decide +kernel

private def box22007_4_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram31_run32.bind (run row22007Orientation.signs 7 0xb0a9a086a9b5b065a06590438032))).map Grid.toRows)
private def box22007_4_gram31_run64 : Option (Grid 12) := box22007_4_gram31_run64Rows.map Grid.ofRows
private theorem box22007_4_gram31_run64_eq : (box22007_4_gram31_run32.bind (run row22007Orientation.signs 7 0xb0a9a086a9b5b065a06590438032)) = box22007_4_gram31_run64 := by decide +kernel

private theorem box22007_4_gram31_run : box22007_4_gram30_left.bind (run row22007Orientation.signs 71 0xb0a9a086a9b5b065a0659043803286718271b690a56095609460a940a64095baa5b9a586a086a9b5b695a0659043b05285328132803286718271405154214321802195609460a940a640a586a0864276b265b065a684a06490438532843281328032867182718021946074606520a684904361728432813286718271405154215321432150219460712061203210) = box22007_4_gram31_run64 :=
  run_from_eq row22007Orientation.signs 32 39 0xb0a9a086a9b5b065a0659043803286718271b690a56095609460a940a64095baa5b9a586a086a9b5b695a0659043b05285328132803286718271405154214321802195609460a940a640a586a0864276b265b065a684a06490438532843281328032867182718021946074606520a684904361728432813286718271405154215321432150219460712061203210 box22007_4_gram31_run0_eq (run_from_eq row22007Orientation.signs 32 7 0xb0a9a086a9b5b065a0659043803286718271b690a56095609460a940a64095baa5b9a586a086a9b5b695a0659043b05285328132803286718271405154214321802195609460a940a640a586a086 box22007_4_gram31_run32_eq (box22007_4_gram31_run64_eq))

def box22007_4_gram31 : Tree 12 := .close 71 0xb0a9a086a9b5b065a0659043803286718271b690a56095609460a940a64095baa5b9a586a086a9b5b695a0659043b05285328132803286718271405154214321802195609460a940a640a586a0864276b265b065a684a06490438532843281328032867182718021946074606520a684904361728432813286718271405154215321432150219460712061203210
private theorem box22007_4_gram31_checked : box22007_4_gram31.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box22007_4_gram31_run (by decide +kernel)

private def box22007_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram30_right.bind (run row22007Orientation.signs 32 0xa0b9a086b065a065b690a940a640a086b69390436372b352b052a05140515421732143218021946042603210a586a186b265b065a684a1549043653284328132803286718571827140515421532143215021946021306320712061203210))).map Grid.toRows)
private def box22007_4_gram32_run0 : Option (Grid 12) := box22007_4_gram32_run0Rows.map Grid.ofRows
private theorem box22007_4_gram32_run0_eq : (box22007_4_gram30_right.bind (run row22007Orientation.signs 32 0xa0b9a086b065a065b690a940a640a086b69390436372b352b052a05140515421732143218021946042603210a586a186b265b065a684a1549043653284328132803286718571827140515421532143215021946021306320712061203210)) = box22007_4_gram32_run0 := by decide +kernel

private def box22007_4_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram32_run0.bind (run row22007Orientation.signs 15 0xa0b9a086b065a065b690a940a640a086b69390436372b352b052a0514051))).map Grid.toRows)
private def box22007_4_gram32_run32 : Option (Grid 12) := box22007_4_gram32_run32Rows.map Grid.ofRows
private theorem box22007_4_gram32_run32_eq : (box22007_4_gram32_run0.bind (run row22007Orientation.signs 15 0xa0b9a086b065a065b690a940a640a086b69390436372b352b052a0514051)) = box22007_4_gram32_run32 := by decide +kernel

private theorem box22007_4_gram32_run : box22007_4_gram30_right.bind (run row22007Orientation.signs 47 0xa0b9a086b065a065b690a940a640a086b69390436372b352b052a05140515421732143218021946042603210a586a186b265b065a684a1549043653284328132803286718571827140515421532143215021946021306320712061203210) = box22007_4_gram32_run32 :=
  run_from_eq row22007Orientation.signs 32 15 0xa0b9a086b065a065b690a940a640a086b69390436372b352b052a05140515421732143218021946042603210a586a186b265b065a684a1549043653284328132803286718571827140515421532143215021946021306320712061203210 box22007_4_gram32_run0_eq (box22007_4_gram32_run32_eq)

def box22007_4_gram32 : Tree 12 := .close 47 0xa0b9a086b065a065b690a940a640a086b69390436372b352b052a05140515421732143218021946042603210a586a186b265b065a684a1549043653284328132803286718571827140515421532143215021946021306320712061203210
private theorem box22007_4_gram32_checked : box22007_4_gram32.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box22007_4_gram32_run (by decide +kernel)

def box22007_4_gram30 : Tree 12 := .split 22 0x4276904340514321946074605476427675325432537140515476753265327460537140516372607275327320 1 2 (89925498974968) box22007_4_gram31 box22007_4_gram32
private theorem box22007_4_gram30_checked : box22007_4_gram30.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box22007_4_gram30_run box22007_4_gram30_left_eq box22007_4_gram30_right_eq box22007_4_gram31_checked box22007_4_gram32_checked

def box22007_4_gram26 : Tree 12 := .split 3 0x863282717120 0 7 (192234628136437) box22007_4_gram27 box22007_4_gram30
private theorem box22007_4_gram26_checked : box22007_4_gram26.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box22007_4_gram26_run box22007_4_gram26_left_eq box22007_4_gram26_right_eq box22007_4_gram27_checked box22007_4_gram30_checked

def box22007_4_gram20 : Tree 12 := .split 11 0x21303210654250212130632032105432432121303210 0 7 (178834193599698) box22007_4_gram21 box22007_4_gram26
theorem box22007_4_gram20_checked : box22007_4_gram20.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_4_gram20_run box22007_4_gram20_left_eq box22007_4_gram20_right_eq box22007_4_gram21_checked box22007_4_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box02.Bounds

/-! # Gram checks for row 22007 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram4_right.bind (run row22007Orientation.signs 17 0x50212130321021303210213032102130321021306320321065425432432121303210))).map Grid.toRows)
private def box22007_2_gram16_run0 : Option (Grid 12) := box22007_2_gram16_run0Rows.map Grid.ofRows
private theorem box22007_2_gram16_run0_eq : (box22007_2_gram4_right.bind (run row22007Orientation.signs 17 0x50212130321021303210213032102130321021306320321065425432432121303210)) = box22007_2_gram16_run0 := by decide +kernel

private theorem box22007_2_gram16_run : box22007_2_gram4_right.bind (run row22007Orientation.signs 17 0x50212130321021303210213032102130321021306320321065425432432121303210) = box22007_2_gram16_run0 :=
  box22007_2_gram16_run0_eq

private def box22007_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram16_run0 0 0 0 7 (179205482899601) false).map Grid.toRows)
private def box22007_2_gram16_left : Option (Grid 12) := box22007_2_gram16_leftRows.map Grid.ofRows
private theorem box22007_2_gram16_left_eq : splitChild? row22007Orientation.signs box22007_2_gram16_run0 0 0 0 7 (179205482899601) false = box22007_2_gram16_left := by decide +kernel

private def box22007_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram16_run0 0 0 0 7 (179205482899601) true).map Grid.toRows)
private def box22007_2_gram16_right : Option (Grid 12) := box22007_2_gram16_rightRows.map Grid.ofRows
private theorem box22007_2_gram16_right_eq : splitChild? row22007Orientation.signs box22007_2_gram16_run0 0 0 0 7 (179205482899601) true = box22007_2_gram16_right := by decide +kernel

private def box22007_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram16_left.bind (run row22007Orientation.signs 20 0x42767460405154214276746040515421427674604051542142767460405154218672607282717120))).map Grid.toRows)
private def box22007_2_gram17_run0 : Option (Grid 12) := box22007_2_gram17_run0Rows.map Grid.ofRows
private theorem box22007_2_gram17_run0_eq : (box22007_2_gram16_left.bind (run row22007Orientation.signs 20 0x42767460405154214276746040515421427674604051542142767460405154218672607282717120)) = box22007_2_gram17_run0 := by decide +kernel

private theorem box22007_2_gram17_run : box22007_2_gram16_left.bind (run row22007Orientation.signs 20 0x42767460405154214276746040515421427674604051542142767460405154218672607282717120) = box22007_2_gram17_run0 :=
  box22007_2_gram17_run0_eq

private def box22007_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram17_run0 0 0 0 7 (166360128919746) false).map Grid.toRows)
private def box22007_2_gram17_left : Option (Grid 12) := box22007_2_gram17_leftRows.map Grid.ofRows
private theorem box22007_2_gram17_left_eq : splitChild? row22007Orientation.signs box22007_2_gram17_run0 0 0 0 7 (166360128919746) false = box22007_2_gram17_left := by decide +kernel

private def box22007_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram17_run0 0 0 0 7 (166360128919746) true).map Grid.toRows)
private def box22007_2_gram17_right : Option (Grid 12) := box22007_2_gram17_rightRows.map Grid.ofRows
private theorem box22007_2_gram17_right_eq : splitChild? row22007Orientation.signs box22007_2_gram17_run0 0 0 0 7 (166360128919746) true = box22007_2_gram17_right := by decide +kernel

private def box22007_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram17_left.bind (run row22007Orientation.signs 4 0x4260421040766072))).map Grid.toRows)
private def box22007_2_gram18_run0 : Option (Grid 12) := box22007_2_gram18_run0Rows.map Grid.ofRows
private theorem box22007_2_gram18_run0_eq : (box22007_2_gram17_left.bind (run row22007Orientation.signs 4 0x4260421040766072)) = box22007_2_gram18_run0 := by decide +kernel

private theorem box22007_2_gram18_run : box22007_2_gram17_left.bind (run row22007Orientation.signs 4 0x4260421040766072) = box22007_2_gram18_run0 :=
  box22007_2_gram18_run0_eq

def box22007_2_gram18 : Tree 12 := .close 4 0x4260421040766072
private theorem box22007_2_gram18_checked : box22007_2_gram18.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box22007_2_gram18_run (by decide +kernel)

private def box22007_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram17_right.bind (run row22007Orientation.signs 32 0xa9b5a560a940a64095baa5b9a586a086a9b5a0654051542195609460a940a64095baa5b985a6a586a08642769043405154214321956094607460a940a64095baa586a08642769043853286718571405154214321802194607460a940a640a0864276a674a7649043813286718271405154214321802194607460a0874276a764716490438132827140515421432194607460427681328032827140515421746042767164813282714051542174604260652061206072543281325371827140515421432173207120))).map Grid.toRows)
private def box22007_2_gram19_run0 : Option (Grid 12) := box22007_2_gram19_run0Rows.map Grid.ofRows
private theorem box22007_2_gram19_run0_eq : (box22007_2_gram17_right.bind (run row22007Orientation.signs 32 0xa9b5a560a940a64095baa5b9a586a086a9b5a0654051542195609460a940a64095baa5b985a6a586a08642769043405154214321956094607460a940a64095baa586a08642769043853286718571405154214321802194607460a940a640a0864276a674a7649043813286718271405154214321802194607460a0874276a764716490438132827140515421432194607460427681328032827140515421746042767164813282714051542174604260652061206072543281325371827140515421432173207120)) = box22007_2_gram19_run0 := by decide +kernel

private def box22007_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram19_run0.bind (run row22007Orientation.signs 32 0xa9b5a560a940a64095baa5b9a586a086a9b5a0654051542195609460a940a64095baa5b985a6a586a08642769043405154214321956094607460a940a64095baa586a08642769043853286718571405154214321802194607460a940a640a0864276a674a7649043813286718271405154214321802194607460a0874276a7647164904381328271))).map Grid.toRows)
private def box22007_2_gram19_run32 : Option (Grid 12) := box22007_2_gram19_run32Rows.map Grid.ofRows
private theorem box22007_2_gram19_run32_eq : (box22007_2_gram19_run0.bind (run row22007Orientation.signs 32 0xa9b5a560a940a64095baa5b9a586a086a9b5a0654051542195609460a940a64095baa5b985a6a586a08642769043405154214321956094607460a940a64095baa586a08642769043853286718571405154214321802194607460a940a640a0864276a674a7649043813286718271405154214321802194607460a0874276a7647164904381328271)) = box22007_2_gram19_run32 := by decide +kernel

private def box22007_2_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram19_run32.bind (run row22007Orientation.signs 32 0xa9b5a560a940a64095baa5b9a586a086a9b5a0654051542195609460a940a64095baa5b985a6a586a08642769043405154214321956094607460a940a64095baa586a08642769043))).map Grid.toRows)
private def box22007_2_gram19_run64 : Option (Grid 12) := box22007_2_gram19_run64Rows.map Grid.ofRows
private theorem box22007_2_gram19_run64_eq : (box22007_2_gram19_run32.bind (run row22007Orientation.signs 32 0xa9b5a560a940a64095baa5b9a586a086a9b5a0654051542195609460a940a64095baa5b985a6a586a08642769043405154214321956094607460a940a64095baa586a08642769043)) = box22007_2_gram19_run64 := by decide +kernel

private def box22007_2_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram19_run64.bind (run row22007Orientation.signs 4 0xa9b5a560a940a640))).map Grid.toRows)
private def box22007_2_gram19_run96 : Option (Grid 12) := box22007_2_gram19_run96Rows.map Grid.ofRows
private theorem box22007_2_gram19_run96_eq : (box22007_2_gram19_run64.bind (run row22007Orientation.signs 4 0xa9b5a560a940a640)) = box22007_2_gram19_run96 := by decide +kernel

private theorem box22007_2_gram19_run : box22007_2_gram17_right.bind (run row22007Orientation.signs 100 0xa9b5a560a940a64095baa5b9a586a086a9b5a0654051542195609460a940a64095baa5b985a6a586a08642769043405154214321956094607460a940a64095baa586a08642769043853286718571405154214321802194607460a940a640a0864276a674a7649043813286718271405154214321802194607460a0874276a764716490438132827140515421432194607460427681328032827140515421746042767164813282714051542174604260652061206072543281325371827140515421432173207120) = box22007_2_gram19_run96 :=
  run_from_eq row22007Orientation.signs 32 68 0xa9b5a560a940a64095baa5b9a586a086a9b5a0654051542195609460a940a64095baa5b985a6a586a08642769043405154214321956094607460a940a64095baa586a08642769043853286718571405154214321802194607460a940a640a0864276a674a7649043813286718271405154214321802194607460a0874276a764716490438132827140515421432194607460427681328032827140515421746042767164813282714051542174604260652061206072543281325371827140515421432173207120 box22007_2_gram19_run0_eq (run_from_eq row22007Orientation.signs 32 36 0xa9b5a560a940a64095baa5b9a586a086a9b5a0654051542195609460a940a64095baa5b985a6a586a08642769043405154214321956094607460a940a64095baa586a08642769043853286718571405154214321802194607460a940a640a0864276a674a7649043813286718271405154214321802194607460a0874276a7647164904381328271 box22007_2_gram19_run32_eq (run_from_eq row22007Orientation.signs 32 4 0xa9b5a560a940a64095baa5b9a586a086a9b5a0654051542195609460a940a64095baa5b985a6a586a08642769043405154214321956094607460a940a64095baa586a08642769043 box22007_2_gram19_run64_eq (box22007_2_gram19_run96_eq)))

def box22007_2_gram19 : Tree 12 := .close 100 0xa9b5a560a940a64095baa5b9a586a086a9b5a0654051542195609460a940a64095baa5b985a6a586a08642769043405154214321956094607460a940a64095baa586a08642769043853286718571405154214321802194607460a940a640a0864276a674a7649043813286718271405154214321802194607460a0874276a764716490438132827140515421432194607460427681328032827140515421746042767164813282714051542174604260652061206072543281325371827140515421432173207120
private theorem box22007_2_gram19_checked : box22007_2_gram19.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box22007_2_gram19_run (by decide +kernel)

def box22007_2_gram17 : Tree 12 := .split 20 0x42767460405154214276746040515421427674604051542142767460405154218672607282717120 0 7 (166360128919746) box22007_2_gram18 box22007_2_gram19
private theorem box22007_2_gram17_checked : box22007_2_gram17.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box22007_2_gram17_run box22007_2_gram17_left_eq box22007_2_gram17_right_eq box22007_2_gram18_checked box22007_2_gram19_checked

private def box22007_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram16_right.bind (run row22007Orientation.signs 3 0x863282717120))).map Grid.toRows)
private def box22007_2_gram20_run0 : Option (Grid 12) := box22007_2_gram20_run0Rows.map Grid.ofRows
private theorem box22007_2_gram20_run0_eq : (box22007_2_gram16_right.bind (run row22007Orientation.signs 3 0x863282717120)) = box22007_2_gram20_run0 := by decide +kernel

private theorem box22007_2_gram20_run : box22007_2_gram16_right.bind (run row22007Orientation.signs 3 0x863282717120) = box22007_2_gram20_run0 :=
  box22007_2_gram20_run0_eq

private def box22007_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram20_run0 0 0 0 7 (192050836879456) false).map Grid.toRows)
private def box22007_2_gram20_left : Option (Grid 12) := box22007_2_gram20_leftRows.map Grid.ofRows
private theorem box22007_2_gram20_left_eq : splitChild? row22007Orientation.signs box22007_2_gram20_run0 0 0 0 7 (192050836879456) false = box22007_2_gram20_left := by decide +kernel

private def box22007_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram20_run0 0 0 0 7 (192050836879456) true).map Grid.toRows)
private def box22007_2_gram20_right : Option (Grid 12) := box22007_2_gram20_rightRows.map Grid.ofRows
private theorem box22007_2_gram20_right_eq : splitChild? row22007Orientation.signs box22007_2_gram20_run0 0 0 0 7 (192050836879456) true = box22007_2_gram20_right := by decide +kernel

private def box22007_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram20_left.bind (run row22007Orientation.signs 1 0x6072))).map Grid.toRows)
private def box22007_2_gram21_run0 : Option (Grid 12) := box22007_2_gram21_run0Rows.map Grid.ofRows
private theorem box22007_2_gram21_run0_eq : (box22007_2_gram20_left.bind (run row22007Orientation.signs 1 0x6072)) = box22007_2_gram21_run0 := by decide +kernel

private theorem box22007_2_gram21_run : box22007_2_gram20_left.bind (run row22007Orientation.signs 1 0x6072) = box22007_2_gram21_run0 :=
  box22007_2_gram21_run0_eq

private def box22007_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram21_run0 0 0 1 2 (88456779951058) false).map Grid.toRows)
private def box22007_2_gram21_left : Option (Grid 12) := box22007_2_gram21_leftRows.map Grid.ofRows
private theorem box22007_2_gram21_left_eq : splitChild? row22007Orientation.signs box22007_2_gram21_run0 0 0 1 2 (88456779951058) false = box22007_2_gram21_left := by decide +kernel

private def box22007_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram21_run0 0 0 1 2 (88456779951058) true).map Grid.toRows)
private def box22007_2_gram21_right : Option (Grid 12) := box22007_2_gram21_rightRows.map Grid.ofRows
private theorem box22007_2_gram21_right_eq : splitChild? row22007Orientation.signs box22007_2_gram21_run0 0 0 1 2 (88456779951058) true = box22007_2_gram21_right := by decide +kernel

private def box22007_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram21_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b586719560a940a6409510a586a086a68491439043853284328132803286718271a0514051542143218021946042606520a586a186a684a15490436172843281328671857182714051654185215421532143215021712061203210))).map Grid.toRows)
private def box22007_2_gram22_run0 : Option (Grid 12) := box22007_2_gram22_run0Rows.map Grid.ofRows
private theorem box22007_2_gram22_run0_eq : (box22007_2_gram21_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b586719560a940a6409510a586a086a68491439043853284328132803286718271a0514051542143218021946042606520a586a186a684a15490436172843281328671857182714051654185215421532143215021712061203210)) = box22007_2_gram22_run0 := by decide +kernel

private def box22007_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram22_run0.bind (run row22007Orientation.signs 16 0xa5b9a586a9b586719560a940a6409510a586a086a68491439043853284328132))).map Grid.toRows)
private def box22007_2_gram22_run32 : Option (Grid 12) := box22007_2_gram22_run32Rows.map Grid.ofRows
private theorem box22007_2_gram22_run32_eq : (box22007_2_gram22_run0.bind (run row22007Orientation.signs 16 0xa5b9a586a9b586719560a940a6409510a586a086a68491439043853284328132)) = box22007_2_gram22_run32 := by decide +kernel

private theorem box22007_2_gram22_run : box22007_2_gram21_left.bind (run row22007Orientation.signs 48 0xa5b9a586a9b586719560a940a6409510a586a086a68491439043853284328132803286718271a0514051542143218021946042606520a586a186a684a15490436172843281328671857182714051654185215421532143215021712061203210) = box22007_2_gram22_run32 :=
  run_from_eq row22007Orientation.signs 32 16 0xa5b9a586a9b586719560a940a6409510a586a086a68491439043853284328132803286718271a0514051542143218021946042606520a586a186a684a15490436172843281328671857182714051654185215421532143215021712061203210 box22007_2_gram22_run0_eq (box22007_2_gram22_run32_eq)

def box22007_2_gram22 : Tree 12 := .close 48 0xa5b9a586a9b586719560a940a6409510a586a086a68491439043853284328132803286718271a0514051542143218021946042606520a586a186a684a15490436172843281328671857182714051654185215421532143215021712061203210
private theorem box22007_2_gram22_checked : box22007_2_gram22.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box22007_2_gram22_run (by decide +kernel)

private def box22007_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram21_right.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a065a56095609460a940a64095406520a086a68490438432803286718271a0514051542143218021946042602130712061203210a186a684843281328671827140515421432150212130712061203210))).map Grid.toRows)
private def box22007_2_gram23_run0 : Option (Grid 12) := box22007_2_gram23_run0Rows.map Grid.ofRows
private theorem box22007_2_gram23_run0_eq : (box22007_2_gram21_right.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a065a56095609460a940a64095406520a086a68490438432803286718271a0514051542143218021946042602130712061203210a186a684843281328671827140515421432150212130712061203210)) = box22007_2_gram23_run0 := by decide +kernel

private def box22007_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram23_run0.bind (run row22007Orientation.signs 11 0x40a9a086a9b5a065a56095609460a940a64095406520))).map Grid.toRows)
private def box22007_2_gram23_run32 : Option (Grid 12) := box22007_2_gram23_run32Rows.map Grid.ofRows
private theorem box22007_2_gram23_run32_eq : (box22007_2_gram23_run0.bind (run row22007Orientation.signs 11 0x40a9a086a9b5a065a56095609460a940a64095406520)) = box22007_2_gram23_run32 := by decide +kernel

private theorem box22007_2_gram23_run : box22007_2_gram21_right.bind (run row22007Orientation.signs 43 0x40a9a086a9b5a065a56095609460a940a64095406520a086a68490438432803286718271a0514051542143218021946042602130712061203210a186a684843281328671827140515421432150212130712061203210) = box22007_2_gram23_run32 :=
  run_from_eq row22007Orientation.signs 32 11 0x40a9a086a9b5a065a56095609460a940a64095406520a086a68490438432803286718271a0514051542143218021946042602130712061203210a186a684843281328671827140515421432150212130712061203210 box22007_2_gram23_run0_eq (box22007_2_gram23_run32_eq)

def box22007_2_gram23 : Tree 12 := .close 43 0x40a9a086a9b5a065a56095609460a940a64095406520a086a68490438432803286718271a0514051542143218021946042602130712061203210a186a684843281328671827140515421432150212130712061203210
private theorem box22007_2_gram23_checked : box22007_2_gram23.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box22007_2_gram23_run (by decide +kernel)

def box22007_2_gram21 : Tree 12 := .split 1 0x6072 1 2 (88456779951058) box22007_2_gram22 box22007_2_gram23
private theorem box22007_2_gram21_checked : box22007_2_gram21.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box22007_2_gram21_run box22007_2_gram21_left_eq box22007_2_gram21_right_eq box22007_2_gram22_checked box22007_2_gram23_checked

private def box22007_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram20_right.bind (run row22007Orientation.signs 10 0x9460427690434321946074604051637260727320))).map Grid.toRows)
private def box22007_2_gram24_run0 : Option (Grid 12) := box22007_2_gram24_run0Rows.map Grid.ofRows
private theorem box22007_2_gram24_run0_eq : (box22007_2_gram20_right.bind (run row22007Orientation.signs 10 0x9460427690434321946074604051637260727320)) = box22007_2_gram24_run0 := by decide +kernel

private theorem box22007_2_gram24_run : box22007_2_gram20_right.bind (run row22007Orientation.signs 10 0x9460427690434321946074604051637260727320) = box22007_2_gram24_run0 :=
  box22007_2_gram24_run0_eq

private def box22007_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram24_run0 0 0 1 2 (88456779951058) false).map Grid.toRows)
private def box22007_2_gram24_left : Option (Grid 12) := box22007_2_gram24_leftRows.map Grid.ofRows
private theorem box22007_2_gram24_left_eq : splitChild? row22007Orientation.signs box22007_2_gram24_run0 0 0 1 2 (88456779951058) false = box22007_2_gram24_left := by decide +kernel

private def box22007_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram24_run0 0 0 1 2 (88456779951058) true).map Grid.toRows)
private def box22007_2_gram24_right : Option (Grid 12) := box22007_2_gram24_rightRows.map Grid.ofRows
private theorem box22007_2_gram24_right_eq : splitChild? row22007Orientation.signs box22007_2_gram24_run0 0 0 1 2 (88456779951058) true = box22007_2_gram24_right := by decide +kernel

private def box22007_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram24_left.bind (run row22007Orientation.signs 32 0xa0b9a086b065a065b690a940a640a086b6959043b052803286718271a0518021956094606520a586a186b265b065a6849043853265328432813286718271405154215321432150216320712061203210))).map Grid.toRows)
private def box22007_2_gram25_run0 : Option (Grid 12) := box22007_2_gram25_run0Rows.map Grid.ofRows
private theorem box22007_2_gram25_run0_eq : (box22007_2_gram24_left.bind (run row22007Orientation.signs 32 0xa0b9a086b065a065b690a940a640a086b6959043b052803286718271a0518021956094606520a586a186b265b065a6849043853265328432813286718271405154215321432150216320712061203210)) = box22007_2_gram25_run0 := by decide +kernel

private def box22007_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram25_run0.bind (run row22007Orientation.signs 8 0xa0b9a086b065a065b690a940a640a086))).map Grid.toRows)
private def box22007_2_gram25_run32 : Option (Grid 12) := box22007_2_gram25_run32Rows.map Grid.ofRows
private theorem box22007_2_gram25_run32_eq : (box22007_2_gram25_run0.bind (run row22007Orientation.signs 8 0xa0b9a086b065a065b690a940a640a086)) = box22007_2_gram25_run32 := by decide +kernel

private theorem box22007_2_gram25_run : box22007_2_gram24_left.bind (run row22007Orientation.signs 40 0xa0b9a086b065a065b690a940a640a086b6959043b052803286718271a0518021956094606520a586a186b265b065a6849043853265328432813286718271405154215321432150216320712061203210) = box22007_2_gram25_run32 :=
  run_from_eq row22007Orientation.signs 32 8 0xa0b9a086b065a065b690a940a640a086b6959043b052803286718271a0518021956094606520a586a186b265b065a6849043853265328432813286718271405154215321432150216320712061203210 box22007_2_gram25_run0_eq (box22007_2_gram25_run32_eq)

def box22007_2_gram25 : Tree 12 := .close 40 0xa0b9a086b065a065b690a940a640a086b6959043b052803286718271a0518021956094606520a586a186b265b065a6849043853265328432813286718271405154215321432150216320712061203210
private theorem box22007_2_gram25_checked : box22007_2_gram25.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box22007_2_gram25_run (by decide +kernel)

private def box22007_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram24_right.bind (run row22007Orientation.signs 32 0xb094b0549043b4a0b4909460a086b065a065a684b69390436372b352b05265328432803286718271a05140515421732153214321502194604260213061203210a586a186b265a684a15465328432813286718571827140517521542153214321502121306320712061203210))).map Grid.toRows)
private def box22007_2_gram26_run0 : Option (Grid 12) := box22007_2_gram26_run0Rows.map Grid.ofRows
private theorem box22007_2_gram26_run0_eq : (box22007_2_gram24_right.bind (run row22007Orientation.signs 32 0xb094b0549043b4a0b4909460a086b065a065a684b69390436372b352b05265328432803286718271a05140515421732153214321502194604260213061203210a586a186b265a684a15465328432813286718571827140517521542153214321502121306320712061203210)) = box22007_2_gram26_run0 := by decide +kernel

private def box22007_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram26_run0.bind (run row22007Orientation.signs 22 0xb094b0549043b4a0b4909460a086b065a065a684b69390436372b352b05265328432803286718271a0514051))).map Grid.toRows)
private def box22007_2_gram26_run32 : Option (Grid 12) := box22007_2_gram26_run32Rows.map Grid.ofRows
private theorem box22007_2_gram26_run32_eq : (box22007_2_gram26_run0.bind (run row22007Orientation.signs 22 0xb094b0549043b4a0b4909460a086b065a065a684b69390436372b352b05265328432803286718271a0514051)) = box22007_2_gram26_run32 := by decide +kernel

private theorem box22007_2_gram26_run : box22007_2_gram24_right.bind (run row22007Orientation.signs 54 0xb094b0549043b4a0b4909460a086b065a065a684b69390436372b352b05265328432803286718271a05140515421732153214321502194604260213061203210a586a186b265a684a15465328432813286718571827140517521542153214321502121306320712061203210) = box22007_2_gram26_run32 :=
  run_from_eq row22007Orientation.signs 32 22 0xb094b0549043b4a0b4909460a086b065a065a684b69390436372b352b05265328432803286718271a05140515421732153214321502194604260213061203210a586a186b265a684a15465328432813286718571827140517521542153214321502121306320712061203210 box22007_2_gram26_run0_eq (box22007_2_gram26_run32_eq)

def box22007_2_gram26 : Tree 12 := .close 54 0xb094b0549043b4a0b4909460a086b065a065a684b69390436372b352b05265328432803286718271a05140515421732153214321502194604260213061203210a586a186b265a684a15465328432813286718571827140517521542153214321502121306320712061203210
private theorem box22007_2_gram26_checked : box22007_2_gram26.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box22007_2_gram26_run (by decide +kernel)

def box22007_2_gram24 : Tree 12 := .split 10 0x9460427690434321946074604051637260727320 1 2 (88456779951058) box22007_2_gram25 box22007_2_gram26
private theorem box22007_2_gram24_checked : box22007_2_gram24.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box22007_2_gram24_run box22007_2_gram24_left_eq box22007_2_gram24_right_eq box22007_2_gram25_checked box22007_2_gram26_checked

def box22007_2_gram20 : Tree 12 := .split 3 0x863282717120 0 7 (192050836879456) box22007_2_gram21 box22007_2_gram24
private theorem box22007_2_gram20_checked : box22007_2_gram20.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box22007_2_gram20_run box22007_2_gram20_left_eq box22007_2_gram20_right_eq box22007_2_gram21_checked box22007_2_gram24_checked

def box22007_2_gram16 : Tree 12 := .split 17 0x50212130321021303210213032102130321021306320321065425432432121303210 0 7 (179205482899601) box22007_2_gram17 box22007_2_gram20
theorem box22007_2_gram16_checked : box22007_2_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_2_gram16_run box22007_2_gram16_left_eq box22007_2_gram16_right_eq box22007_2_gram17_checked box22007_2_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

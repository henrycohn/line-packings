module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box10.Bounds

/-! # Gram checks for row 22007 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram19_left.bind (run row22007Orientation.signs 1 0x7420))).map Grid.toRows)
private def box22007_10_gram20_run0 : Option (Grid 12) := box22007_10_gram20_run0Rows.map Grid.ofRows
private theorem box22007_10_gram20_run0_eq : (box22007_10_gram19_left.bind (run row22007Orientation.signs 1 0x7420)) = box22007_10_gram20_run0 := by decide +kernel

private theorem box22007_10_gram20_run : box22007_10_gram19_left.bind (run row22007Orientation.signs 1 0x7420) = box22007_10_gram20_run0 :=
  box22007_10_gram20_run0_eq

private def box22007_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram20_run0 0 0 1 2 (69096919650119) false).map Grid.toRows)
private def box22007_10_gram20_left : Option (Grid 12) := box22007_10_gram20_leftRows.map Grid.ofRows
private theorem box22007_10_gram20_left_eq : splitChild? row22007Orientation.signs box22007_10_gram20_run0 0 0 1 2 (69096919650119) false = box22007_10_gram20_left := by decide +kernel

private def box22007_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram20_run0 0 0 1 2 (69096919650119) true).map Grid.toRows)
private def box22007_10_gram20_right : Option (Grid 12) := box22007_10_gram20_rightRows.map Grid.ofRows
private theorem box22007_10_gram20_right_eq : splitChild? row22007Orientation.signs box22007_10_gram20_run0 0 0 1 2 (69096919650119) true = box22007_10_gram20_right := by decide +kernel

private def box22007_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram20_left.bind (run row22007Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box22007_10_gram21_run0 : Option (Grid 12) := box22007_10_gram21_run0Rows.map Grid.ofRows
private theorem box22007_10_gram21_run0_eq : (box22007_10_gram20_left.bind (run row22007Orientation.signs 2 0x31203251)) = box22007_10_gram21_run0 := by decide +kernel

private theorem box22007_10_gram21_run : box22007_10_gram20_left.bind (run row22007Orientation.signs 2 0x31203251) = box22007_10_gram21_run0 :=
  box22007_10_gram21_run0_eq

def box22007_10_gram21 : Tree 12 := .close 2 0x31203251
private theorem box22007_10_gram21_checked : box22007_10_gram21.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box22007_10_gram21_run (by decide +kernel)

private def box22007_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram20_right.bind (run row22007Orientation.signs 6 0x863282715021632071203210))).map Grid.toRows)
private def box22007_10_gram22_run0 : Option (Grid 12) := box22007_10_gram22_run0Rows.map Grid.ofRows
private theorem box22007_10_gram22_run0_eq : (box22007_10_gram20_right.bind (run row22007Orientation.signs 6 0x863282715021632071203210)) = box22007_10_gram22_run0 := by decide +kernel

private theorem box22007_10_gram22_run : box22007_10_gram20_right.bind (run row22007Orientation.signs 6 0x863282715021632071203210) = box22007_10_gram22_run0 :=
  box22007_10_gram22_run0_eq

private def box22007_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram22_run0 0 0 0 7 (177991772298764) false).map Grid.toRows)
private def box22007_10_gram22_left : Option (Grid 12) := box22007_10_gram22_leftRows.map Grid.ofRows
private theorem box22007_10_gram22_left_eq : splitChild? row22007Orientation.signs box22007_10_gram22_run0 0 0 0 7 (177991772298764) false = box22007_10_gram22_left := by decide +kernel

private def box22007_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram22_run0 0 0 0 7 (177991772298764) true).map Grid.toRows)
private def box22007_10_gram22_right : Option (Grid 12) := box22007_10_gram22_rightRows.map Grid.ofRows
private theorem box22007_10_gram22_right_eq : splitChild? row22007Orientation.signs box22007_10_gram22_run0 0 0 0 7 (177991772298764) true = box22007_10_gram22_right := by decide +kernel

private def box22007_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram22_left.bind (run row22007Orientation.signs 32 0x4276a674a764904340515421432194607460427690434051542143219460746042769043405154217460427640515421432174604276405154219460746065206072))).map Grid.toRows)
private def box22007_10_gram23_run0 : Option (Grid 12) := box22007_10_gram23_run0Rows.map Grid.ofRows
private theorem box22007_10_gram23_run0_eq : (box22007_10_gram22_left.bind (run row22007Orientation.signs 32 0x4276a674a764904340515421432194607460427690434051542143219460746042769043405154217460427640515421432174604276405154219460746065206072)) = box22007_10_gram23_run0 := by decide +kernel

private def box22007_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram23_run0.bind (run row22007Orientation.signs 1 0x4276))).map Grid.toRows)
private def box22007_10_gram23_run32 : Option (Grid 12) := box22007_10_gram23_run32Rows.map Grid.ofRows
private theorem box22007_10_gram23_run32_eq : (box22007_10_gram23_run0.bind (run row22007Orientation.signs 1 0x4276)) = box22007_10_gram23_run32 := by decide +kernel

private theorem box22007_10_gram23_run : box22007_10_gram22_left.bind (run row22007Orientation.signs 33 0x4276a674a764904340515421432194607460427690434051542143219460746042769043405154217460427640515421432174604276405154219460746065206072) = box22007_10_gram23_run32 :=
  run_from_eq row22007Orientation.signs 32 1 0x4276a674a764904340515421432194607460427690434051542143219460746042769043405154217460427640515421432174604276405154219460746065206072 box22007_10_gram23_run0_eq (box22007_10_gram23_run32_eq)

private def box22007_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram23_run32 0 0 1 2 (76690720055387) false).map Grid.toRows)
private def box22007_10_gram23_left : Option (Grid 12) := box22007_10_gram23_leftRows.map Grid.ofRows
private theorem box22007_10_gram23_left_eq : splitChild? row22007Orientation.signs box22007_10_gram23_run32 0 0 1 2 (76690720055387) false = box22007_10_gram23_left := by decide +kernel

private def box22007_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram23_run32 0 0 1 2 (76690720055387) true).map Grid.toRows)
private def box22007_10_gram23_right : Option (Grid 12) := box22007_10_gram23_rightRows.map Grid.ofRows
private theorem box22007_10_gram23_right_eq : splitChild? row22007Orientation.signs box22007_10_gram23_run32 0 0 1 2 (76690720055387) true = box22007_10_gram23_right := by decide +kernel

private def box22007_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram23_left.bind (run row22007Orientation.signs 32 0xa094a043a382827140515421a9b094b0b4a09460a260a940a640a340a0b9a286a086b065904343218021b690a940a640a08642768675b065a684a06484939043b052853284328132803298718671827197609460746075206520a287b695b26595439143904361727532813282714051542173215321432150219560946071203210))).map Grid.toRows)
private def box22007_10_gram24_run0 : Option (Grid 12) := box22007_10_gram24_run0Rows.map Grid.ofRows
private theorem box22007_10_gram24_run0_eq : (box22007_10_gram23_left.bind (run row22007Orientation.signs 32 0xa094a043a382827140515421a9b094b0b4a09460a260a940a640a340a0b9a286a086b065904343218021b690a940a640a08642768675b065a684a06484939043b052853284328132803298718671827197609460746075206520a287b695b26595439143904361727532813282714051542173215321432150219560946071203210)) = box22007_10_gram24_run0 := by decide +kernel

private def box22007_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram24_run0.bind (run row22007Orientation.signs 32 0xa094a043a382827140515421a9b094b0b4a09460a260a940a640a340a0b9a286a086b065904343218021b690a940a640a08642768675b065a684a06484939043b052))).map Grid.toRows)
private def box22007_10_gram24_run32 : Option (Grid 12) := box22007_10_gram24_run32Rows.map Grid.ofRows
private theorem box22007_10_gram24_run32_eq : (box22007_10_gram24_run0.bind (run row22007Orientation.signs 32 0xa094a043a382827140515421a9b094b0b4a09460a260a940a640a340a0b9a286a086b065904343218021b690a940a640a08642768675b065a684a06484939043b052)) = box22007_10_gram24_run32 := by decide +kernel

private def box22007_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram24_run32.bind (run row22007Orientation.signs 1 0xa094))).map Grid.toRows)
private def box22007_10_gram24_run64 : Option (Grid 12) := box22007_10_gram24_run64Rows.map Grid.ofRows
private theorem box22007_10_gram24_run64_eq : (box22007_10_gram24_run32.bind (run row22007Orientation.signs 1 0xa094)) = box22007_10_gram24_run64 := by decide +kernel

private theorem box22007_10_gram24_run : box22007_10_gram23_left.bind (run row22007Orientation.signs 65 0xa094a043a382827140515421a9b094b0b4a09460a260a940a640a340a0b9a286a086b065904343218021b690a940a640a08642768675b065a684a06484939043b052853284328132803298718671827197609460746075206520a287b695b26595439143904361727532813282714051542173215321432150219560946071203210) = box22007_10_gram24_run64 :=
  run_from_eq row22007Orientation.signs 32 33 0xa094a043a382827140515421a9b094b0b4a09460a260a940a640a340a0b9a286a086b065904343218021b690a940a640a08642768675b065a684a06484939043b052853284328132803298718671827197609460746075206520a287b695b26595439143904361727532813282714051542173215321432150219560946071203210 box22007_10_gram24_run0_eq (run_from_eq row22007Orientation.signs 32 1 0xa094a043a382827140515421a9b094b0b4a09460a260a940a640a340a0b9a286a086b065904343218021b690a940a640a08642768675b065a684a06484939043b052 box22007_10_gram24_run32_eq (box22007_10_gram24_run64_eq))

def box22007_10_gram24 : Tree 12 := .close 65 0xa094a043a382827140515421a9b094b0b4a09460a260a940a640a340a0b9a286a086b065904343218021b690a940a640a08642768675b065a684a06484939043b052853284328132803298718671827197609460746075206520a287b695b26595439143904361727532813282714051542173215321432150219560946071203210
private theorem box22007_10_gram24_checked : box22007_10_gram24.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box22007_10_gram24_run (by decide +kernel)

private def box22007_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram23_right.bind (run row22007Orientation.signs 32 0xba64a6b0b6a0b4a0b690b4909460a640a0b9b0a9a086a9b5b065a06590434321b69095609460a940a64095baa5b9a586a0864276b065a065954390438671405154214321956094607460a940a640a586a0864276b69595439043b052853281328032867182714051542143219560946074604260a6406520a086b265a684a0649043617284328132803286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_10_gram25_run0 : Option (Grid 12) := box22007_10_gram25_run0Rows.map Grid.ofRows
private theorem box22007_10_gram25_run0_eq : (box22007_10_gram23_right.bind (run row22007Orientation.signs 32 0xba64a6b0b6a0b4a0b690b4909460a640a0b9b0a9a086a9b5b065a06590434321b69095609460a940a64095baa5b9a586a0864276b065a065954390438671405154214321956094607460a940a640a586a0864276b69595439043b052853281328032867182714051542143219560946074604260a6406520a086b265a684a0649043617284328132803286718271405154215321432150219460712061203210)) = box22007_10_gram25_run0 := by decide +kernel

private def box22007_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram25_run0.bind (run row22007Orientation.signs 32 0xba64a6b0b6a0b4a0b690b4909460a640a0b9b0a9a086a9b5b065a06590434321b69095609460a940a64095baa5b9a586a0864276b065a065954390438671405154214321956094607460a940a640a586a0864276b69595439043b05285328132))).map Grid.toRows)
private def box22007_10_gram25_run32 : Option (Grid 12) := box22007_10_gram25_run32Rows.map Grid.ofRows
private theorem box22007_10_gram25_run32_eq : (box22007_10_gram25_run0.bind (run row22007Orientation.signs 32 0xba64a6b0b6a0b4a0b690b4909460a640a0b9b0a9a086a9b5b065a06590434321b69095609460a940a64095baa5b9a586a0864276b065a065954390438671405154214321956094607460a940a640a586a0864276b69595439043b05285328132)) = box22007_10_gram25_run32 := by decide +kernel

private def box22007_10_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram25_run32.bind (run row22007Orientation.signs 16 0xba64a6b0b6a0b4a0b690b4909460a640a0b9b0a9a086a9b5b065a06590434321))).map Grid.toRows)
private def box22007_10_gram25_run64 : Option (Grid 12) := box22007_10_gram25_run64Rows.map Grid.ofRows
private theorem box22007_10_gram25_run64_eq : (box22007_10_gram25_run32.bind (run row22007Orientation.signs 16 0xba64a6b0b6a0b4a0b690b4909460a640a0b9b0a9a086a9b5b065a06590434321)) = box22007_10_gram25_run64 := by decide +kernel

private theorem box22007_10_gram25_run : box22007_10_gram23_right.bind (run row22007Orientation.signs 80 0xba64a6b0b6a0b4a0b690b4909460a640a0b9b0a9a086a9b5b065a06590434321b69095609460a940a64095baa5b9a586a0864276b065a065954390438671405154214321956094607460a940a640a586a0864276b69595439043b052853281328032867182714051542143219560946074604260a6406520a086b265a684a0649043617284328132803286718271405154215321432150219460712061203210) = box22007_10_gram25_run64 :=
  run_from_eq row22007Orientation.signs 32 48 0xba64a6b0b6a0b4a0b690b4909460a640a0b9b0a9a086a9b5b065a06590434321b69095609460a940a64095baa5b9a586a0864276b065a065954390438671405154214321956094607460a940a640a586a0864276b69595439043b052853281328032867182714051542143219560946074604260a6406520a086b265a684a0649043617284328132803286718271405154215321432150219460712061203210 box22007_10_gram25_run0_eq (run_from_eq row22007Orientation.signs 32 16 0xba64a6b0b6a0b4a0b690b4909460a640a0b9b0a9a086a9b5b065a06590434321b69095609460a940a64095baa5b9a586a0864276b065a065954390438671405154214321956094607460a940a640a586a0864276b69595439043b05285328132 box22007_10_gram25_run32_eq (box22007_10_gram25_run64_eq))

def box22007_10_gram25 : Tree 12 := .close 80 0xba64a6b0b6a0b4a0b690b4909460a640a0b9b0a9a086a9b5b065a06590434321b69095609460a940a64095baa5b9a586a0864276b065a065954390438671405154214321956094607460a940a640a586a0864276b69595439043b052853281328032867182714051542143219560946074604260a6406520a086b265a684a0649043617284328132803286718271405154215321432150219460712061203210
private theorem box22007_10_gram25_checked : box22007_10_gram25.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box22007_10_gram25_run (by decide +kernel)

def box22007_10_gram23 : Tree 12 := .split 33 0x4276a674a764904340515421432194607460427690434051542143219460746042769043405154217460427640515421432174604276405154219460746065206072 1 2 (76690720055387) box22007_10_gram24 box22007_10_gram25
private theorem box22007_10_gram23_checked : box22007_10_gram23.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box22007_10_gram23_run box22007_10_gram23_left_eq box22007_10_gram23_right_eq box22007_10_gram24_checked box22007_10_gram25_checked

private def box22007_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram22_right.bind (run row22007Orientation.signs 27 0x427690438132827194607460904381324051542143219460427690439460746082714051542142767460652060724051542143217120))).map Grid.toRows)
private def box22007_10_gram26_run0 : Option (Grid 12) := box22007_10_gram26_run0Rows.map Grid.ofRows
private theorem box22007_10_gram26_run0_eq : (box22007_10_gram22_right.bind (run row22007Orientation.signs 27 0x427690438132827194607460904381324051542143219460427690439460746082714051542142767460652060724051542143217120)) = box22007_10_gram26_run0 := by decide +kernel

private theorem box22007_10_gram26_run : box22007_10_gram22_right.bind (run row22007Orientation.signs 27 0x427690438132827194607460904381324051542143219460427690439460746082714051542142767460652060724051542143217120) = box22007_10_gram26_run0 :=
  box22007_10_gram26_run0_eq

private def box22007_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram26_run0 0 0 1 2 (76690720055387) false).map Grid.toRows)
private def box22007_10_gram26_left : Option (Grid 12) := box22007_10_gram26_leftRows.map Grid.ofRows
private theorem box22007_10_gram26_left_eq : splitChild? row22007Orientation.signs box22007_10_gram26_run0 0 0 1 2 (76690720055387) false = box22007_10_gram26_left := by decide +kernel

private def box22007_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram26_run0 0 0 1 2 (76690720055387) true).map Grid.toRows)
private def box22007_10_gram26_right : Option (Grid 12) := box22007_10_gram26_rightRows.map Grid.ofRows
private theorem box22007_10_gram26_right_eq : splitChild? row22007Orientation.signs box22007_10_gram26_run0 0 0 1 2 (76690720055387) true = box22007_10_gram26_right := by decide +kernel

private def box22007_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram26_left.bind (run row22007Orientation.signs 32 0x86b5b8a48532843286718271b4a0b690b4909460a0b9a086b065a06590438132867182714051542143218021b6909460a940a640a586a0864276b695b065a684a064904385328432813280328671827180219560946074606520a684904361728432813286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_10_gram27_run0 : Option (Grid 12) := box22007_10_gram27_run0Rows.map Grid.ofRows
private theorem box22007_10_gram27_run0_eq : (box22007_10_gram26_left.bind (run row22007Orientation.signs 32 0x86b5b8a48532843286718271b4a0b690b4909460a0b9a086b065a06590438132867182714051542143218021b6909460a940a640a586a0864276b695b065a684a064904385328432813280328671827180219560946074606520a684904361728432813286718271405154215321432150219460712061203210)) = box22007_10_gram27_run0 := by decide +kernel

private def box22007_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram27_run0.bind (run row22007Orientation.signs 29 0x86b5b8a48532843286718271b4a0b690b4909460a0b9a086b065a06590438132867182714051542143218021b6909460a940a640a586a0864276))).map Grid.toRows)
private def box22007_10_gram27_run32 : Option (Grid 12) := box22007_10_gram27_run32Rows.map Grid.ofRows
private theorem box22007_10_gram27_run32_eq : (box22007_10_gram27_run0.bind (run row22007Orientation.signs 29 0x86b5b8a48532843286718271b4a0b690b4909460a0b9a086b065a06590438132867182714051542143218021b6909460a940a640a586a0864276)) = box22007_10_gram27_run32 := by decide +kernel

private theorem box22007_10_gram27_run : box22007_10_gram26_left.bind (run row22007Orientation.signs 61 0x86b5b8a48532843286718271b4a0b690b4909460a0b9a086b065a06590438132867182714051542143218021b6909460a940a640a586a0864276b695b065a684a064904385328432813280328671827180219560946074606520a684904361728432813286718271405154215321432150219460712061203210) = box22007_10_gram27_run32 :=
  run_from_eq row22007Orientation.signs 32 29 0x86b5b8a48532843286718271b4a0b690b4909460a0b9a086b065a06590438132867182714051542143218021b6909460a940a640a586a0864276b695b065a684a064904385328432813280328671827180219560946074606520a684904361728432813286718271405154215321432150219460712061203210 box22007_10_gram27_run0_eq (box22007_10_gram27_run32_eq)

def box22007_10_gram27 : Tree 12 := .close 61 0x86b5b8a48532843286718271b4a0b690b4909460a0b9a086b065a06590438132867182714051542143218021b6909460a940a640a586a0864276b695b065a684a064904385328432813280328671827180219560946074606520a684904361728432813286718271405154215321432150219460712061203210
private theorem box22007_10_gram27_checked : box22007_10_gram27.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box22007_10_gram27_run (by decide +kernel)

private def box22007_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram26_right.bind (run row22007Orientation.signs 32 0xb0a6b096a0868076a6b586b5b685b065a0b4b8a4b4a0b690b4909460a640a5b9a0b9a586a086b065a0659043853284328032867182718021b6909460a940a640a586a086b6959043b0528532813280328671827140515421432195609460a640a0864276b265b065a684a064904384328132803286718271b690946074606520b065a68490436172843281328671827140515421532143215021712061203210))).map Grid.toRows)
private def box22007_10_gram28_run0 : Option (Grid 12) := box22007_10_gram28_run0Rows.map Grid.ofRows
private theorem box22007_10_gram28_run0_eq : (box22007_10_gram26_right.bind (run row22007Orientation.signs 32 0xb0a6b096a0868076a6b586b5b685b065a0b4b8a4b4a0b690b4909460a640a5b9a0b9a586a086b065a0659043853284328032867182718021b6909460a940a640a586a086b6959043b0528532813280328671827140515421432195609460a640a0864276b265b065a684a064904384328132803286718271b690946074606520b065a68490436172843281328671827140515421532143215021712061203210)) = box22007_10_gram28_run0 := by decide +kernel

private def box22007_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram28_run0.bind (run row22007Orientation.signs 32 0xb0a6b096a0868076a6b586b5b685b065a0b4b8a4b4a0b690b4909460a640a5b9a0b9a586a086b065a0659043853284328032867182718021b6909460a940a640a586a086b6959043b0528532813280328671827140515421432195609460a640))).map Grid.toRows)
private def box22007_10_gram28_run32 : Option (Grid 12) := box22007_10_gram28_run32Rows.map Grid.ofRows
private theorem box22007_10_gram28_run32_eq : (box22007_10_gram28_run0.bind (run row22007Orientation.signs 32 0xb0a6b096a0868076a6b586b5b685b065a0b4b8a4b4a0b690b4909460a640a5b9a0b9a586a086b065a0659043853284328032867182718021b6909460a940a640a586a086b6959043b0528532813280328671827140515421432195609460a640)) = box22007_10_gram28_run32 := by decide +kernel

private def box22007_10_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram28_run32.bind (run row22007Orientation.signs 16 0xb0a6b096a0868076a6b586b5b685b065a0b4b8a4b4a0b690b4909460a640a5b9))).map Grid.toRows)
private def box22007_10_gram28_run64 : Option (Grid 12) := box22007_10_gram28_run64Rows.map Grid.ofRows
private theorem box22007_10_gram28_run64_eq : (box22007_10_gram28_run32.bind (run row22007Orientation.signs 16 0xb0a6b096a0868076a6b586b5b685b065a0b4b8a4b4a0b690b4909460a640a5b9)) = box22007_10_gram28_run64 := by decide +kernel

private theorem box22007_10_gram28_run : box22007_10_gram26_right.bind (run row22007Orientation.signs 80 0xb0a6b096a0868076a6b586b5b685b065a0b4b8a4b4a0b690b4909460a640a5b9a0b9a586a086b065a0659043853284328032867182718021b6909460a940a640a586a086b6959043b0528532813280328671827140515421432195609460a640a0864276b265b065a684a064904384328132803286718271b690946074606520b065a68490436172843281328671827140515421532143215021712061203210) = box22007_10_gram28_run64 :=
  run_from_eq row22007Orientation.signs 32 48 0xb0a6b096a0868076a6b586b5b685b065a0b4b8a4b4a0b690b4909460a640a5b9a0b9a586a086b065a0659043853284328032867182718021b6909460a940a640a586a086b6959043b0528532813280328671827140515421432195609460a640a0864276b265b065a684a064904384328132803286718271b690946074606520b065a68490436172843281328671827140515421532143215021712061203210 box22007_10_gram28_run0_eq (run_from_eq row22007Orientation.signs 32 16 0xb0a6b096a0868076a6b586b5b685b065a0b4b8a4b4a0b690b4909460a640a5b9a0b9a586a086b065a0659043853284328032867182718021b6909460a940a640a586a086b6959043b0528532813280328671827140515421432195609460a640 box22007_10_gram28_run32_eq (box22007_10_gram28_run64_eq))

def box22007_10_gram28 : Tree 12 := .close 80 0xb0a6b096a0868076a6b586b5b685b065a0b4b8a4b4a0b690b4909460a640a5b9a0b9a586a086b065a0659043853284328032867182718021b6909460a940a640a586a086b6959043b0528532813280328671827140515421432195609460a640a0864276b265b065a684a064904384328132803286718271b690946074606520b065a68490436172843281328671827140515421532143215021712061203210
private theorem box22007_10_gram28_checked : box22007_10_gram28.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box22007_10_gram28_run (by decide +kernel)

def box22007_10_gram26 : Tree 12 := .split 27 0x427690438132827194607460904381324051542143219460427690439460746082714051542142767460652060724051542143217120 1 2 (76690720055387) box22007_10_gram27 box22007_10_gram28
private theorem box22007_10_gram26_checked : box22007_10_gram26.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box22007_10_gram26_run box22007_10_gram26_left_eq box22007_10_gram26_right_eq box22007_10_gram27_checked box22007_10_gram28_checked

def box22007_10_gram22 : Tree 12 := .split 6 0x863282715021632071203210 0 7 (177991772298764) box22007_10_gram23 box22007_10_gram26
private theorem box22007_10_gram22_checked : box22007_10_gram22.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box22007_10_gram22_run box22007_10_gram22_left_eq box22007_10_gram22_right_eq box22007_10_gram23_checked box22007_10_gram26_checked

def box22007_10_gram20 : Tree 12 := .split 1 0x7420 1 2 (69096919650119) box22007_10_gram21 box22007_10_gram22
theorem box22007_10_gram20_checked : box22007_10_gram20.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box22007_10_gram20_run box22007_10_gram20_left_eq box22007_10_gram20_right_eq box22007_10_gram21_checked box22007_10_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

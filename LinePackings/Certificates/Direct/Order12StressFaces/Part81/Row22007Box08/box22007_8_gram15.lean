module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box08.Bounds

/-! # Gram checks for row 22007 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram5_right.bind (run row22007Orientation.signs 2 0x74206543))).map Grid.toRows)
private def box22007_8_gram15_run0 : Option (Grid 12) := box22007_8_gram15_run0Rows.map Grid.ofRows
private theorem box22007_8_gram15_run0_eq : (box22007_8_gram5_right.bind (run row22007Orientation.signs 2 0x74206543)) = box22007_8_gram15_run0 := by decide +kernel

private theorem box22007_8_gram15_run : box22007_8_gram5_right.bind (run row22007Orientation.signs 2 0x74206543) = box22007_8_gram15_run0 :=
  box22007_8_gram15_run0_eq

private def box22007_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram15_run0 0 0 0 7 (191169129983725) false).map Grid.toRows)
private def box22007_8_gram15_left : Option (Grid 12) := box22007_8_gram15_leftRows.map Grid.ofRows
private theorem box22007_8_gram15_left_eq : splitChild? row22007Orientation.signs box22007_8_gram15_run0 0 0 0 7 (191169129983725) false = box22007_8_gram15_left := by decide +kernel

private def box22007_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram15_run0 0 0 0 7 (191169129983725) true).map Grid.toRows)
private def box22007_8_gram15_right : Option (Grid 12) := box22007_8_gram15_rightRows.map Grid.ofRows
private theorem box22007_8_gram15_right_eq : splitChild? row22007Orientation.signs box22007_8_gram15_run0 0 0 0 7 (191169129983725) true = box22007_8_gram15_right := by decide +kernel

private def box22007_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram15_left.bind (run row22007Orientation.signs 3 0x867282717120))).map Grid.toRows)
private def box22007_8_gram16_run0 : Option (Grid 12) := box22007_8_gram16_run0Rows.map Grid.ofRows
private theorem box22007_8_gram16_run0_eq : (box22007_8_gram15_left.bind (run row22007Orientation.signs 3 0x867282717120)) = box22007_8_gram16_run0 := by decide +kernel

private theorem box22007_8_gram16_run : box22007_8_gram15_left.bind (run row22007Orientation.signs 3 0x867282717120) = box22007_8_gram16_run0 :=
  box22007_8_gram16_run0_eq

private def box22007_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram16_run0 0 0 1 2 (67419924246324) false).map Grid.toRows)
private def box22007_8_gram16_left : Option (Grid 12) := box22007_8_gram16_leftRows.map Grid.ofRows
private theorem box22007_8_gram16_left_eq : splitChild? row22007Orientation.signs box22007_8_gram16_run0 0 0 1 2 (67419924246324) false = box22007_8_gram16_left := by decide +kernel

private def box22007_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram16_run0 0 0 1 2 (67419924246324) true).map Grid.toRows)
private def box22007_8_gram16_right : Option (Grid 12) := box22007_8_gram16_rightRows.map Grid.ofRows
private theorem box22007_8_gram16_right_eq : splitChild? row22007Orientation.signs box22007_8_gram16_run0 0 0 1 2 (67419924246324) true = box22007_8_gram16_right := by decide +kernel

private def box22007_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram16_left.bind (run row22007Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box22007_8_gram17_run0 : Option (Grid 12) := box22007_8_gram17_run0Rows.map Grid.ofRows
private theorem box22007_8_gram17_run0_eq : (box22007_8_gram16_left.bind (run row22007Orientation.signs 2 0x31203251)) = box22007_8_gram17_run0 := by decide +kernel

private theorem box22007_8_gram17_run : box22007_8_gram16_left.bind (run row22007Orientation.signs 2 0x31203251) = box22007_8_gram17_run0 :=
  box22007_8_gram17_run0_eq

def box22007_8_gram17 : Tree 12 := .close 2 0x31203251
private theorem box22007_8_gram17_checked : box22007_8_gram17.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram17_run (by decide +kernel)

private def box22007_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram16_right.bind (run row22007Orientation.signs 2 0x50213210))).map Grid.toRows)
private def box22007_8_gram18_run0 : Option (Grid 12) := box22007_8_gram18_run0Rows.map Grid.ofRows
private theorem box22007_8_gram18_run0_eq : (box22007_8_gram16_right.bind (run row22007Orientation.signs 2 0x50213210)) = box22007_8_gram18_run0 := by decide +kernel

private theorem box22007_8_gram18_run : box22007_8_gram16_right.bind (run row22007Orientation.signs 2 0x50213210) = box22007_8_gram18_run0 :=
  box22007_8_gram18_run0_eq

private def box22007_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram18_run0 0 0 0 7 (183197291825133) false).map Grid.toRows)
private def box22007_8_gram18_left : Option (Grid 12) := box22007_8_gram18_leftRows.map Grid.ofRows
private theorem box22007_8_gram18_left_eq : splitChild? row22007Orientation.signs box22007_8_gram18_run0 0 0 0 7 (183197291825133) false = box22007_8_gram18_left := by decide +kernel

private def box22007_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram18_run0 0 0 0 7 (183197291825133) true).map Grid.toRows)
private def box22007_8_gram18_right : Option (Grid 12) := box22007_8_gram18_rightRows.map Grid.ofRows
private theorem box22007_8_gram18_right_eq : splitChild? row22007Orientation.signs box22007_8_gram18_run0 0 0 0 7 (183197291825133) true = box22007_8_gram18_right := by decide +kernel

private def box22007_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram18_left.bind (run row22007Orientation.signs 32 0xa6849043843281328671827140515421432194604276904381328271946074609043813282714051542143219460427690438132946074606520617260728271405154217120))).map Grid.toRows)
private def box22007_8_gram19_run0 : Option (Grid 12) := box22007_8_gram19_run0Rows.map Grid.ofRows
private theorem box22007_8_gram19_run0_eq : (box22007_8_gram18_left.bind (run row22007Orientation.signs 32 0xa6849043843281328671827140515421432194604276904381328271946074609043813282714051542143219460427690438132946074606520617260728271405154217120)) = box22007_8_gram19_run0 := by decide +kernel

private def box22007_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram19_run0.bind (run row22007Orientation.signs 3 0xa68490438432))).map Grid.toRows)
private def box22007_8_gram19_run32 : Option (Grid 12) := box22007_8_gram19_run32Rows.map Grid.ofRows
private theorem box22007_8_gram19_run32_eq : (box22007_8_gram19_run0.bind (run row22007Orientation.signs 3 0xa68490438432)) = box22007_8_gram19_run32 := by decide +kernel

private theorem box22007_8_gram19_run : box22007_8_gram18_left.bind (run row22007Orientation.signs 35 0xa6849043843281328671827140515421432194604276904381328271946074609043813282714051542143219460427690438132946074606520617260728271405154217120) = box22007_8_gram19_run32 :=
  run_from_eq row22007Orientation.signs 32 3 0xa6849043843281328671827140515421432194604276904381328271946074609043813282714051542143219460427690438132946074606520617260728271405154217120 box22007_8_gram19_run0_eq (box22007_8_gram19_run32_eq)

private def box22007_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram19_run32 0 0 1 2 (75077520755893) false).map Grid.toRows)
private def box22007_8_gram19_left : Option (Grid 12) := box22007_8_gram19_leftRows.map Grid.ofRows
private theorem box22007_8_gram19_left_eq : splitChild? row22007Orientation.signs box22007_8_gram19_run32 0 0 1 2 (75077520755893) false = box22007_8_gram19_left := by decide +kernel

private def box22007_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram19_run32 0 0 1 2 (75077520755893) true).map Grid.toRows)
private def box22007_8_gram19_right : Option (Grid 12) := box22007_8_gram19_rightRows.map Grid.ofRows
private theorem box22007_8_gram19_right_eq : splitChild? row22007Orientation.signs box22007_8_gram19_run32 0 0 1 2 (75077520755893) true = box22007_8_gram19_right := by decide +kernel

private def box22007_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram19_left.bind (run row22007Orientation.signs 32 0xa253a243a382a3528271a251a5b9a586a286a186a9b585328132867182719560a940a6406520a287a586a086a684a764a064a1549043617285328432813280328671827140515421532143215021712061203210))).map Grid.toRows)
private def box22007_8_gram20_run0 : Option (Grid 12) := box22007_8_gram20_run0Rows.map Grid.ofRows
private theorem box22007_8_gram20_run0_eq : (box22007_8_gram19_left.bind (run row22007Orientation.signs 32 0xa253a243a382a3528271a251a5b9a586a286a186a9b585328132867182719560a940a6406520a287a586a086a684a764a064a1549043617285328432813280328671827140515421532143215021712061203210)) = box22007_8_gram20_run0 := by decide +kernel

private def box22007_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram20_run0.bind (run row22007Orientation.signs 10 0xa253a243a382a3528271a251a5b9a586a286a186))).map Grid.toRows)
private def box22007_8_gram20_run32 : Option (Grid 12) := box22007_8_gram20_run32Rows.map Grid.ofRows
private theorem box22007_8_gram20_run32_eq : (box22007_8_gram20_run0.bind (run row22007Orientation.signs 10 0xa253a243a382a3528271a251a5b9a586a286a186)) = box22007_8_gram20_run32 := by decide +kernel

private theorem box22007_8_gram20_run : box22007_8_gram19_left.bind (run row22007Orientation.signs 42 0xa253a243a382a3528271a251a5b9a586a286a186a9b585328132867182719560a940a6406520a287a586a086a684a764a064a1549043617285328432813280328671827140515421532143215021712061203210) = box22007_8_gram20_run32 :=
  run_from_eq row22007Orientation.signs 32 10 0xa253a243a382a3528271a251a5b9a586a286a186a9b585328132867182719560a940a6406520a287a586a086a684a764a064a1549043617285328432813280328671827140515421532143215021712061203210 box22007_8_gram20_run0_eq (box22007_8_gram20_run32_eq)

def box22007_8_gram20 : Tree 12 := .close 42 0xa253a243a382a3528271a251a5b9a586a286a186a9b585328132867182719560a940a6406520a287a586a086a684a764a064a1549043617285328432813280328671827140515421532143215021712061203210
private theorem box22007_8_gram20_checked : box22007_8_gram20.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram20_run (by decide +kernel)

private def box22007_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram19_right.bind (run row22007Orientation.signs 32 0xa9b59560a94095baa5b9a586a086a9b5a065904385328032867182714051542195609460a940a6406520a586a0864276a684a064904361728532843281328032867182714051542153214321502194607460712061203210))).map Grid.toRows)
private def box22007_8_gram21_run0 : Option (Grid 12) := box22007_8_gram21_run0Rows.map Grid.ofRows
private theorem box22007_8_gram21_run0_eq : (box22007_8_gram19_right.bind (run row22007Orientation.signs 32 0xa9b59560a94095baa5b9a586a086a9b5a065904385328032867182714051542195609460a940a6406520a586a0864276a684a064904361728532843281328032867182714051542153214321502194607460712061203210)) = box22007_8_gram21_run0 := by decide +kernel

private def box22007_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram21_run0.bind (run row22007Orientation.signs 12 0xa9b59560a94095baa5b9a586a086a9b5a065904385328032))).map Grid.toRows)
private def box22007_8_gram21_run32 : Option (Grid 12) := box22007_8_gram21_run32Rows.map Grid.ofRows
private theorem box22007_8_gram21_run32_eq : (box22007_8_gram21_run0.bind (run row22007Orientation.signs 12 0xa9b59560a94095baa5b9a586a086a9b5a065904385328032)) = box22007_8_gram21_run32 := by decide +kernel

private theorem box22007_8_gram21_run : box22007_8_gram19_right.bind (run row22007Orientation.signs 44 0xa9b59560a94095baa5b9a586a086a9b5a065904385328032867182714051542195609460a940a6406520a586a0864276a684a064904361728532843281328032867182714051542153214321502194607460712061203210) = box22007_8_gram21_run32 :=
  run_from_eq row22007Orientation.signs 32 12 0xa9b59560a94095baa5b9a586a086a9b5a065904385328032867182714051542195609460a940a6406520a586a0864276a684a064904361728532843281328032867182714051542153214321502194607460712061203210 box22007_8_gram21_run0_eq (box22007_8_gram21_run32_eq)

def box22007_8_gram21 : Tree 12 := .close 44 0xa9b59560a94095baa5b9a586a086a9b5a065904385328032867182714051542195609460a940a6406520a586a0864276a684a064904361728532843281328032867182714051542153214321502194607460712061203210
private theorem box22007_8_gram21_checked : box22007_8_gram21.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box22007_8_gram21_run (by decide +kernel)

def box22007_8_gram19 : Tree 12 := .split 35 0xa6849043843281328671827140515421432194604276904381328271946074609043813282714051542143219460427690438132946074606520617260728271405154217120 1 2 (75077520755893) box22007_8_gram20 box22007_8_gram21
private theorem box22007_8_gram19_checked : box22007_8_gram19.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box22007_8_gram19_run box22007_8_gram19_left_eq box22007_8_gram19_right_eq box22007_8_gram20_checked box22007_8_gram21_checked

private def box22007_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram18_right.bind (run row22007Orientation.signs 32 0x4276a68490438132867182719460746090438132827140515421432194604276904384328132827194607460904381328271405154214321946042769043813282719460746090438132827140515421432194604276746065206120607281328271405154217120))).map Grid.toRows)
private def box22007_8_gram22_run0 : Option (Grid 12) := box22007_8_gram22_run0Rows.map Grid.ofRows
private theorem box22007_8_gram22_run0_eq : (box22007_8_gram18_right.bind (run row22007Orientation.signs 32 0x4276a68490438132867182719460746090438132827140515421432194604276904384328132827194607460904381328271405154214321946042769043813282719460746090438132827140515421432194604276746065206120607281328271405154217120)) = box22007_8_gram22_run0 := by decide +kernel

private def box22007_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram22_run0.bind (run row22007Orientation.signs 20 0x4276a684904381328671827194607460904381328271405154214321946042769043843281328271))).map Grid.toRows)
private def box22007_8_gram22_run32 : Option (Grid 12) := box22007_8_gram22_run32Rows.map Grid.ofRows
private theorem box22007_8_gram22_run32_eq : (box22007_8_gram22_run0.bind (run row22007Orientation.signs 20 0x4276a684904381328671827194607460904381328271405154214321946042769043843281328271)) = box22007_8_gram22_run32 := by decide +kernel

private theorem box22007_8_gram22_run : box22007_8_gram18_right.bind (run row22007Orientation.signs 52 0x4276a68490438132867182719460746090438132827140515421432194604276904384328132827194607460904381328271405154214321946042769043813282719460746090438132827140515421432194604276746065206120607281328271405154217120) = box22007_8_gram22_run32 :=
  run_from_eq row22007Orientation.signs 32 20 0x4276a68490438132867182719460746090438132827140515421432194604276904384328132827194607460904381328271405154214321946042769043813282719460746090438132827140515421432194604276746065206120607281328271405154217120 box22007_8_gram22_run0_eq (box22007_8_gram22_run32_eq)

private def box22007_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram22_run32 0 0 1 2 (75077520755893) false).map Grid.toRows)
private def box22007_8_gram22_left : Option (Grid 12) := box22007_8_gram22_leftRows.map Grid.ofRows
private theorem box22007_8_gram22_left_eq : splitChild? row22007Orientation.signs box22007_8_gram22_run32 0 0 1 2 (75077520755893) false = box22007_8_gram22_left := by decide +kernel

private def box22007_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram22_run32 0 0 1 2 (75077520755893) true).map Grid.toRows)
private def box22007_8_gram22_right : Option (Grid 12) := box22007_8_gram22_rightRows.map Grid.ofRows
private theorem box22007_8_gram22_right_eq : splitChild? row22007Orientation.signs box22007_8_gram22_run32 0 0 1 2 (75077520755893) true = box22007_8_gram22_right := by decide +kernel

private def box22007_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram22_left.bind (run row22007Orientation.signs 32 0x628786a585328271a640a5b9a586a086a9b5a06581328671827180219560a940a6406520a586a086a684a0649043617285328432813280328671827140515421532143215021712061203210))).map Grid.toRows)
private def box22007_8_gram23_run0 : Option (Grid 12) := box22007_8_gram23_run0Rows.map Grid.ofRows
private theorem box22007_8_gram23_run0_eq : (box22007_8_gram22_left.bind (run row22007Orientation.signs 32 0x628786a585328271a640a5b9a586a086a9b5a06581328671827180219560a940a6406520a586a086a684a0649043617285328432813280328671827140515421532143215021712061203210)) = box22007_8_gram23_run0 := by decide +kernel

private def box22007_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram23_run0.bind (run row22007Orientation.signs 6 0x628786a585328271a640a5b9))).map Grid.toRows)
private def box22007_8_gram23_run32 : Option (Grid 12) := box22007_8_gram23_run32Rows.map Grid.ofRows
private theorem box22007_8_gram23_run32_eq : (box22007_8_gram23_run0.bind (run row22007Orientation.signs 6 0x628786a585328271a640a5b9)) = box22007_8_gram23_run32 := by decide +kernel

private theorem box22007_8_gram23_run : box22007_8_gram22_left.bind (run row22007Orientation.signs 38 0x628786a585328271a640a5b9a586a086a9b5a06581328671827180219560a940a6406520a586a086a684a0649043617285328432813280328671827140515421532143215021712061203210) = box22007_8_gram23_run32 :=
  run_from_eq row22007Orientation.signs 32 6 0x628786a585328271a640a5b9a586a086a9b5a06581328671827180219560a940a6406520a586a086a684a0649043617285328432813280328671827140515421532143215021712061203210 box22007_8_gram23_run0_eq (box22007_8_gram23_run32_eq)

def box22007_8_gram23 : Tree 12 := .close 38 0x628786a585328271a640a5b9a586a086a9b5a06581328671827180219560a940a6406520a586a086a684a0649043617285328432813280328671827140515421532143215021712061203210
private theorem box22007_8_gram23_checked : box22007_8_gram23.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram23_run (by decide +kernel)

private def box22007_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram22_right.bind (run row22007Orientation.signs 32 0xa9b59560a94095baa5b9a586a086a9b5a06590438532803286718271802195609460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_8_gram24_run0 : Option (Grid 12) := box22007_8_gram24_run0Rows.map Grid.ofRows
private theorem box22007_8_gram24_run0_eq : (box22007_8_gram22_right.bind (run row22007Orientation.signs 32 0xa9b59560a94095baa5b9a586a086a9b5a06590438532803286718271802195609460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210)) = box22007_8_gram24_run0 := by decide +kernel

private def box22007_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram24_run0.bind (run row22007Orientation.signs 9 0xa9b59560a94095baa5b9a586a086a9b5a065))).map Grid.toRows)
private def box22007_8_gram24_run32 : Option (Grid 12) := box22007_8_gram24_run32Rows.map Grid.ofRows
private theorem box22007_8_gram24_run32_eq : (box22007_8_gram24_run0.bind (run row22007Orientation.signs 9 0xa9b59560a94095baa5b9a586a086a9b5a065)) = box22007_8_gram24_run32 := by decide +kernel

private theorem box22007_8_gram24_run : box22007_8_gram22_right.bind (run row22007Orientation.signs 41 0xa9b59560a94095baa5b9a586a086a9b5a06590438532803286718271802195609460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210) = box22007_8_gram24_run32 :=
  run_from_eq row22007Orientation.signs 32 9 0xa9b59560a94095baa5b9a586a086a9b5a06590438532803286718271802195609460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210 box22007_8_gram24_run0_eq (box22007_8_gram24_run32_eq)

def box22007_8_gram24 : Tree 12 := .close 41 0xa9b59560a94095baa5b9a586a086a9b5a06590438532803286718271802195609460a940a6406520a586a086a684a06490436172853284328132803286718271405154215321432150219460712061203210
private theorem box22007_8_gram24_checked : box22007_8_gram24.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box22007_8_gram24_run (by decide +kernel)

def box22007_8_gram22 : Tree 12 := .split 52 0x4276a68490438132867182719460746090438132827140515421432194604276904384328132827194607460904381328271405154214321946042769043813282719460746090438132827140515421432194604276746065206120607281328271405154217120 1 2 (75077520755893) box22007_8_gram23 box22007_8_gram24
private theorem box22007_8_gram22_checked : box22007_8_gram22.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram22_run box22007_8_gram22_left_eq box22007_8_gram22_right_eq box22007_8_gram23_checked box22007_8_gram24_checked

def box22007_8_gram18 : Tree 12 := .split 2 0x50213210 0 7 (183197291825133) box22007_8_gram19 box22007_8_gram22
private theorem box22007_8_gram18_checked : box22007_8_gram18.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram18_run box22007_8_gram18_left_eq box22007_8_gram18_right_eq box22007_8_gram19_checked box22007_8_gram22_checked

def box22007_8_gram16 : Tree 12 := .split 3 0x867282717120 1 2 (67419924246324) box22007_8_gram17 box22007_8_gram18
private theorem box22007_8_gram16_checked : box22007_8_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box22007_8_gram16_run box22007_8_gram16_left_eq box22007_8_gram16_right_eq box22007_8_gram17_checked box22007_8_gram18_checked

private def box22007_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram15_right.bind (run row22007Orientation.signs 4 0x8672607282717120))).map Grid.toRows)
private def box22007_8_gram25_run0 : Option (Grid 12) := box22007_8_gram25_run0Rows.map Grid.ofRows
private theorem box22007_8_gram25_run0_eq : (box22007_8_gram15_right.bind (run row22007Orientation.signs 4 0x8672607282717120)) = box22007_8_gram25_run0 := by decide +kernel

private theorem box22007_8_gram25_run : box22007_8_gram15_right.bind (run row22007Orientation.signs 4 0x8672607282717120) = box22007_8_gram25_run0 :=
  box22007_8_gram25_run0_eq

private def box22007_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram25_run0 0 0 1 2 (67419924246324) false).map Grid.toRows)
private def box22007_8_gram25_left : Option (Grid 12) := box22007_8_gram25_leftRows.map Grid.ofRows
private theorem box22007_8_gram25_left_eq : splitChild? row22007Orientation.signs box22007_8_gram25_run0 0 0 1 2 (67419924246324) false = box22007_8_gram25_left := by decide +kernel

private def box22007_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram25_run0 0 0 1 2 (67419924246324) true).map Grid.toRows)
private def box22007_8_gram25_right : Option (Grid 12) := box22007_8_gram25_rightRows.map Grid.ofRows
private theorem box22007_8_gram25_right_eq : splitChild? row22007Orientation.signs box22007_8_gram25_run0 0 0 1 2 (67419924246324) true = box22007_8_gram25_right := by decide +kernel

private def box22007_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram25_left.bind (run row22007Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box22007_8_gram26_run0 : Option (Grid 12) := box22007_8_gram26_run0Rows.map Grid.ofRows
private theorem box22007_8_gram26_run0_eq : (box22007_8_gram25_left.bind (run row22007Orientation.signs 2 0x31203251)) = box22007_8_gram26_run0 := by decide +kernel

private theorem box22007_8_gram26_run : box22007_8_gram25_left.bind (run row22007Orientation.signs 2 0x31203251) = box22007_8_gram26_run0 :=
  box22007_8_gram26_run0_eq

def box22007_8_gram26 : Tree 12 := .close 2 0x31203251
private theorem box22007_8_gram26_checked : box22007_8_gram26.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram26_run (by decide +kernel)

private def box22007_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram25_right.bind (run row22007Orientation.signs 13 0x5476813282718132827174606520405154215321502171203210))).map Grid.toRows)
private def box22007_8_gram27_run0 : Option (Grid 12) := box22007_8_gram27_run0Rows.map Grid.ofRows
private theorem box22007_8_gram27_run0_eq : (box22007_8_gram25_right.bind (run row22007Orientation.signs 13 0x5476813282718132827174606520405154215321502171203210)) = box22007_8_gram27_run0 := by decide +kernel

private theorem box22007_8_gram27_run : box22007_8_gram25_right.bind (run row22007Orientation.signs 13 0x5476813282718132827174606520405154215321502171203210) = box22007_8_gram27_run0 :=
  box22007_8_gram27_run0_eq

private def box22007_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram27_run0 0 0 0 7 (199140968142316) false).map Grid.toRows)
private def box22007_8_gram27_left : Option (Grid 12) := box22007_8_gram27_leftRows.map Grid.ofRows
private theorem box22007_8_gram27_left_eq : splitChild? row22007Orientation.signs box22007_8_gram27_run0 0 0 0 7 (199140968142316) false = box22007_8_gram27_left := by decide +kernel

private def box22007_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram27_run0 0 0 0 7 (199140968142316) true).map Grid.toRows)
private def box22007_8_gram27_right : Option (Grid 12) := box22007_8_gram27_rightRows.map Grid.ofRows
private theorem box22007_8_gram27_right_eq : splitChild? row22007Orientation.signs box22007_8_gram27_run0 0 0 0 7 (199140968142316) true = box22007_8_gram27_right := by decide +kernel

private def box22007_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram27_left.bind (run row22007Orientation.signs 21 0x40515421a064904394604276a68490438432813286718271432194607460427661726072405174607120))).map Grid.toRows)
private def box22007_8_gram28_run0 : Option (Grid 12) := box22007_8_gram28_run0Rows.map Grid.ofRows
private theorem box22007_8_gram28_run0_eq : (box22007_8_gram27_left.bind (run row22007Orientation.signs 21 0x40515421a064904394604276a68490438432813286718271432194607460427661726072405174607120)) = box22007_8_gram28_run0 := by decide +kernel

private theorem box22007_8_gram28_run : box22007_8_gram27_left.bind (run row22007Orientation.signs 21 0x40515421a064904394604276a68490438432813286718271432194607460427661726072405174607120) = box22007_8_gram28_run0 :=
  box22007_8_gram28_run0_eq

private def box22007_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram28_run0 0 0 1 2 (75077520755893) false).map Grid.toRows)
private def box22007_8_gram28_left : Option (Grid 12) := box22007_8_gram28_leftRows.map Grid.ofRows
private theorem box22007_8_gram28_left_eq : splitChild? row22007Orientation.signs box22007_8_gram28_run0 0 0 1 2 (75077520755893) false = box22007_8_gram28_left := by decide +kernel

private def box22007_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram28_run0 0 0 1 2 (75077520755893) true).map Grid.toRows)
private def box22007_8_gram28_right : Option (Grid 12) := box22007_8_gram28_rightRows.map Grid.ofRows
private theorem box22007_8_gram28_right_eq : splitChild? row22007Orientation.signs box22007_8_gram28_run0 0 0 1 2 (75077520755893) true = box22007_8_gram28_right := by decide +kernel

private def box22007_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram28_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b58532867182719560a940a640a586a086a065904380219460a6406520a586a086a68490436172853284328132803286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_8_gram29_run0 : Option (Grid 12) := box22007_8_gram29_run0Rows.map Grid.ofRows
private theorem box22007_8_gram29_run0_eq : (box22007_8_gram28_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b58532867182719560a940a640a586a086a065904380219460a6406520a586a086a68490436172853284328132803286718271405154215321432150219460712061203210)) = box22007_8_gram29_run0 := by decide +kernel

private def box22007_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram29_run0.bind (run row22007Orientation.signs 5 0xa5b9a586a9b585328671))).map Grid.toRows)
private def box22007_8_gram29_run32 : Option (Grid 12) := box22007_8_gram29_run32Rows.map Grid.ofRows
private theorem box22007_8_gram29_run32_eq : (box22007_8_gram29_run0.bind (run row22007Orientation.signs 5 0xa5b9a586a9b585328671)) = box22007_8_gram29_run32 := by decide +kernel

private theorem box22007_8_gram29_run : box22007_8_gram28_left.bind (run row22007Orientation.signs 37 0xa5b9a586a9b58532867182719560a940a640a586a086a065904380219460a6406520a586a086a68490436172853284328132803286718271405154215321432150219460712061203210) = box22007_8_gram29_run32 :=
  run_from_eq row22007Orientation.signs 32 5 0xa5b9a586a9b58532867182719560a940a640a586a086a065904380219460a6406520a586a086a68490436172853284328132803286718271405154215321432150219460712061203210 box22007_8_gram29_run0_eq (box22007_8_gram29_run32_eq)

def box22007_8_gram29 : Tree 12 := .close 37 0xa5b9a586a9b58532867182719560a940a640a586a086a065904380219460a6406520a586a086a68490436172853284328132803286718271405154215321432150219460712061203210
private theorem box22007_8_gram29_checked : box22007_8_gram29.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram29_run (by decide +kernel)

private def box22007_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram28_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5853282719560a940a640a586a086a0659043853281328032867182719460a6406520a586a086a68490436172853284328132803286718271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_8_gram30_run0 : Option (Grid 12) := box22007_8_gram30_run0Rows.map Grid.ofRows
private theorem box22007_8_gram30_run0_eq : (box22007_8_gram28_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5853282719560a940a640a586a086a0659043853281328032867182719460a6406520a586a086a68490436172853284328132803286718271405154215321432150219460712061203210)) = box22007_8_gram30_run0 := by decide +kernel

private def box22007_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram30_run0.bind (run row22007Orientation.signs 8 0xa5b9a586a9b5853282719560a940a640))).map Grid.toRows)
private def box22007_8_gram30_run32 : Option (Grid 12) := box22007_8_gram30_run32Rows.map Grid.ofRows
private theorem box22007_8_gram30_run32_eq : (box22007_8_gram30_run0.bind (run row22007Orientation.signs 8 0xa5b9a586a9b5853282719560a940a640)) = box22007_8_gram30_run32 := by decide +kernel

private theorem box22007_8_gram30_run : box22007_8_gram28_right.bind (run row22007Orientation.signs 40 0xa5b9a586a9b5853282719560a940a640a586a086a0659043853281328032867182719460a6406520a586a086a68490436172853284328132803286718271405154215321432150219460712061203210) = box22007_8_gram30_run32 :=
  run_from_eq row22007Orientation.signs 32 8 0xa5b9a586a9b5853282719560a940a640a586a086a0659043853281328032867182719460a6406520a586a086a68490436172853284328132803286718271405154215321432150219460712061203210 box22007_8_gram30_run0_eq (box22007_8_gram30_run32_eq)

def box22007_8_gram30 : Tree 12 := .close 40 0xa5b9a586a9b5853282719560a940a640a586a086a0659043853281328032867182719460a6406520a586a086a68490436172853284328132803286718271405154215321432150219460712061203210
private theorem box22007_8_gram30_checked : box22007_8_gram30.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box22007_8_gram30_run (by decide +kernel)

def box22007_8_gram28 : Tree 12 := .split 21 0x40515421a064904394604276a68490438432813286718271432194607460427661726072405174607120 1 2 (75077520755893) box22007_8_gram29 box22007_8_gram30
private theorem box22007_8_gram28_checked : box22007_8_gram28.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box22007_8_gram28_run box22007_8_gram28_left_eq box22007_8_gram28_right_eq box22007_8_gram29_checked box22007_8_gram30_checked

private def box22007_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram27_right.bind (run row22007Orientation.signs 32 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a05140515421432194607460a640a586a08654764276a154a253a2439043a382a182a032827140515421432194607460a640a08654764276a2b5b265a284a283a0839043a38284328132803282714051542143218021b69094607460a58654764276a2b58675b265b065a6849043a3428532843281328271405154214321b69094607460a586547642768675b065a684a28390438532843281328271405154214321b690946074606520547642768675b065904360728532813282717451405143219460746075207120))).map Grid.toRows)
private def box22007_8_gram31_run0 : Option (Grid 12) := box22007_8_gram31_run0Rows.map Grid.ofRows
private theorem box22007_8_gram31_run0_eq : (box22007_8_gram27_right.bind (run row22007Orientation.signs 32 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a05140515421432194607460a640a586a08654764276a154a253a2439043a382a182a032827140515421432194607460a640a08654764276a2b5b265a284a283a0839043a38284328132803282714051542143218021b69094607460a58654764276a2b58675b265b065a6849043a3428532843281328271405154214321b69094607460a586547642768675b065a684a28390438532843281328271405154214321b690946074606520547642768675b065904360728532813282717451405143219460746075207120)) = box22007_8_gram31_run0 := by decide +kernel

private def box22007_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram31_run0.bind (run row22007Orientation.signs 32 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a05140515421432194607460a640a586a08654764276a154a253a2439043a382a182a032827140515421432194607460a640a08654764276a2b5b265a284a283a0839043a38284328132803282714051542143218021b69094607460a58654764276a2b58675b265b065a6849043a3428532843281328271405154214321b69094607460a58654764276))).map Grid.toRows)
private def box22007_8_gram31_run32 : Option (Grid 12) := box22007_8_gram31_run32Rows.map Grid.ofRows
private theorem box22007_8_gram31_run32_eq : (box22007_8_gram31_run0.bind (run row22007Orientation.signs 32 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a05140515421432194607460a640a586a08654764276a154a253a2439043a382a182a032827140515421432194607460a640a08654764276a2b5b265a284a283a0839043a38284328132803282714051542143218021b69094607460a58654764276a2b58675b265b065a6849043a3428532843281328271405154214321b69094607460a58654764276)) = box22007_8_gram31_run32 := by decide +kernel

private def box22007_8_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram31_run32.bind (run row22007Orientation.signs 32 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a05140515421432194607460a640a586a08654764276a154a253a2439043a382a182a032827140515421432194607460a640a08654764276a2b5b265a284a283a0839043a38284328132))).map Grid.toRows)
private def box22007_8_gram31_run64 : Option (Grid 12) := box22007_8_gram31_run64Rows.map Grid.ofRows
private theorem box22007_8_gram31_run64_eq : (box22007_8_gram31_run32.bind (run row22007Orientation.signs 32 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a05140515421432194607460a640a586a08654764276a154a253a2439043a382a182a032827140515421432194607460a640a08654764276a2b5b265a284a283a0839043a38284328132)) = box22007_8_gram31_run64 := by decide +kernel

private def box22007_8_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram31_run64.bind (run row22007Orientation.signs 32 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a0514051542143219460))).map Grid.toRows)
private def box22007_8_gram31_run96 : Option (Grid 12) := box22007_8_gram31_run96Rows.map Grid.ofRows
private theorem box22007_8_gram31_run96_eq : (box22007_8_gram31_run64.bind (run row22007Orientation.signs 32 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a0514051542143219460)) = box22007_8_gram31_run96 := by decide +kernel

private def box22007_8_gram31_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram31_run96.bind (run row22007Orientation.signs 12 0xa283a253824384a2a382a3b982a442a3a253a243a382b352))).map Grid.toRows)
private def box22007_8_gram31_run128 : Option (Grid 12) := box22007_8_gram31_run128Rows.map Grid.ofRows
private theorem box22007_8_gram31_run128_eq : (box22007_8_gram31_run96.bind (run row22007Orientation.signs 12 0xa283a253824384a2a382a3b982a442a3a253a243a382b352)) = box22007_8_gram31_run128 := by decide +kernel

private theorem box22007_8_gram31_run : box22007_8_gram27_right.bind (run row22007Orientation.signs 140 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a05140515421432194607460a640a586a08654764276a154a253a2439043a382a182a032827140515421432194607460a640a08654764276a2b5b265a284a283a0839043a38284328132803282714051542143218021b69094607460a58654764276a2b58675b265b065a6849043a3428532843281328271405154214321b69094607460a586547642768675b065a684a28390438532843281328271405154214321b690946074606520547642768675b065904360728532813282717451405143219460746075207120) = box22007_8_gram31_run128 :=
  run_from_eq row22007Orientation.signs 32 108 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a05140515421432194607460a640a586a08654764276a154a253a2439043a382a182a032827140515421432194607460a640a08654764276a2b5b265a284a283a0839043a38284328132803282714051542143218021b69094607460a58654764276a2b58675b265b065a6849043a3428532843281328271405154214321b69094607460a586547642768675b065a684a28390438532843281328271405154214321b690946074606520547642768675b065904360728532813282717451405143219460746075207120 box22007_8_gram31_run0_eq (run_from_eq row22007Orientation.signs 32 76 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a05140515421432194607460a640a586a08654764276a154a253a2439043a382a182a032827140515421432194607460a640a08654764276a2b5b265a284a283a0839043a38284328132803282714051542143218021b69094607460a58654764276a2b58675b265b065a6849043a3428532843281328271405154214321b69094607460a58654764276 box22007_8_gram31_run32_eq (run_from_eq row22007Orientation.signs 32 44 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a05140515421432194607460a640a586a08654764276a154a253a2439043a382a182a032827140515421432194607460a640a08654764276a2b5b265a284a283a0839043a38284328132 box22007_8_gram31_run64_eq (run_from_eq row22007Orientation.signs 32 12 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a0514051542143219460 box22007_8_gram31_run96_eq (box22007_8_gram31_run128_eq))))

def box22007_8_gram31 : Tree 12 := .close 140 0xa283a253824384a2a382a3b982a442a3a253a243a382b352a342b2a1a9404276b1a5a065a253a243a0439043a382a182a342a142a532432194607460a640a0864276a065a253a543a2439043a382a05140515421432194607460a640a586a08654764276a154a253a2439043a382a182a032827140515421432194607460a640a08654764276a2b5b265a284a283a0839043a38284328132803282714051542143218021b69094607460a58654764276a2b58675b265b065a6849043a3428532843281328271405154214321b69094607460a586547642768675b065a684a28390438532843281328271405154214321b690946074606520547642768675b065904360728532813282717451405143219460746075207120
private theorem box22007_8_gram31_checked : box22007_8_gram31.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box22007_8_gram31_run (by decide +kernel)

def box22007_8_gram27 : Tree 12 := .split 13 0x5476813282718132827174606520405154215321502171203210 0 7 (199140968142316) box22007_8_gram28 box22007_8_gram31
private theorem box22007_8_gram27_checked : box22007_8_gram27.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram27_run box22007_8_gram27_left_eq box22007_8_gram27_right_eq box22007_8_gram28_checked box22007_8_gram31_checked

def box22007_8_gram25 : Tree 12 := .split 4 0x8672607282717120 1 2 (67419924246324) box22007_8_gram26 box22007_8_gram27
private theorem box22007_8_gram25_checked : box22007_8_gram25.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram25_run box22007_8_gram25_left_eq box22007_8_gram25_right_eq box22007_8_gram26_checked box22007_8_gram27_checked

def box22007_8_gram15 : Tree 12 := .split 2 0x74206543 0 7 (191169129983725) box22007_8_gram16 box22007_8_gram25
theorem box22007_8_gram15_checked : box22007_8_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram15_run box22007_8_gram15_left_eq box22007_8_gram15_right_eq box22007_8_gram16_checked box22007_8_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box03.Bounds

/-! # Gram checks for row 22007 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram4_right.bind (run row22007Orientation.signs 12 0x321021303210502121306320321065425432432121303210))).map Grid.toRows)
private def box22007_3_gram18_run0 : Option (Grid 12) := box22007_3_gram18_run0Rows.map Grid.ofRows
private theorem box22007_3_gram18_run0_eq : (box22007_3_gram4_right.bind (run row22007Orientation.signs 12 0x321021303210502121306320321065425432432121303210)) = box22007_3_gram18_run0 := by decide +kernel

private theorem box22007_3_gram18_run : box22007_3_gram4_right.bind (run row22007Orientation.signs 12 0x321021303210502121306320321065425432432121303210) = box22007_3_gram18_run0 :=
  box22007_3_gram18_run0_eq

private def box22007_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram18_run0 0 0 0 7 (179025610617201) false).map Grid.toRows)
private def box22007_3_gram18_left : Option (Grid 12) := box22007_3_gram18_leftRows.map Grid.ofRows
private theorem box22007_3_gram18_left_eq : splitChild? row22007Orientation.signs box22007_3_gram18_run0 0 0 0 7 (179025610617201) false = box22007_3_gram18_left := by decide +kernel

private def box22007_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram18_run0 0 0 0 7 (179025610617201) true).map Grid.toRows)
private def box22007_3_gram18_right : Option (Grid 12) := box22007_3_gram18_rightRows.map Grid.ofRows
private theorem box22007_3_gram18_right_eq : splitChild? row22007Orientation.signs box22007_3_gram18_run0 0 0 0 7 (179025610617201) true = box22007_3_gram18_right := by decide +kernel

private def box22007_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram18_left.bind (run row22007Orientation.signs 10 0x4276746040515421427674608672607282717120))).map Grid.toRows)
private def box22007_3_gram19_run0 : Option (Grid 12) := box22007_3_gram19_run0Rows.map Grid.ofRows
private theorem box22007_3_gram19_run0_eq : (box22007_3_gram18_left.bind (run row22007Orientation.signs 10 0x4276746040515421427674608672607282717120)) = box22007_3_gram19_run0 := by decide +kernel

private theorem box22007_3_gram19_run : box22007_3_gram18_left.bind (run row22007Orientation.signs 10 0x4276746040515421427674608672607282717120) = box22007_3_gram19_run0 :=
  box22007_3_gram19_run0_eq

private def box22007_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram19_run0 0 0 0 7 (165905602542679) false).map Grid.toRows)
private def box22007_3_gram19_left : Option (Grid 12) := box22007_3_gram19_leftRows.map Grid.ofRows
private theorem box22007_3_gram19_left_eq : splitChild? row22007Orientation.signs box22007_3_gram19_run0 0 0 0 7 (165905602542679) false = box22007_3_gram19_left := by decide +kernel

private def box22007_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram19_run0 0 0 0 7 (165905602542679) true).map Grid.toRows)
private def box22007_3_gram19_right : Option (Grid 12) := box22007_3_gram19_rightRows.map Grid.ofRows
private theorem box22007_3_gram19_right_eq : splitChild? row22007Orientation.signs box22007_3_gram19_run0 0 0 0 7 (165905602542679) true = box22007_3_gram19_right := by decide +kernel

private def box22007_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram19_left.bind (run row22007Orientation.signs 7 0x6042426042104076607240515421))).map Grid.toRows)
private def box22007_3_gram20_run0 : Option (Grid 12) := box22007_3_gram20_run0Rows.map Grid.ofRows
private theorem box22007_3_gram20_run0_eq : (box22007_3_gram19_left.bind (run row22007Orientation.signs 7 0x6042426042104076607240515421)) = box22007_3_gram20_run0 := by decide +kernel

private theorem box22007_3_gram20_run : box22007_3_gram19_left.bind (run row22007Orientation.signs 7 0x6042426042104076607240515421) = box22007_3_gram20_run0 :=
  box22007_3_gram20_run0_eq

def box22007_3_gram20 : Tree 12 := .close 7 0x6042426042104076607240515421
private theorem box22007_3_gram20_checked : box22007_3_gram20.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box22007_3_gram20_run (by decide +kernel)

private def box22007_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram19_right.bind (run row22007Orientation.signs 17 0x40515421a0874276a764746091439043607281328032827140515421432194607120))).map Grid.toRows)
private def box22007_3_gram21_run0 : Option (Grid 12) := box22007_3_gram21_run0Rows.map Grid.ofRows
private theorem box22007_3_gram21_run0_eq : (box22007_3_gram19_right.bind (run row22007Orientation.signs 17 0x40515421a0874276a764746091439043607281328032827140515421432194607120)) = box22007_3_gram21_run0 := by decide +kernel

private theorem box22007_3_gram21_run : box22007_3_gram19_right.bind (run row22007Orientation.signs 17 0x40515421a0874276a764746091439043607281328032827140515421432194607120) = box22007_3_gram21_run0 :=
  box22007_3_gram21_run0_eq

private def box22007_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram21_run0 0 0 1 2 (89190110825449) false).map Grid.toRows)
private def box22007_3_gram21_left : Option (Grid 12) := box22007_3_gram21_leftRows.map Grid.ofRows
private theorem box22007_3_gram21_left_eq : splitChild? row22007Orientation.signs box22007_3_gram21_run0 0 0 1 2 (89190110825449) false = box22007_3_gram21_left := by decide +kernel

private def box22007_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram21_run0 0 0 1 2 (89190110825449) true).map Grid.toRows)
private def box22007_3_gram21_right : Option (Grid 12) := box22007_3_gram21_rightRows.map Grid.ofRows
private theorem box22007_3_gram21_right_eq : splitChild? row22007Orientation.signs box22007_3_gram21_run0 0 0 1 2 (89190110825449) true = box22007_3_gram21_right := by decide +kernel

private def box22007_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram21_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b585328671827195415421a56095604260a940a6406520a086a68471648493914390438432813280329871867182714051542153214321502197609460712061203210))).map Grid.toRows)
private def box22007_3_gram22_run0 : Option (Grid 12) := box22007_3_gram22_run0Rows.map Grid.ofRows
private theorem box22007_3_gram22_run0_eq : (box22007_3_gram21_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b585328671827195415421a56095604260a940a6406520a086a68471648493914390438432813280329871867182714051542153214321502197609460712061203210)) = box22007_3_gram22_run0 := by decide +kernel

private def box22007_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram22_run0.bind (run row22007Orientation.signs 4 0xa5b9a586a9b58532))).map Grid.toRows)
private def box22007_3_gram22_run32 : Option (Grid 12) := box22007_3_gram22_run32Rows.map Grid.ofRows
private theorem box22007_3_gram22_run32_eq : (box22007_3_gram22_run0.bind (run row22007Orientation.signs 4 0xa5b9a586a9b58532)) = box22007_3_gram22_run32 := by decide +kernel

private theorem box22007_3_gram22_run : box22007_3_gram21_left.bind (run row22007Orientation.signs 36 0xa5b9a586a9b585328671827195415421a56095604260a940a6406520a086a68471648493914390438432813280329871867182714051542153214321502197609460712061203210) = box22007_3_gram22_run32 :=
  run_from_eq row22007Orientation.signs 32 4 0xa5b9a586a9b585328671827195415421a56095604260a940a6406520a086a68471648493914390438432813280329871867182714051542153214321502197609460712061203210 box22007_3_gram22_run0_eq (box22007_3_gram22_run32_eq)

def box22007_3_gram22 : Tree 12 := .close 36 0xa5b9a586a9b585328671827195415421a56095604260a940a6406520a086a68471648493914390438432813280329871867182714051542153214321502197609460712061203210
private theorem box22007_3_gram22_checked : box22007_3_gram22.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box22007_3_gram22_run (by decide +kernel)

private def box22007_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram21_right.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a054405195415421a560956094604260a940a64065406520a086a68484938073904384329871867182714051542173214321502121307320712061203210))).map Grid.toRows)
private def box22007_3_gram23_run0 : Option (Grid 12) := box22007_3_gram23_run0Rows.map Grid.ofRows
private theorem box22007_3_gram23_run0_eq : (box22007_3_gram21_right.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a054405195415421a560956094604260a940a64065406520a086a68484938073904384329871867182714051542173214321502121307320712061203210)) = box22007_3_gram23_run0 := by decide +kernel

private def box22007_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram23_run0.bind (run row22007Orientation.signs 2 0x40a9a086))).map Grid.toRows)
private def box22007_3_gram23_run32 : Option (Grid 12) := box22007_3_gram23_run32Rows.map Grid.ofRows
private theorem box22007_3_gram23_run32_eq : (box22007_3_gram23_run0.bind (run row22007Orientation.signs 2 0x40a9a086)) = box22007_3_gram23_run32 := by decide +kernel

private theorem box22007_3_gram23_run : box22007_3_gram21_right.bind (run row22007Orientation.signs 34 0x40a9a086a9b5a054405195415421a560956094604260a940a64065406520a086a68484938073904384329871867182714051542173214321502121307320712061203210) = box22007_3_gram23_run32 :=
  run_from_eq row22007Orientation.signs 32 2 0x40a9a086a9b5a054405195415421a560956094604260a940a64065406520a086a68484938073904384329871867182714051542173214321502121307320712061203210 box22007_3_gram23_run0_eq (box22007_3_gram23_run32_eq)

def box22007_3_gram23 : Tree 12 := .close 34 0x40a9a086a9b5a054405195415421a560956094604260a940a64065406520a086a68484938073904384329871867182714051542173214321502121307320712061203210
private theorem box22007_3_gram23_checked : box22007_3_gram23.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box22007_3_gram23_run (by decide +kernel)

def box22007_3_gram21 : Tree 12 := .split 17 0x40515421a0874276a764746091439043607281328032827140515421432194607120 1 2 (89190110825449) box22007_3_gram22 box22007_3_gram23
private theorem box22007_3_gram21_checked : box22007_3_gram21.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box22007_3_gram21_run box22007_3_gram21_left_eq box22007_3_gram21_right_eq box22007_3_gram22_checked box22007_3_gram23_checked

def box22007_3_gram19 : Tree 12 := .split 10 0x4276746040515421427674608672607282717120 0 7 (165905602542679) box22007_3_gram20 box22007_3_gram21
private theorem box22007_3_gram19_checked : box22007_3_gram19.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box22007_3_gram19_run box22007_3_gram19_left_eq box22007_3_gram19_right_eq box22007_3_gram20_checked box22007_3_gram21_checked

private def box22007_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram18_right.bind (run row22007Orientation.signs 3 0x863282717120))).map Grid.toRows)
private def box22007_3_gram24_run0 : Option (Grid 12) := box22007_3_gram24_run0Rows.map Grid.ofRows
private theorem box22007_3_gram24_run0_eq : (box22007_3_gram18_right.bind (run row22007Orientation.signs 3 0x863282717120)) = box22007_3_gram24_run0 := by decide +kernel

private theorem box22007_3_gram24_run : box22007_3_gram18_right.bind (run row22007Orientation.signs 3 0x863282717120) = box22007_3_gram24_run0 :=
  box22007_3_gram24_run0_eq

private def box22007_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram24_run0 0 0 0 7 (192145618691723) false).map Grid.toRows)
private def box22007_3_gram24_left : Option (Grid 12) := box22007_3_gram24_leftRows.map Grid.ofRows
private theorem box22007_3_gram24_left_eq : splitChild? row22007Orientation.signs box22007_3_gram24_run0 0 0 0 7 (192145618691723) false = box22007_3_gram24_left := by decide +kernel

private def box22007_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram24_run0 0 0 0 7 (192145618691723) true).map Grid.toRows)
private def box22007_3_gram24_right : Option (Grid 12) := box22007_3_gram24_rightRows.map Grid.ofRows
private theorem box22007_3_gram24_right_eq : splitChild? row22007Orientation.signs box22007_3_gram24_run0 0 0 0 7 (192145618691723) true = box22007_3_gram24_right := by decide +kernel

private def box22007_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram24_left.bind (run row22007Orientation.signs 7 0x4276746040515421427674606072))).map Grid.toRows)
private def box22007_3_gram25_run0 : Option (Grid 12) := box22007_3_gram25_run0Rows.map Grid.ofRows
private theorem box22007_3_gram25_run0_eq : (box22007_3_gram24_left.bind (run row22007Orientation.signs 7 0x4276746040515421427674606072)) = box22007_3_gram25_run0 := by decide +kernel

private theorem box22007_3_gram25_run : box22007_3_gram24_left.bind (run row22007Orientation.signs 7 0x4276746040515421427674606072) = box22007_3_gram25_run0 :=
  box22007_3_gram25_run0_eq

private def box22007_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram25_run0 0 0 1 2 (89190110825449) false).map Grid.toRows)
private def box22007_3_gram25_left : Option (Grid 12) := box22007_3_gram25_leftRows.map Grid.ofRows
private theorem box22007_3_gram25_left_eq : splitChild? row22007Orientation.signs box22007_3_gram25_run0 0 0 1 2 (89190110825449) false = box22007_3_gram25_left := by decide +kernel

private def box22007_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram25_run0 0 0 1 2 (89190110825449) true).map Grid.toRows)
private def box22007_3_gram25_right : Option (Grid 12) := box22007_3_gram25_rightRows.map Grid.ofRows
private theorem box22007_3_gram25_right_eq : splitChild? row22007Orientation.signs box22007_3_gram25_run0 0 0 1 2 (89190110825449) true = box22007_3_gram25_right := by decide +kernel

private def box22007_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram25_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b58532867182719560a940a6409510a586a086a6848493914390438532843281328032987186718271a051405154214321946042606520a586a186a684a15491639043637261728532843281328671827140516541542173215321432150219460712061203210))).map Grid.toRows)
private def box22007_3_gram26_run0 : Option (Grid 12) := box22007_3_gram26_run0Rows.map Grid.ofRows
private theorem box22007_3_gram26_run0_eq : (box22007_3_gram25_left.bind (run row22007Orientation.signs 32 0xa5b9a586a9b58532867182719560a940a6409510a586a086a6848493914390438532843281328032987186718271a051405154214321946042606520a586a186a684a15491639043637261728532843281328671827140516541542173215321432150219460712061203210)) = box22007_3_gram26_run0 := by decide +kernel

private def box22007_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram26_run0.bind (run row22007Orientation.signs 22 0xa5b9a586a9b58532867182719560a940a6409510a586a086a684849391439043853284328132803298718671))).map Grid.toRows)
private def box22007_3_gram26_run32 : Option (Grid 12) := box22007_3_gram26_run32Rows.map Grid.ofRows
private theorem box22007_3_gram26_run32_eq : (box22007_3_gram26_run0.bind (run row22007Orientation.signs 22 0xa5b9a586a9b58532867182719560a940a6409510a586a086a684849391439043853284328132803298718671)) = box22007_3_gram26_run32 := by decide +kernel

private theorem box22007_3_gram26_run : box22007_3_gram25_left.bind (run row22007Orientation.signs 54 0xa5b9a586a9b58532867182719560a940a6409510a586a086a6848493914390438532843281328032987186718271a051405154214321946042606520a586a186a684a15491639043637261728532843281328671827140516541542173215321432150219460712061203210) = box22007_3_gram26_run32 :=
  run_from_eq row22007Orientation.signs 32 22 0xa5b9a586a9b58532867182719560a940a6409510a586a086a6848493914390438532843281328032987186718271a051405154214321946042606520a586a186a684a15491639043637261728532843281328671827140516541542173215321432150219460712061203210 box22007_3_gram26_run0_eq (box22007_3_gram26_run32_eq)

def box22007_3_gram26 : Tree 12 := .close 54 0xa5b9a586a9b58532867182719560a940a6409510a586a086a6848493914390438532843281328032987186718271a051405154214321946042606520a586a186a684a15491639043637261728532843281328671827140516541542173215321432150219460712061203210
private theorem box22007_3_gram26_checked : box22007_3_gram26.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box22007_3_gram26_run (by decide +kernel)

private def box22007_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram25_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5a5609560a940a64095406520a086a684904385328432803286718271a05140515321432180215021946042602130712061203210a186a684a15484328132867182714051542143212130712061203210))).map Grid.toRows)
private def box22007_3_gram27_run0 : Option (Grid 12) := box22007_3_gram27_run0Rows.map Grid.ofRows
private theorem box22007_3_gram27_run0_eq : (box22007_3_gram25_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5a5609560a940a64095406520a086a684904385328432803286718271a05140515321432180215021946042602130712061203210a186a684a15484328132867182714051542143212130712061203210)) = box22007_3_gram27_run0 := by decide +kernel

private def box22007_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram27_run0.bind (run row22007Orientation.signs 11 0xa5b9a586a9b5a5609560a940a64095406520a086a684))).map Grid.toRows)
private def box22007_3_gram27_run32 : Option (Grid 12) := box22007_3_gram27_run32Rows.map Grid.ofRows
private theorem box22007_3_gram27_run32_eq : (box22007_3_gram27_run0.bind (run row22007Orientation.signs 11 0xa5b9a586a9b5a5609560a940a64095406520a086a684)) = box22007_3_gram27_run32 := by decide +kernel

private theorem box22007_3_gram27_run : box22007_3_gram25_right.bind (run row22007Orientation.signs 43 0xa5b9a586a9b5a5609560a940a64095406520a086a684904385328432803286718271a05140515321432180215021946042602130712061203210a186a684a15484328132867182714051542143212130712061203210) = box22007_3_gram27_run32 :=
  run_from_eq row22007Orientation.signs 32 11 0xa5b9a586a9b5a5609560a940a64095406520a086a684904385328432803286718271a05140515321432180215021946042602130712061203210a186a684a15484328132867182714051542143212130712061203210 box22007_3_gram27_run0_eq (box22007_3_gram27_run32_eq)

def box22007_3_gram27 : Tree 12 := .close 43 0xa5b9a586a9b5a5609560a940a64095406520a086a684904385328432803286718271a05140515321432180215021946042602130712061203210a186a684a15484328132867182714051542143212130712061203210
private theorem box22007_3_gram27_checked : box22007_3_gram27.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box22007_3_gram27_run (by decide +kernel)

def box22007_3_gram25 : Tree 12 := .split 7 0x4276746040515421427674606072 1 2 (89190110825449) box22007_3_gram26 box22007_3_gram27
private theorem box22007_3_gram25_checked : box22007_3_gram25.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box22007_3_gram25_run box22007_3_gram25_left_eq box22007_3_gram25_right_eq box22007_3_gram26_checked box22007_3_gram27_checked

private def box22007_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram24_right.bind (run row22007Orientation.signs 27 0x427690434321946074604276904340519460746054767532653253714051432154767532653254325371746063726072753273207120))).map Grid.toRows)
private def box22007_3_gram28_run0 : Option (Grid 12) := box22007_3_gram28_run0Rows.map Grid.ofRows
private theorem box22007_3_gram28_run0_eq : (box22007_3_gram24_right.bind (run row22007Orientation.signs 27 0x427690434321946074604276904340519460746054767532653253714051432154767532653254325371746063726072753273207120)) = box22007_3_gram28_run0 := by decide +kernel

private theorem box22007_3_gram28_run : box22007_3_gram24_right.bind (run row22007Orientation.signs 27 0x427690434321946074604276904340519460746054767532653253714051432154767532653254325371746063726072753273207120) = box22007_3_gram28_run0 :=
  box22007_3_gram28_run0_eq

private def box22007_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram28_run0 0 0 1 2 (89190110825449) false).map Grid.toRows)
private def box22007_3_gram28_left : Option (Grid 12) := box22007_3_gram28_leftRows.map Grid.ofRows
private theorem box22007_3_gram28_left_eq : splitChild? row22007Orientation.signs box22007_3_gram28_run0 0 0 1 2 (89190110825449) false = box22007_3_gram28_left := by decide +kernel

private def box22007_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_3_gram28_run0 0 0 1 2 (89190110825449) true).map Grid.toRows)
private def box22007_3_gram28_right : Option (Grid 12) := box22007_3_gram28_rightRows.map Grid.ofRows
private theorem box22007_3_gram28_right_eq : splitChild? row22007Orientation.signs box22007_3_gram28_run0 0 0 1 2 (89190110825449) true = box22007_3_gram28_right := by decide +kernel

private def box22007_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram28_left.bind (run row22007Orientation.signs 32 0xa0b9a086b065a0659043803282714321b6909460a940a640a0864276b695b065a6849043b05284328132803286718271a0519560946074606520a586a186b265a684a154904361728532653284328132867182714051542153214321502194606320712061203210))).map Grid.toRows)
private def box22007_3_gram29_run0 : Option (Grid 12) := box22007_3_gram29_run0Rows.map Grid.ofRows
private theorem box22007_3_gram29_run0_eq : (box22007_3_gram28_left.bind (run row22007Orientation.signs 32 0xa0b9a086b065a0659043803282714321b6909460a940a640a0864276b695b065a6849043b05284328132803286718271a0519560946074606520a586a186b265a684a154904361728532653284328132867182714051542153214321502194606320712061203210)) = box22007_3_gram29_run0 := by decide +kernel

private def box22007_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram29_run0.bind (run row22007Orientation.signs 20 0xa0b9a086b065a0659043803282714321b6909460a940a640a0864276b695b065a6849043b0528432))).map Grid.toRows)
private def box22007_3_gram29_run32 : Option (Grid 12) := box22007_3_gram29_run32Rows.map Grid.ofRows
private theorem box22007_3_gram29_run32_eq : (box22007_3_gram29_run0.bind (run row22007Orientation.signs 20 0xa0b9a086b065a0659043803282714321b6909460a940a640a0864276b695b065a6849043b0528432)) = box22007_3_gram29_run32 := by decide +kernel

private theorem box22007_3_gram29_run : box22007_3_gram28_left.bind (run row22007Orientation.signs 52 0xa0b9a086b065a0659043803282714321b6909460a940a640a0864276b695b065a6849043b05284328132803286718271a0519560946074606520a586a186b265a684a154904361728532653284328132867182714051542153214321502194606320712061203210) = box22007_3_gram29_run32 :=
  run_from_eq row22007Orientation.signs 32 20 0xa0b9a086b065a0659043803282714321b6909460a940a640a0864276b695b065a6849043b05284328132803286718271a0519560946074606520a586a186b265a684a154904361728532653284328132867182714051542153214321502194606320712061203210 box22007_3_gram29_run0_eq (box22007_3_gram29_run32_eq)

def box22007_3_gram29 : Tree 12 := .close 52 0xa0b9a086b065a0659043803282714321b6909460a940a640a0864276b695b065a6849043b05284328132803286718271a0519560946074606520a586a186b265a684a154904361728532653284328132867182714051542153214321502194606320712061203210
private theorem box22007_3_gram29_checked : box22007_3_gram29.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box22007_3_gram29_run (by decide +kernel)

private def box22007_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram28_right.bind (run row22007Orientation.signs 32 0xb065b0949043653243215021b4a0b690b490946021303210a0864276b065a065a68490436372b05265328432803286718271a051405154215321432180215021946074604260213071203210a586a186b265a684a154904363726172853265328432813286718271405154217321532143215021946021306320712061203210))).map Grid.toRows)
private def box22007_3_gram30_run0 : Option (Grid 12) := box22007_3_gram30_run0Rows.map Grid.ofRows
private theorem box22007_3_gram30_run0_eq : (box22007_3_gram28_right.bind (run row22007Orientation.signs 32 0xb065b0949043653243215021b4a0b690b490946021303210a0864276b065a065a68490436372b05265328432803286718271a051405154215321432180215021946074604260213071203210a586a186b265a684a154904363726172853265328432813286718271405154217321532143215021946021306320712061203210)) = box22007_3_gram30_run0 := by decide +kernel

private def box22007_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_3_gram30_run0.bind (run row22007Orientation.signs 32 0xb065b0949043653243215021b4a0b690b490946021303210a0864276b065a065a68490436372b05265328432803286718271a051405154215321432180215021))).map Grid.toRows)
private def box22007_3_gram30_run32 : Option (Grid 12) := box22007_3_gram30_run32Rows.map Grid.ofRows
private theorem box22007_3_gram30_run32_eq : (box22007_3_gram30_run0.bind (run row22007Orientation.signs 32 0xb065b0949043653243215021b4a0b690b490946021303210a0864276b065a065a68490436372b05265328432803286718271a051405154215321432180215021)) = box22007_3_gram30_run32 := by decide +kernel

private theorem box22007_3_gram30_run : box22007_3_gram28_right.bind (run row22007Orientation.signs 64 0xb065b0949043653243215021b4a0b690b490946021303210a0864276b065a065a68490436372b05265328432803286718271a051405154215321432180215021946074604260213071203210a586a186b265a684a154904363726172853265328432813286718271405154217321532143215021946021306320712061203210) = box22007_3_gram30_run32 :=
  run_from_eq row22007Orientation.signs 32 32 0xb065b0949043653243215021b4a0b690b490946021303210a0864276b065a065a68490436372b05265328432803286718271a051405154215321432180215021946074604260213071203210a586a186b265a684a154904363726172853265328432813286718271405154217321532143215021946021306320712061203210 box22007_3_gram30_run0_eq (box22007_3_gram30_run32_eq)

def box22007_3_gram30 : Tree 12 := .close 64 0xb065b0949043653243215021b4a0b690b490946021303210a0864276b065a065a68490436372b05265328432803286718271a051405154215321432180215021946074604260213071203210a586a186b265a684a154904363726172853265328432813286718271405154217321532143215021946021306320712061203210
private theorem box22007_3_gram30_checked : box22007_3_gram30.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box22007_3_gram30_run (by decide +kernel)

def box22007_3_gram28 : Tree 12 := .split 27 0x427690434321946074604276904340519460746054767532653253714051432154767532653254325371746063726072753273207120 1 2 (89190110825449) box22007_3_gram29 box22007_3_gram30
private theorem box22007_3_gram28_checked : box22007_3_gram28.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box22007_3_gram28_run box22007_3_gram28_left_eq box22007_3_gram28_right_eq box22007_3_gram29_checked box22007_3_gram30_checked

def box22007_3_gram24 : Tree 12 := .split 3 0x863282717120 0 7 (192145618691723) box22007_3_gram25 box22007_3_gram28
private theorem box22007_3_gram24_checked : box22007_3_gram24.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box22007_3_gram24_run box22007_3_gram24_left_eq box22007_3_gram24_right_eq box22007_3_gram25_checked box22007_3_gram28_checked

def box22007_3_gram18 : Tree 12 := .split 12 0x321021303210502121306320321065425432432121303210 0 7 (179025610617201) box22007_3_gram19 box22007_3_gram24
theorem box22007_3_gram18_checked : box22007_3_gram18.checkToFrom row22007Orientation.signs (fun _ => false) box22007_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_3_gram18_run box22007_3_gram18_left_eq box22007_3_gram18_right_eq box22007_3_gram19_checked box22007_3_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

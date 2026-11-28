module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box02.Bounds

/-! # Gram checks for row 21110 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_2_gram16_run : box21110_2_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_2_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_2_gram4_right

private def box21110_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram4_right 0 0 1 2 (78145238835718) false).map Grid.toRows)
private def box21110_2_gram16_left : Option (Grid 12) := box21110_2_gram16_leftRows.map Grid.ofRows
private theorem box21110_2_gram16_left_eq : splitChild? row21110Orientation.signs box21110_2_gram4_right 0 0 1 2 (78145238835718) false = box21110_2_gram16_left := by decide +kernel

private def box21110_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram4_right 0 0 1 2 (78145238835718) true).map Grid.toRows)
private def box21110_2_gram16_right : Option (Grid 12) := box21110_2_gram16_rightRows.map Grid.ofRows
private theorem box21110_2_gram16_right_eq : splitChild? row21110Orientation.signs box21110_2_gram4_right 0 0 1 2 (78145238835718) true = box21110_2_gram16_right := by decide +kernel

private def box21110_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram16_left.bind (run row21110Orientation.signs 10 0x2153541032102153532150213210215353213210))).map Grid.toRows)
private def box21110_2_gram17_run0 : Option (Grid 12) := box21110_2_gram17_run0Rows.map Grid.ofRows
private theorem box21110_2_gram17_run0_eq : (box21110_2_gram16_left.bind (run row21110Orientation.signs 10 0x2153541032102153532150213210215353213210)) = box21110_2_gram17_run0 := by decide +kernel

private theorem box21110_2_gram17_run : box21110_2_gram16_left.bind (run row21110Orientation.signs 10 0x2153541032102153532150213210215353213210) = box21110_2_gram17_run0 :=
  box21110_2_gram17_run0_eq

private def box21110_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram17_run0 0 0 0 7 (184913206380754) false).map Grid.toRows)
private def box21110_2_gram17_left : Option (Grid 12) := box21110_2_gram17_leftRows.map Grid.ofRows
private theorem box21110_2_gram17_left_eq : splitChild? row21110Orientation.signs box21110_2_gram17_run0 0 0 0 7 (184913206380754) false = box21110_2_gram17_left := by decide +kernel

private def box21110_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram17_run0 0 0 0 7 (184913206380754) true).map Grid.toRows)
private def box21110_2_gram17_right : Option (Grid 12) := box21110_2_gram17_rightRows.map Grid.ofRows
private theorem box21110_2_gram17_right_eq : splitChild? row21110Orientation.signs box21110_2_gram17_run0 0 0 0 7 (184913206380754) true = box21110_2_gram17_right := by decide +kernel

private theorem box21110_2_gram18_run : box21110_2_gram17_left.bind (run row21110Orientation.signs 0 0x0) = box21110_2_gram17_left :=
  run_from_zero row21110Orientation.signs 0 box21110_2_gram17_left

private def box21110_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram17_left 0 0 1 2 (62454279568831) false).map Grid.toRows)
private def box21110_2_gram18_left : Option (Grid 12) := box21110_2_gram18_leftRows.map Grid.ofRows
private theorem box21110_2_gram18_left_eq : splitChild? row21110Orientation.signs box21110_2_gram17_left 0 0 1 2 (62454279568831) false = box21110_2_gram18_left := by decide +kernel

private def box21110_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram17_left 0 0 1 2 (62454279568831) true).map Grid.toRows)
private def box21110_2_gram18_right : Option (Grid 12) := box21110_2_gram18_rightRows.map Grid.ofRows
private theorem box21110_2_gram18_right_eq : splitChild? row21110Orientation.signs box21110_2_gram17_left 0 0 1 2 (62454279568831) true = box21110_2_gram18_right := by decide +kernel

private def box21110_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram18_left.bind (run row21110Orientation.signs 32 0xb182b172b1628132b781b2818271b761b261215061407120b1a5b265b584a15484532153605265428532813282714231532150212130712054103210b48684534253215365438532813286718271325154317621532150217120))).map Grid.toRows)
private def box21110_2_gram19_run0 : Option (Grid 12) := box21110_2_gram19_run0Rows.map Grid.ofRows
private theorem box21110_2_gram19_run0_eq : (box21110_2_gram18_left.bind (run row21110Orientation.signs 32 0xb182b172b1628132b781b2818271b761b261215061407120b1a5b265b584a15484532153605265428532813282714231532150212130712054103210b48684534253215365438532813286718271325154317621532150217120)) = box21110_2_gram19_run0 := by decide +kernel

private def box21110_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram19_run0.bind (run row21110Orientation.signs 13 0xb182b172b1628132b781b2818271b761b261215061407120b1a5))).map Grid.toRows)
private def box21110_2_gram19_run32 : Option (Grid 12) := box21110_2_gram19_run32Rows.map Grid.ofRows
private theorem box21110_2_gram19_run32_eq : (box21110_2_gram19_run0.bind (run row21110Orientation.signs 13 0xb182b172b1628132b781b2818271b761b261215061407120b1a5)) = box21110_2_gram19_run32 := by decide +kernel

private theorem box21110_2_gram19_run : box21110_2_gram18_left.bind (run row21110Orientation.signs 45 0xb182b172b1628132b781b2818271b761b261215061407120b1a5b265b584a15484532153605265428532813282714231532150212130712054103210b48684534253215365438532813286718271325154317621532150217120) = box21110_2_gram19_run32 :=
  run_from_eq row21110Orientation.signs 32 13 0xb182b172b1628132b781b2818271b761b261215061407120b1a5b265b584a15484532153605265428532813282714231532150212130712054103210b48684534253215365438532813286718271325154317621532150217120 box21110_2_gram19_run0_eq (box21110_2_gram19_run32_eq)

def box21110_2_gram19 : Tree 12 := .close 45 0xb182b172b1628132b781b2818271b761b261215061407120b1a5b265b584a15484532153605265428532813282714231532150212130712054103210b48684534253215365438532813286718271325154317621532150217120
private theorem box21110_2_gram19_checked : box21110_2_gram19.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box21110_2_gram19_run (by decide +kernel)

private def box21110_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram18_right.bind (run row21110Orientation.signs 31 0x9076605296409076654396409076a0519041762196406340614091769076a154a0546052a451964054109087654398328032827176215321502171203210))).map Grid.toRows)
private def box21110_2_gram20_run0 : Option (Grid 12) := box21110_2_gram20_run0Rows.map Grid.ofRows
private theorem box21110_2_gram20_run0_eq : (box21110_2_gram18_right.bind (run row21110Orientation.signs 31 0x9076605296409076654396409076a0519041762196406340614091769076a154a0546052a451964054109087654398328032827176215321502171203210)) = box21110_2_gram20_run0 := by decide +kernel

private theorem box21110_2_gram20_run : box21110_2_gram18_right.bind (run row21110Orientation.signs 31 0x9076605296409076654396409076a0519041762196406340614091769076a154a0546052a451964054109087654398328032827176215321502171203210) = box21110_2_gram20_run0 :=
  box21110_2_gram20_run0_eq

private def box21110_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram20_run0 0 0 0 7 (174921714141475) false).map Grid.toRows)
private def box21110_2_gram20_left : Option (Grid 12) := box21110_2_gram20_leftRows.map Grid.ofRows
private theorem box21110_2_gram20_left_eq : splitChild? row21110Orientation.signs box21110_2_gram20_run0 0 0 0 7 (174921714141475) false = box21110_2_gram20_left := by decide +kernel

private def box21110_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram20_run0 0 0 0 7 (174921714141475) true).map Grid.toRows)
private def box21110_2_gram20_right : Option (Grid 12) := box21110_2_gram20_rightRows.map Grid.ofRows
private theorem box21110_2_gram20_right_eq : splitChild? row21110Orientation.signs box21110_2_gram20_run0 0 0 0 7 (174921714141475) true = box21110_2_gram20_right := by decide +kernel

private def box21110_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram20_left.bind (run row21110Orientation.signs 23 0xa8b6a8548453a690a490964086baa6b8907685a4a854a0548671a690a49096409076a054a4909640907684538532))).map Grid.toRows)
private def box21110_2_gram21_run0 : Option (Grid 12) := box21110_2_gram21_run0Rows.map Grid.ofRows
private theorem box21110_2_gram21_run0_eq : (box21110_2_gram20_left.bind (run row21110Orientation.signs 23 0xa8b6a8548453a690a490964086baa6b8907685a4a854a0548671a690a49096409076a054a4909640907684538532)) = box21110_2_gram21_run0 := by decide +kernel

private theorem box21110_2_gram21_run : box21110_2_gram20_left.bind (run row21110Orientation.signs 23 0xa8b6a8548453a690a490964086baa6b8907685a4a854a0548671a690a49096409076a054a4909640907684538532) = box21110_2_gram21_run0 :=
  box21110_2_gram21_run0_eq

def box21110_2_gram21 : Tree 12 := .close 23 0xa8b6a8548453a690a490964086baa6b8907685a4a854a0548671a690a49096409076a054a4909640907684538532
private theorem box21110_2_gram21_checked : box21110_2_gram21.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box21110_2_gram21_run (by decide +kernel)

private def box21110_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram20_right.bind (run row21110Orientation.signs 26 0x86baa6b8a8b6a8548671a690a4909640a6b89076a854a05484538532813286718271a49096409076813282717621964061407120))).map Grid.toRows)
private def box21110_2_gram22_run0 : Option (Grid 12) := box21110_2_gram22_run0Rows.map Grid.ofRows
private theorem box21110_2_gram22_run0_eq : (box21110_2_gram20_right.bind (run row21110Orientation.signs 26 0x86baa6b8a8b6a8548671a690a4909640a6b89076a854a05484538532813286718271a49096409076813282717621964061407120)) = box21110_2_gram22_run0 := by decide +kernel

private theorem box21110_2_gram22_run : box21110_2_gram20_right.bind (run row21110Orientation.signs 26 0x86baa6b8a8b6a8548671a690a4909640a6b89076a854a05484538532813286718271a49096409076813282717621964061407120) = box21110_2_gram22_run0 :=
  box21110_2_gram22_run0_eq

def box21110_2_gram22 : Tree 12 := .close 26 0x86baa6b8a8b6a8548671a690a4909640a6b89076a854a05484538532813286718271a49096409076813282717621964061407120
private theorem box21110_2_gram22_checked : box21110_2_gram22.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box21110_2_gram22_run (by decide +kernel)

def box21110_2_gram20 : Tree 12 := .split 31 0x9076605296409076654396409076a0519041762196406340614091769076a154a0546052a451964054109087654398328032827176215321502171203210 0 7 (174921714141475) box21110_2_gram21 box21110_2_gram22
private theorem box21110_2_gram20_checked : box21110_2_gram20.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box21110_2_gram20_run box21110_2_gram20_left_eq box21110_2_gram20_right_eq box21110_2_gram21_checked box21110_2_gram22_checked

def box21110_2_gram18 : Tree 12 := .split 0 0x0 1 2 (62454279568831) box21110_2_gram19 box21110_2_gram20
private theorem box21110_2_gram18_checked : box21110_2_gram18.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box21110_2_gram18_run box21110_2_gram18_left_eq box21110_2_gram18_right_eq box21110_2_gram19_checked box21110_2_gram20_checked

private def box21110_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram17_right.bind (run row21110Orientation.signs 17 0x81328271614060528132827165438132827163406052813282716543813282717120))).map Grid.toRows)
private def box21110_2_gram23_run0 : Option (Grid 12) := box21110_2_gram23_run0Rows.map Grid.ofRows
private theorem box21110_2_gram23_run0_eq : (box21110_2_gram17_right.bind (run row21110Orientation.signs 17 0x81328271614060528132827165438132827163406052813282716543813282717120)) = box21110_2_gram23_run0 := by decide +kernel

private theorem box21110_2_gram23_run : box21110_2_gram17_right.bind (run row21110Orientation.signs 17 0x81328271614060528132827165438132827163406052813282716543813282717120) = box21110_2_gram23_run0 :=
  box21110_2_gram23_run0_eq

private def box21110_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram23_run0 0 0 1 2 (62454279568831) false).map Grid.toRows)
private def box21110_2_gram23_left : Option (Grid 12) := box21110_2_gram23_leftRows.map Grid.ofRows
private theorem box21110_2_gram23_left_eq : splitChild? row21110Orientation.signs box21110_2_gram23_run0 0 0 1 2 (62454279568831) false = box21110_2_gram23_left := by decide +kernel

private def box21110_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram23_run0 0 0 1 2 (62454279568831) true).map Grid.toRows)
private def box21110_2_gram23_right : Option (Grid 12) := box21110_2_gram23_rightRows.map Grid.ofRows
private theorem box21110_2_gram23_right_eq : splitChild? row21110Orientation.signs box21110_2_gram23_run0 0 0 1 2 (62454279568831) true = box21110_2_gram23_right := by decide +kernel

private def box21110_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram23_left.bind (run row21110Orientation.signs 20 0x825442838253854382715321213084b6b48584537152853281328671827132515431762153217120))).map Grid.toRows)
private def box21110_2_gram24_run0 : Option (Grid 12) := box21110_2_gram24_run0Rows.map Grid.ofRows
private theorem box21110_2_gram24_run0_eq : (box21110_2_gram23_left.bind (run row21110Orientation.signs 20 0x825442838253854382715321213084b6b48584537152853281328671827132515431762153217120)) = box21110_2_gram24_run0 := by decide +kernel

private theorem box21110_2_gram24_run : box21110_2_gram23_left.bind (run row21110Orientation.signs 20 0x825442838253854382715321213084b6b48584537152853281328671827132515431762153217120) = box21110_2_gram24_run0 :=
  box21110_2_gram24_run0_eq

def box21110_2_gram24 : Tree 12 := .close 20 0x825442838253854382715321213084b6b48584537152853281328671827132515431762153217120
private theorem box21110_2_gram24_checked : box21110_2_gram24.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box21110_2_gram24_run (by decide +kernel)

private def box21110_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram23_right.bind (run row21110Orientation.signs 30 0xb486b1a5b175b5848132867182716140b486a154605285328432813286718271a4515410654375328132827142317621732153215021712042103210))).map Grid.toRows)
private def box21110_2_gram25_run0 : Option (Grid 12) := box21110_2_gram25_run0Rows.map Grid.ofRows
private theorem box21110_2_gram25_run0_eq : (box21110_2_gram23_right.bind (run row21110Orientation.signs 30 0xb486b1a5b175b5848132867182716140b486a154605285328432813286718271a4515410654375328132827142317621732153215021712042103210)) = box21110_2_gram25_run0 := by decide +kernel

private theorem box21110_2_gram25_run : box21110_2_gram23_right.bind (run row21110Orientation.signs 30 0xb486b1a5b175b5848132867182716140b486a154605285328432813286718271a4515410654375328132827142317621732153215021712042103210) = box21110_2_gram25_run0 :=
  box21110_2_gram25_run0_eq

private def box21110_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram25_run0 0 0 0 7 (194904698620033) false).map Grid.toRows)
private def box21110_2_gram25_left : Option (Grid 12) := box21110_2_gram25_leftRows.map Grid.ofRows
private theorem box21110_2_gram25_left_eq : splitChild? row21110Orientation.signs box21110_2_gram25_run0 0 0 0 7 (194904698620033) false = box21110_2_gram25_left := by decide +kernel

private def box21110_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram25_run0 0 0 0 7 (194904698620033) true).map Grid.toRows)
private def box21110_2_gram25_right : Option (Grid 12) := box21110_2_gram25_rightRows.map Grid.ofRows
private theorem box21110_2_gram25_right_eq : splitChild? row21110Orientation.signs box21110_2_gram25_run0 0 0 0 7 (194904698620033) true = box21110_2_gram25_right := by decide +kernel

private def box21110_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram25_left.bind (run row21110Orientation.signs 32 0x214042b6b48585b4b283b462b35285328432b381b2818271b261b176b175b584b781b4606140b175b084b083605281328032b7818271b375b17565438132b7818271b761762163407120))).map Grid.toRows)
private def box21110_2_gram26_run0 : Option (Grid 12) := box21110_2_gram26_run0Rows.map Grid.ofRows
private theorem box21110_2_gram26_run0_eq : (box21110_2_gram25_left.bind (run row21110Orientation.signs 32 0x214042b6b48585b4b283b462b35285328432b381b2818271b261b176b175b584b781b4606140b175b084b083605281328032b7818271b375b17565438132b7818271b761762163407120)) = box21110_2_gram26_run0 := by decide +kernel

private def box21110_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram26_run0.bind (run row21110Orientation.signs 5 0x214042b6b48585b4b283))).map Grid.toRows)
private def box21110_2_gram26_run32 : Option (Grid 12) := box21110_2_gram26_run32Rows.map Grid.ofRows
private theorem box21110_2_gram26_run32_eq : (box21110_2_gram26_run0.bind (run row21110Orientation.signs 5 0x214042b6b48585b4b283)) = box21110_2_gram26_run32 := by decide +kernel

private theorem box21110_2_gram26_run : box21110_2_gram25_left.bind (run row21110Orientation.signs 37 0x214042b6b48585b4b283b462b35285328432b381b2818271b261b176b175b584b781b4606140b175b084b083605281328032b7818271b375b17565438132b7818271b761762163407120) = box21110_2_gram26_run32 :=
  run_from_eq row21110Orientation.signs 32 5 0x214042b6b48585b4b283b462b35285328432b381b2818271b261b176b175b584b781b4606140b175b084b083605281328032b7818271b375b17565438132b7818271b761762163407120 box21110_2_gram26_run0_eq (box21110_2_gram26_run32_eq)

def box21110_2_gram26 : Tree 12 := .close 37 0x214042b6b48585b4b283b462b35285328432b381b2818271b261b176b175b584b781b4606140b175b084b083605281328032b7818271b375b17565438132b7818271b761762163407120
private theorem box21110_2_gram26_checked : box21110_2_gram26.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box21110_2_gram26_run (by decide +kernel)

private def box21110_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram25_right.bind (run row21110Orientation.signs 32 0x85b4b46284628532843286b1b2818271b2616140b176b485b175b5846052853284328132b7818271b486b1a5b175b5846543853275328432813286718271b7617621732163407120))).map Grid.toRows)
private def box21110_2_gram27_run0 : Option (Grid 12) := box21110_2_gram27_run0Rows.map Grid.ofRows
private theorem box21110_2_gram27_run0_eq : (box21110_2_gram25_right.bind (run row21110Orientation.signs 32 0x85b4b46284628532843286b1b2818271b2616140b176b485b175b5846052853284328132b7818271b486b1a5b175b5846543853275328432813286718271b7617621732163407120)) = box21110_2_gram27_run0 := by decide +kernel

private def box21110_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram27_run0.bind (run row21110Orientation.signs 4 0x85b4b46284628532))).map Grid.toRows)
private def box21110_2_gram27_run32 : Option (Grid 12) := box21110_2_gram27_run32Rows.map Grid.ofRows
private theorem box21110_2_gram27_run32_eq : (box21110_2_gram27_run0.bind (run row21110Orientation.signs 4 0x85b4b46284628532)) = box21110_2_gram27_run32 := by decide +kernel

private theorem box21110_2_gram27_run : box21110_2_gram25_right.bind (run row21110Orientation.signs 36 0x85b4b46284628532843286b1b2818271b2616140b176b485b175b5846052853284328132b7818271b486b1a5b175b5846543853275328432813286718271b7617621732163407120) = box21110_2_gram27_run32 :=
  run_from_eq row21110Orientation.signs 32 4 0x85b4b46284628532843286b1b2818271b2616140b176b485b175b5846052853284328132b7818271b486b1a5b175b5846543853275328432813286718271b7617621732163407120 box21110_2_gram27_run0_eq (box21110_2_gram27_run32_eq)

def box21110_2_gram27 : Tree 12 := .close 36 0x85b4b46284628532843286b1b2818271b2616140b176b485b175b5846052853284328132b7818271b486b1a5b175b5846543853275328432813286718271b7617621732163407120
private theorem box21110_2_gram27_checked : box21110_2_gram27.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box21110_2_gram27_run (by decide +kernel)

def box21110_2_gram25 : Tree 12 := .split 30 0xb486b1a5b175b5848132867182716140b486a154605285328432813286718271a4515410654375328132827142317621732153215021712042103210 0 7 (194904698620033) box21110_2_gram26 box21110_2_gram27
private theorem box21110_2_gram25_checked : box21110_2_gram25.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box21110_2_gram25_run box21110_2_gram25_left_eq box21110_2_gram25_right_eq box21110_2_gram26_checked box21110_2_gram27_checked

def box21110_2_gram23 : Tree 12 := .split 17 0x81328271614060528132827165438132827163406052813282716543813282717120 1 2 (62454279568831) box21110_2_gram24 box21110_2_gram25
private theorem box21110_2_gram23_checked : box21110_2_gram23.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box21110_2_gram23_run box21110_2_gram23_left_eq box21110_2_gram23_right_eq box21110_2_gram24_checked box21110_2_gram25_checked

def box21110_2_gram17 : Tree 12 := .split 10 0x2153541032102153532150213210215353213210 0 7 (184913206380754) box21110_2_gram18 box21110_2_gram23
private theorem box21110_2_gram17_checked : box21110_2_gram17.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box21110_2_gram17_run box21110_2_gram17_left_eq box21110_2_gram17_right_eq box21110_2_gram18_checked box21110_2_gram23_checked

private def box21110_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram16_right.bind (run row21110Orientation.signs 9 0x213054103210925350212130321021303210))).map Grid.toRows)
private def box21110_2_gram28_run0 : Option (Grid 12) := box21110_2_gram28_run0Rows.map Grid.ofRows
private theorem box21110_2_gram28_run0_eq : (box21110_2_gram16_right.bind (run row21110Orientation.signs 9 0x213054103210925350212130321021303210)) = box21110_2_gram28_run0 := by decide +kernel

private theorem box21110_2_gram28_run : box21110_2_gram16_right.bind (run row21110Orientation.signs 9 0x213054103210925350212130321021303210) = box21110_2_gram28_run0 :=
  box21110_2_gram28_run0_eq

private def box21110_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram28_run0 0 0 0 7 (184913206380754) false).map Grid.toRows)
private def box21110_2_gram28_left : Option (Grid 12) := box21110_2_gram28_leftRows.map Grid.ofRows
private theorem box21110_2_gram28_left_eq : splitChild? row21110Orientation.signs box21110_2_gram28_run0 0 0 0 7 (184913206380754) false = box21110_2_gram28_left := by decide +kernel

private def box21110_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram28_run0 0 0 0 7 (184913206380754) true).map Grid.toRows)
private def box21110_2_gram28_right : Option (Grid 12) := box21110_2_gram28_rightRows.map Grid.ofRows
private theorem box21110_2_gram28_right_eq : splitChild? row21110Orientation.signs box21110_2_gram28_run0 0 0 0 7 (184913206380754) true = box21110_2_gram28_right := by decide +kernel

private def box21110_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram28_left.bind (run row21110Orientation.signs 11 0x96406140908760529832803282716521654373207120))).map Grid.toRows)
private def box21110_2_gram29_run0 : Option (Grid 12) := box21110_2_gram29_run0Rows.map Grid.ofRows
private theorem box21110_2_gram29_run0_eq : (box21110_2_gram28_left.bind (run row21110Orientation.signs 11 0x96406140908760529832803282716521654373207120)) = box21110_2_gram29_run0 := by decide +kernel

private theorem box21110_2_gram29_run : box21110_2_gram28_left.bind (run row21110Orientation.signs 11 0x96406140908760529832803282716521654373207120) = box21110_2_gram29_run0 :=
  box21110_2_gram29_run0_eq

private def box21110_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram29_run0 0 0 1 2 (88456779969251) false).map Grid.toRows)
private def box21110_2_gram29_left : Option (Grid 12) := box21110_2_gram29_leftRows.map Grid.ofRows
private theorem box21110_2_gram29_left_eq : splitChild? row21110Orientation.signs box21110_2_gram29_run0 0 0 1 2 (88456779969251) false = box21110_2_gram29_left := by decide +kernel

private def box21110_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram29_run0 0 0 1 2 (88456779969251) true).map Grid.toRows)
private def box21110_2_gram29_right : Option (Grid 12) := box21110_2_gram29_rightRows.map Grid.ofRows
private theorem box21110_2_gram29_right_eq : splitChild? row21110Orientation.signs box21110_2_gram29_run0 0 0 1 2 (88456779969251) true = box21110_2_gram29_right := by decide +kernel

private def box21110_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram29_left.bind (run row21110Orientation.signs 32 0xa8b6a854a690a490964086baa6b89076a854a05485328432867182717621a690a4909640864061409076a0546052a49096409076a495654395328432813280328271a0517621964095406340614054109076a154927360526542543142317621732153215021712042103210))).map Grid.toRows)
private def box21110_2_gram30_run0 : Option (Grid 12) := box21110_2_gram30_run0Rows.map Grid.ofRows
private theorem box21110_2_gram30_run0_eq : (box21110_2_gram29_left.bind (run row21110Orientation.signs 32 0xa8b6a854a690a490964086baa6b89076a854a05485328432867182717621a690a4909640864061409076a0546052a49096409076a495654395328432813280328271a0517621964095406340614054109076a154927360526542543142317621732153215021712042103210)) = box21110_2_gram30_run0 := by decide +kernel

private def box21110_2_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram30_run0.bind (run row21110Orientation.signs 22 0xa8b6a854a690a490964086baa6b89076a854a05485328432867182717621a690a4909640864061409076a054))).map Grid.toRows)
private def box21110_2_gram30_run32 : Option (Grid 12) := box21110_2_gram30_run32Rows.map Grid.ofRows
private theorem box21110_2_gram30_run32_eq : (box21110_2_gram30_run0.bind (run row21110Orientation.signs 22 0xa8b6a854a690a490964086baa6b89076a854a05485328432867182717621a690a4909640864061409076a054)) = box21110_2_gram30_run32 := by decide +kernel

private theorem box21110_2_gram30_run : box21110_2_gram29_left.bind (run row21110Orientation.signs 54 0xa8b6a854a690a490964086baa6b89076a854a05485328432867182717621a690a4909640864061409076a0546052a49096409076a495654395328432813280328271a0517621964095406340614054109076a154927360526542543142317621732153215021712042103210) = box21110_2_gram30_run32 :=
  run_from_eq row21110Orientation.signs 32 22 0xa8b6a854a690a490964086baa6b89076a854a05485328432867182717621a690a4909640864061409076a0546052a49096409076a495654395328432813280328271a0517621964095406340614054109076a154927360526542543142317621732153215021712042103210 box21110_2_gram30_run0_eq (box21110_2_gram30_run32_eq)

def box21110_2_gram30 : Tree 12 := .close 54 0xa8b6a854a690a490964086baa6b89076a854a05485328432867182717621a690a4909640864061409076a0546052a49096409076a495654395328432813280328271a0517621964095406340614054109076a154927360526542543142317621732153215021712042103210
private theorem box21110_2_gram30_checked : box21110_2_gram30.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box21110_2_gram30_run (by decide +kernel)

private def box21110_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram29_right.bind (run row21110Orientation.signs 32 0xa6b0a69096409076b084b064a0546052843282717621652180215021a4909640614021307120541042103210b4869076a495a05460528432813286718271a05176216521502196408640614021307120541032109076a495a154957360526542953275328432813280328271543142317621732153215021213071203210))).map Grid.toRows)
private def box21110_2_gram31_run0 : Option (Grid 12) := box21110_2_gram31_run0Rows.map Grid.ofRows
private theorem box21110_2_gram31_run0_eq : (box21110_2_gram29_right.bind (run row21110Orientation.signs 32 0xa6b0a69096409076b084b064a0546052843282717621652180215021a4909640614021307120541042103210b4869076a495a05460528432813286718271a05176216521502196408640614021307120541032109076a495a154957360526542953275328432813280328271543142317621732153215021213071203210)) = box21110_2_gram31_run0 := by decide +kernel

private def box21110_2_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram31_run0.bind (run row21110Orientation.signs 31 0xa6b0a69096409076b084b064a0546052843282717621652180215021a4909640614021307120541042103210b4869076a495a05460528432813286718271))).map Grid.toRows)
private def box21110_2_gram31_run32 : Option (Grid 12) := box21110_2_gram31_run32Rows.map Grid.ofRows
private theorem box21110_2_gram31_run32_eq : (box21110_2_gram31_run0.bind (run row21110Orientation.signs 31 0xa6b0a69096409076b084b064a0546052843282717621652180215021a4909640614021307120541042103210b4869076a495a05460528432813286718271)) = box21110_2_gram31_run32 := by decide +kernel

private theorem box21110_2_gram31_run : box21110_2_gram29_right.bind (run row21110Orientation.signs 63 0xa6b0a69096409076b084b064a0546052843282717621652180215021a4909640614021307120541042103210b4869076a495a05460528432813286718271a05176216521502196408640614021307120541032109076a495a154957360526542953275328432813280328271543142317621732153215021213071203210) = box21110_2_gram31_run32 :=
  run_from_eq row21110Orientation.signs 32 31 0xa6b0a69096409076b084b064a0546052843282717621652180215021a4909640614021307120541042103210b4869076a495a05460528432813286718271a05176216521502196408640614021307120541032109076a495a154957360526542953275328432813280328271543142317621732153215021213071203210 box21110_2_gram31_run0_eq (box21110_2_gram31_run32_eq)

def box21110_2_gram31 : Tree 12 := .close 63 0xa6b0a69096409076b084b064a0546052843282717621652180215021a4909640614021307120541042103210b4869076a495a05460528432813286718271a05176216521502196408640614021307120541032109076a495a154957360526542953275328432813280328271543142317621732153215021213071203210
private theorem box21110_2_gram31_checked : box21110_2_gram31.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box21110_2_gram31_run (by decide +kernel)

def box21110_2_gram29 : Tree 12 := .split 11 0x96406140908760529832803282716521654373207120 1 2 (88456779969251) box21110_2_gram30 box21110_2_gram31
private theorem box21110_2_gram29_checked : box21110_2_gram29.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box21110_2_gram29_run box21110_2_gram29_left_eq box21110_2_gram29_right_eq box21110_2_gram30_checked box21110_2_gram31_checked

private def box21110_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram28_right.bind (run row21110Orientation.signs 1 0x6543))).map Grid.toRows)
private def box21110_2_gram32_run0 : Option (Grid 12) := box21110_2_gram32_run0Rows.map Grid.ofRows
private theorem box21110_2_gram32_run0_eq : (box21110_2_gram28_right.bind (run row21110Orientation.signs 1 0x6543)) = box21110_2_gram32_run0 := by decide +kernel

private theorem box21110_2_gram32_run : box21110_2_gram28_right.bind (run row21110Orientation.signs 1 0x6543) = box21110_2_gram32_run0 :=
  box21110_2_gram32_run0_eq

private def box21110_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram32_run0 0 0 1 2 (88456779969251) false).map Grid.toRows)
private def box21110_2_gram32_left : Option (Grid 12) := box21110_2_gram32_leftRows.map Grid.ofRows
private theorem box21110_2_gram32_left_eq : splitChild? row21110Orientation.signs box21110_2_gram32_run0 0 0 1 2 (88456779969251) false = box21110_2_gram32_left := by decide +kernel

private def box21110_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram32_run0 0 0 1 2 (88456779969251) true).map Grid.toRows)
private def box21110_2_gram32_right : Option (Grid 12) := box21110_2_gram32_rightRows.map Grid.ofRows
private theorem box21110_2_gram32_right_eq : splitChild? row21110Orientation.signs box21110_2_gram32_run0 0 0 1 2 (88456779969251) true = box21110_2_gram32_right := by decide +kernel

private def box21110_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram32_left.bind (run row21110Orientation.signs 32 0x759474537532549095ba9076b9a5738585b4b5848532b960b4609640954095ba9087b584b084b064605298328032827198418021b486917692739253654385328432813286718271762196406340614054109087957360526542983281328032827154314231732153215021712042103210))).map Grid.toRows)
private def box21110_2_gram33_run0 : Option (Grid 12) := box21110_2_gram33_run0Rows.map Grid.ofRows
private theorem box21110_2_gram33_run0_eq : (box21110_2_gram32_left.bind (run row21110Orientation.signs 32 0x759474537532549095ba9076b9a5738585b4b5848532b960b4609640954095ba9087b584b084b064605298328032827198418021b486917692739253654385328432813286718271762196406340614054109087957360526542983281328032827154314231732153215021712042103210)) = box21110_2_gram33_run0 := by decide +kernel

private def box21110_2_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram33_run0.bind (run row21110Orientation.signs 25 0x759474537532549095ba9076b9a5738585b4b5848532b960b4609640954095ba9087b584b084b06460529832803282719841))).map Grid.toRows)
private def box21110_2_gram33_run32 : Option (Grid 12) := box21110_2_gram33_run32Rows.map Grid.ofRows
private theorem box21110_2_gram33_run32_eq : (box21110_2_gram33_run0.bind (run row21110Orientation.signs 25 0x759474537532549095ba9076b9a5738585b4b5848532b960b4609640954095ba9087b584b084b06460529832803282719841)) = box21110_2_gram33_run32 := by decide +kernel

private theorem box21110_2_gram33_run : box21110_2_gram32_left.bind (run row21110Orientation.signs 57 0x759474537532549095ba9076b9a5738585b4b5848532b960b4609640954095ba9087b584b084b064605298328032827198418021b486917692739253654385328432813286718271762196406340614054109087957360526542983281328032827154314231732153215021712042103210) = box21110_2_gram33_run32 :=
  run_from_eq row21110Orientation.signs 32 25 0x759474537532549095ba9076b9a5738585b4b5848532b960b4609640954095ba9087b584b084b064605298328032827198418021b486917692739253654385328432813286718271762196406340614054109087957360526542983281328032827154314231732153215021712042103210 box21110_2_gram33_run0_eq (box21110_2_gram33_run32_eq)

def box21110_2_gram33 : Tree 12 := .close 57 0x759474537532549095ba9076b9a5738585b4b5848532b960b4609640954095ba9087b584b084b064605298328032827198418021b486917692739253654385328432813286718271762196406340614054109087957360526542983281328032827154314231732153215021712042103210
private theorem box21110_2_gram33_checked : box21110_2_gram33.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box21110_2_gram33_run (by decide +kernel)

private def box21110_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram32_right.bind (run row21110Orientation.signs 32 0xb0969076b9a5b584b084b0546052853284328032827142317621652153218021b46096406140321095ba9076b9a5b584b08460529532853284328132803282714231762165215321802150219640614021307120541042103210b48690769273605284328132b0328671827190414231762165217321502196406140213071203210917696747453605265428132827142317621652173215321502121307420712042103210))).map Grid.toRows)
private def box21110_2_gram34_run0 : Option (Grid 12) := box21110_2_gram34_run0Rows.map Grid.ofRows
private theorem box21110_2_gram34_run0_eq : (box21110_2_gram32_right.bind (run row21110Orientation.signs 32 0xb0969076b9a5b584b084b0546052853284328032827142317621652153218021b46096406140321095ba9076b9a5b584b08460529532853284328132803282714231762165215321802150219640614021307120541042103210b48690769273605284328132b0328671827190414231762165217321502196406140213071203210917696747453605265428132827142317621652173215321502121307420712042103210)) = box21110_2_gram34_run0 := by decide +kernel

private def box21110_2_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram34_run0.bind (run row21110Orientation.signs 32 0xb0969076b9a5b584b084b0546052853284328032827142317621652153218021b46096406140321095ba9076b9a5b584b08460529532853284328132803282714231762165215321802150219640614021307120541042103210b48690769273605284328132))).map Grid.toRows)
private def box21110_2_gram34_run32 : Option (Grid 12) := box21110_2_gram34_run32Rows.map Grid.ofRows
private theorem box21110_2_gram34_run32_eq : (box21110_2_gram34_run0.bind (run row21110Orientation.signs 32 0xb0969076b9a5b584b084b0546052853284328032827142317621652153218021b46096406140321095ba9076b9a5b584b08460529532853284328132803282714231762165215321802150219640614021307120541042103210b48690769273605284328132)) = box21110_2_gram34_run32 := by decide +kernel

private def box21110_2_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram34_run32.bind (run row21110Orientation.signs 19 0xb0969076b9a5b584b084b0546052853284328032827142317621652153218021b46096406140))).map Grid.toRows)
private def box21110_2_gram34_run64 : Option (Grid 12) := box21110_2_gram34_run64Rows.map Grid.ofRows
private theorem box21110_2_gram34_run64_eq : (box21110_2_gram34_run32.bind (run row21110Orientation.signs 19 0xb0969076b9a5b584b084b0546052853284328032827142317621652153218021b46096406140)) = box21110_2_gram34_run64 := by decide +kernel

private theorem box21110_2_gram34_run : box21110_2_gram32_right.bind (run row21110Orientation.signs 83 0xb0969076b9a5b584b084b0546052853284328032827142317621652153218021b46096406140321095ba9076b9a5b584b08460529532853284328132803282714231762165215321802150219640614021307120541042103210b48690769273605284328132b0328671827190414231762165217321502196406140213071203210917696747453605265428132827142317621652173215321502121307420712042103210) = box21110_2_gram34_run64 :=
  run_from_eq row21110Orientation.signs 32 51 0xb0969076b9a5b584b084b0546052853284328032827142317621652153218021b46096406140321095ba9076b9a5b584b08460529532853284328132803282714231762165215321802150219640614021307120541042103210b48690769273605284328132b0328671827190414231762165217321502196406140213071203210917696747453605265428132827142317621652173215321502121307420712042103210 box21110_2_gram34_run0_eq (run_from_eq row21110Orientation.signs 32 19 0xb0969076b9a5b584b084b0546052853284328032827142317621652153218021b46096406140321095ba9076b9a5b584b08460529532853284328132803282714231762165215321802150219640614021307120541042103210b48690769273605284328132 box21110_2_gram34_run32_eq (box21110_2_gram34_run64_eq))

def box21110_2_gram34 : Tree 12 := .close 83 0xb0969076b9a5b584b084b0546052853284328032827142317621652153218021b46096406140321095ba9076b9a5b584b08460529532853284328132803282714231762165215321802150219640614021307120541042103210b48690769273605284328132b0328671827190414231762165217321502196406140213071203210917696747453605265428132827142317621652173215321502121307420712042103210
private theorem box21110_2_gram34_checked : box21110_2_gram34.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box21110_2_gram34_run (by decide +kernel)

def box21110_2_gram32 : Tree 12 := .split 1 0x6543 1 2 (88456779969251) box21110_2_gram33 box21110_2_gram34
private theorem box21110_2_gram32_checked : box21110_2_gram32.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box21110_2_gram32_run box21110_2_gram32_left_eq box21110_2_gram32_right_eq box21110_2_gram33_checked box21110_2_gram34_checked

def box21110_2_gram28 : Tree 12 := .split 9 0x213054103210925350212130321021303210 0 7 (184913206380754) box21110_2_gram29 box21110_2_gram32
private theorem box21110_2_gram28_checked : box21110_2_gram28.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box21110_2_gram28_run box21110_2_gram28_left_eq box21110_2_gram28_right_eq box21110_2_gram29_checked box21110_2_gram32_checked

def box21110_2_gram16 : Tree 12 := .split 0 0x0 1 2 (78145238835718) box21110_2_gram17 box21110_2_gram28
theorem box21110_2_gram16_checked : box21110_2_gram16.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_2_gram16_run box21110_2_gram16_left_eq box21110_2_gram16_right_eq box21110_2_gram17_checked box21110_2_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

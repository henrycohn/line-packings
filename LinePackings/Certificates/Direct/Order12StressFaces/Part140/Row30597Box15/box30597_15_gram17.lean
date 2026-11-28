module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds

/-! # Gram checks for row 30597 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_15_gram17_run : box30597_15_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_15_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_15_gram3_right

private def box30597_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram3_right 0 0 1 2 (140160770858961) false).map Grid.toRows)
private def box30597_15_gram17_left : Option (Grid 12) := box30597_15_gram17_leftRows.map Grid.ofRows
private theorem box30597_15_gram17_left_eq : splitChild? row30597Orientation.signs box30597_15_gram3_right 0 0 1 2 (140160770858961) false = box30597_15_gram17_left := by decide +kernel

private def box30597_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram3_right 0 0 1 2 (140160770858961) true).map Grid.toRows)
private def box30597_15_gram17_right : Option (Grid 12) := box30597_15_gram17_rightRows.map Grid.ofRows
private theorem box30597_15_gram17_right_eq : splitChild? row30597Orientation.signs box30597_15_gram3_right 0 0 1 2 (140160770858961) true = box30597_15_gram17_right := by decide +kernel

private def box30597_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram17_left.bind (run row30597Orientation.signs 6 0x645254713270715270525021))).map Grid.toRows)
private def box30597_15_gram18_run0 : Option (Grid 12) := box30597_15_gram18_run0Rows.map Grid.ofRows
private theorem box30597_15_gram18_run0_eq : (box30597_15_gram17_left.bind (run row30597Orientation.signs 6 0x645254713270715270525021)) = box30597_15_gram18_run0 := by decide +kernel

private theorem box30597_15_gram18_run : box30597_15_gram17_left.bind (run row30597Orientation.signs 6 0x645254713270715270525021) = box30597_15_gram18_run0 :=
  box30597_15_gram18_run0_eq

private def box30597_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram18_run0 0 0 1 10 (132730801628100) false).map Grid.toRows)
private def box30597_15_gram18_left : Option (Grid 12) := box30597_15_gram18_leftRows.map Grid.ofRows
private theorem box30597_15_gram18_left_eq : splitChild? row30597Orientation.signs box30597_15_gram18_run0 0 0 1 10 (132730801628100) false = box30597_15_gram18_left := by decide +kernel

private def box30597_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram18_run0 0 0 1 10 (132730801628100) true).map Grid.toRows)
private def box30597_15_gram18_right : Option (Grid 12) := box30597_15_gram18_rightRows.map Grid.ofRows
private theorem box30597_15_gram18_right_eq : splitChild? row30597Orientation.signs box30597_15_gram18_run0 0 0 1 10 (132730801628100) true = box30597_15_gram18_right := by decide +kernel

private def box30597_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram18_left.bind (run row30597Orientation.signs 7 0xa47542755471a75171a5a265a621))).map Grid.toRows)
private def box30597_15_gram19_run0 : Option (Grid 12) := box30597_15_gram19_run0Rows.map Grid.ofRows
private theorem box30597_15_gram19_run0_eq : (box30597_15_gram18_left.bind (run row30597Orientation.signs 7 0xa47542755471a75171a5a265a621)) = box30597_15_gram19_run0 := by decide +kernel

private theorem box30597_15_gram19_run : box30597_15_gram18_left.bind (run row30597Orientation.signs 7 0xa47542755471a75171a5a265a621) = box30597_15_gram19_run0 :=
  box30597_15_gram19_run0_eq

private def box30597_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram19_run0 0 0 1 2 (127187433879248) false).map Grid.toRows)
private def box30597_15_gram19_left : Option (Grid 12) := box30597_15_gram19_leftRows.map Grid.ofRows
private theorem box30597_15_gram19_left_eq : splitChild? row30597Orientation.signs box30597_15_gram19_run0 0 0 1 2 (127187433879248) false = box30597_15_gram19_left := by decide +kernel

private def box30597_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram19_run0 0 0 1 2 (127187433879248) true).map Grid.toRows)
private def box30597_15_gram19_right : Option (Grid 12) := box30597_15_gram19_rightRows.map Grid.ofRows
private theorem box30597_15_gram19_right_eq : splitChild? row30597Orientation.signs box30597_15_gram19_run0 0 0 1 2 (127187433879248) true = box30597_15_gram19_right := by decide +kernel

private def box30597_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram19_left.bind (run row30597Orientation.signs 32 0xa0b6b094b4a240b9a265b094b4a2b261b061904191b7407664a5a6756475427597b4b4a2b1a2a4715471b761b261a061a751a265b1a2b0a27152615270526052a051a6215021))).map Grid.toRows)
private def box30597_15_gram20_run0 : Option (Grid 12) := box30597_15_gram20_run0Rows.map Grid.ofRows
private theorem box30597_15_gram20_run0_eq : (box30597_15_gram19_left.bind (run row30597Orientation.signs 32 0xa0b6b094b4a240b9a265b094b4a2b261b061904191b7407664a5a6756475427597b4b4a2b1a2a4715471b761b261a061a751a265b1a2b0a27152615270526052a051a6215021)) = box30597_15_gram20_run0 := by decide +kernel

private def box30597_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram20_run0.bind (run row30597Orientation.signs 3 0xa0b6b094b4a2))).map Grid.toRows)
private def box30597_15_gram20_run32 : Option (Grid 12) := box30597_15_gram20_run32Rows.map Grid.ofRows
private theorem box30597_15_gram20_run32_eq : (box30597_15_gram20_run0.bind (run row30597Orientation.signs 3 0xa0b6b094b4a2)) = box30597_15_gram20_run32 := by decide +kernel

private theorem box30597_15_gram20_run : box30597_15_gram19_left.bind (run row30597Orientation.signs 35 0xa0b6b094b4a240b9a265b094b4a2b261b061904191b7407664a5a6756475427597b4b4a2b1a2a4715471b761b261a061a751a265b1a2b0a27152615270526052a051a6215021) = box30597_15_gram20_run32 :=
  run_from_eq row30597Orientation.signs 32 3 0xa0b6b094b4a240b9a265b094b4a2b261b061904191b7407664a5a6756475427597b4b4a2b1a2a4715471b761b261a061a751a265b1a2b0a27152615270526052a051a6215021 box30597_15_gram20_run0_eq (box30597_15_gram20_run32_eq)

def box30597_15_gram20 : Tree 12 := .close 35 0xa0b6b094b4a240b9a265b094b4a2b261b061904191b7407664a5a6756475427597b4b4a2b1a2a4715471b761b261a061a751a265b1a2b0a27152615270526052a051a6215021
private theorem box30597_15_gram20_checked : box30597_15_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram20_run (by decide +kernel)

private def box30597_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram19_right.bind (run row30597Orientation.signs 32 0xa0b6b0939043a061a6b0b370b76043b9b0939043b4a2b761b361b261b0616370b16043b97354b0939043b3616370537043b97354b361b061637053707354b4a2b1a2b0a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071a751b32132704075b1a27152615270526052a051502131203210))).map Grid.toRows)
private def box30597_15_gram21_run0 : Option (Grid 12) := box30597_15_gram21_run0Rows.map Grid.ofRows
private theorem box30597_15_gram21_run0_eq : (box30597_15_gram19_right.bind (run row30597Orientation.signs 32 0xa0b6b0939043a061a6b0b370b76043b9b0939043b4a2b761b361b261b0616370b16043b97354b0939043b3616370537043b97354b361b061637053707354b4a2b1a2b0a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071a751b32132704075b1a27152615270526052a051502131203210)) = box30597_15_gram21_run0 := by decide +kernel

private def box30597_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram21_run0.bind (run row30597Orientation.signs 32 0xa0b6b0939043a061a6b0b370b76043b9b0939043b4a2b761b361b261b0616370b16043b97354b0939043b3616370537043b97354b361b061637053707354b4a2))).map Grid.toRows)
private def box30597_15_gram21_run32 : Option (Grid 12) := box30597_15_gram21_run32Rows.map Grid.ofRows
private theorem box30597_15_gram21_run32_eq : (box30597_15_gram21_run0.bind (run row30597Orientation.signs 32 0xa0b6b0939043a061a6b0b370b76043b9b0939043b4a2b761b361b261b0616370b16043b97354b0939043b3616370537043b97354b361b061637053707354b4a2)) = box30597_15_gram21_run32 := by decide +kernel

private theorem box30597_15_gram21_run : box30597_15_gram19_right.bind (run row30597Orientation.signs 64 0xa0b6b0939043a061a6b0b370b76043b9b0939043b4a2b761b361b261b0616370b16043b97354b0939043b3616370537043b97354b361b061637053707354b4a2b1a2b0a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071a751b32132704075b1a27152615270526052a051502131203210) = box30597_15_gram21_run32 :=
  run_from_eq row30597Orientation.signs 32 32 0xa0b6b0939043a061a6b0b370b76043b9b0939043b4a2b761b361b261b0616370b16043b97354b0939043b3616370537043b97354b361b061637053707354b4a2b1a2b0a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071a751b32132704075b1a27152615270526052a051502131203210 box30597_15_gram21_run0_eq (box30597_15_gram21_run32_eq)

def box30597_15_gram21 : Tree 12 := .close 64 0xa0b6b0939043a061a6b0b370b76043b9b0939043b4a2b761b361b261b0616370b16043b97354b0939043b3616370537043b97354b361b061637053707354b4a2b1a2b0a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071a751b32132704075b1a27152615270526052a051502131203210
private theorem box30597_15_gram21_checked : box30597_15_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram21_run (by decide +kernel)

def box30597_15_gram19 : Tree 12 := .split 7 0xa47542755471a75171a5a265a621 1 2 (127187433879248) box30597_15_gram20 box30597_15_gram21
private theorem box30597_15_gram19_checked : box30597_15_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram19_run box30597_15_gram19_left_eq box30597_15_gram19_right_eq box30597_15_gram20_checked box30597_15_gram21_checked

private theorem box30597_15_gram22_run : box30597_15_gram18_right.bind (run row30597Orientation.signs 0 0x0) = box30597_15_gram18_right :=
  run_from_zero row30597Orientation.signs 0 box30597_15_gram18_right

private def box30597_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram18_right 0 0 1 2 (127187433879248) false).map Grid.toRows)
private def box30597_15_gram22_left : Option (Grid 12) := box30597_15_gram22_leftRows.map Grid.ofRows
private theorem box30597_15_gram22_left_eq : splitChild? row30597Orientation.signs box30597_15_gram18_right 0 0 1 2 (127187433879248) false = box30597_15_gram22_left := by decide +kernel

private def box30597_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram18_right 0 0 1 2 (127187433879248) true).map Grid.toRows)
private def box30597_15_gram22_right : Option (Grid 12) := box30597_15_gram22_rightRows.map Grid.ofRows
private theorem box30597_15_gram22_right_eq : splitChild? row30597Orientation.signs box30597_15_gram18_right 0 0 1 2 (127187433879248) true = box30597_15_gram22_right := by decide +kernel

private def box30597_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram22_left.bind (run row30597Orientation.signs 32 0x40b9b061904140b991b7b4a2b1a2b761b261b0619041b16040b991b7b093904343b940b9b0939043b361b061637043b97354b4a2b1a2b761b361b261637053707354b1a2b2616321537063507354537097647354b1a2b26153203120407664754275b1a2a4715471a7513270a475a765a2657152615270526052a6215021))).map Grid.toRows)
private def box30597_15_gram23_run0 : Option (Grid 12) := box30597_15_gram23_run0Rows.map Grid.ofRows
private theorem box30597_15_gram23_run0_eq : (box30597_15_gram22_left.bind (run row30597Orientation.signs 32 0x40b9b061904140b991b7b4a2b1a2b761b261b0619041b16040b991b7b093904343b940b9b0939043b361b061637043b97354b4a2b1a2b761b361b261637053707354b1a2b2616321537063507354537097647354b1a2b26153203120407664754275b1a2a4715471a7513270a475a765a2657152615270526052a6215021)) = box30597_15_gram23_run0 := by decide +kernel

private def box30597_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram23_run0.bind (run row30597Orientation.signs 31 0x40b9b061904140b991b7b4a2b1a2b761b261b0619041b16040b991b7b093904343b940b9b0939043b361b061637043b97354b4a2b1a2b761b361b2616370))).map Grid.toRows)
private def box30597_15_gram23_run32 : Option (Grid 12) := box30597_15_gram23_run32Rows.map Grid.ofRows
private theorem box30597_15_gram23_run32_eq : (box30597_15_gram23_run0.bind (run row30597Orientation.signs 31 0x40b9b061904140b991b7b4a2b1a2b761b261b0619041b16040b991b7b093904343b940b9b0939043b361b061637043b97354b4a2b1a2b761b361b2616370)) = box30597_15_gram23_run32 := by decide +kernel

private theorem box30597_15_gram23_run : box30597_15_gram22_left.bind (run row30597Orientation.signs 63 0x40b9b061904140b991b7b4a2b1a2b761b261b0619041b16040b991b7b093904343b940b9b0939043b361b061637043b97354b4a2b1a2b761b361b261637053707354b1a2b2616321537063507354537097647354b1a2b26153203120407664754275b1a2a4715471a7513270a475a765a2657152615270526052a6215021) = box30597_15_gram23_run32 :=
  run_from_eq row30597Orientation.signs 32 31 0x40b9b061904140b991b7b4a2b1a2b761b261b0619041b16040b991b7b093904343b940b9b0939043b361b061637043b97354b4a2b1a2b761b361b261637053707354b1a2b2616321537063507354537097647354b1a2b26153203120407664754275b1a2a4715471a7513270a475a765a2657152615270526052a6215021 box30597_15_gram23_run0_eq (box30597_15_gram23_run32_eq)

def box30597_15_gram23 : Tree 12 := .close 63 0x40b9b061904140b991b7b4a2b1a2b761b261b0619041b16040b991b7b093904343b940b9b0939043b361b061637043b97354b4a2b1a2b761b361b261637053707354b1a2b2616321537063507354537097647354b1a2b26153203120407664754275b1a2a4715471a7513270a475a765a2657152615270526052a6215021
private theorem box30597_15_gram23_checked : box30597_15_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram23_run (by decide +kernel)

private def box30597_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram22_right.bind (run row30597Orientation.signs 32 0x73545370735463215370735463716350534043b997647354b4a2a4714071a451b3215370312040766475427573545471a751537032707320b1a27152615270526052a251502153203210))).map Grid.toRows)
private def box30597_15_gram24_run0 : Option (Grid 12) := box30597_15_gram24_run0Rows.map Grid.ofRows
private theorem box30597_15_gram24_run0_eq : (box30597_15_gram22_right.bind (run row30597Orientation.signs 32 0x73545370735463215370735463716350534043b997647354b4a2a4714071a451b3215370312040766475427573545471a751537032707320b1a27152615270526052a251502153203210)) = box30597_15_gram24_run0 := by decide +kernel

private def box30597_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram24_run0.bind (run row30597Orientation.signs 5 0x73545370735463215370))).map Grid.toRows)
private def box30597_15_gram24_run32 : Option (Grid 12) := box30597_15_gram24_run32Rows.map Grid.ofRows
private theorem box30597_15_gram24_run32_eq : (box30597_15_gram24_run0.bind (run row30597Orientation.signs 5 0x73545370735463215370)) = box30597_15_gram24_run32 := by decide +kernel

private theorem box30597_15_gram24_run : box30597_15_gram22_right.bind (run row30597Orientation.signs 37 0x73545370735463215370735463716350534043b997647354b4a2a4714071a451b3215370312040766475427573545471a751537032707320b1a27152615270526052a251502153203210) = box30597_15_gram24_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0x73545370735463215370735463716350534043b997647354b4a2a4714071a451b3215370312040766475427573545471a751537032707320b1a27152615270526052a251502153203210 box30597_15_gram24_run0_eq (box30597_15_gram24_run32_eq)

private def box30597_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram24_run32 0 0 1 10 (140427607230234) false).map Grid.toRows)
private def box30597_15_gram24_left : Option (Grid 12) := box30597_15_gram24_leftRows.map Grid.ofRows
private theorem box30597_15_gram24_left_eq : splitChild? row30597Orientation.signs box30597_15_gram24_run32 0 0 1 10 (140427607230234) false = box30597_15_gram24_left := by decide +kernel

private def box30597_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram24_run32 0 0 1 10 (140427607230234) true).map Grid.toRows)
private def box30597_15_gram24_right : Option (Grid 12) := box30597_15_gram24_rightRows.map Grid.ofRows
private theorem box30597_15_gram24_right_eq : splitChild? row30597Orientation.signs box30597_15_gram24_run32 0 0 1 10 (140427607230234) true = box30597_15_gram24_right := by decide +kernel

private def box30597_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram24_left.bind (run row30597Orientation.signs 30 0xa0b6b093b3619031316091b763b1b761b361b160b0939043b361b061637043b97354b36163705370a6757354b4a2b1a2a471a751a251a051a6215370))).map Grid.toRows)
private def box30597_15_gram25_run0 : Option (Grid 12) := box30597_15_gram25_run0Rows.map Grid.ofRows
private theorem box30597_15_gram25_run0_eq : (box30597_15_gram24_left.bind (run row30597Orientation.signs 30 0xa0b6b093b3619031316091b763b1b761b361b160b0939043b361b061637043b97354b36163705370a6757354b4a2b1a2a471a751a251a051a6215370)) = box30597_15_gram25_run0 := by decide +kernel

private theorem box30597_15_gram25_run : box30597_15_gram24_left.bind (run row30597Orientation.signs 30 0xa0b6b093b3619031316091b763b1b761b361b160b0939043b361b061637043b97354b36163705370a6757354b4a2b1a2a471a751a251a051a6215370) = box30597_15_gram25_run0 :=
  box30597_15_gram25_run0_eq

def box30597_15_gram25 : Tree 12 := .close 30 0xa0b6b093b3619031316091b763b1b761b361b160b0939043b361b061637043b97354b36163705370a6757354b4a2b1a2a471a751a251a051a6215370
private theorem box30597_15_gram25_checked : box30597_15_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram25_run (by decide +kernel)

private def box30597_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram24_right.bind (run row30597Orientation.signs 4 0xb1a2b361a2516370))).map Grid.toRows)
private def box30597_15_gram26_run0 : Option (Grid 12) := box30597_15_gram26_run0Rows.map Grid.ofRows
private theorem box30597_15_gram26_run0_eq : (box30597_15_gram24_right.bind (run row30597Orientation.signs 4 0xb1a2b361a2516370)) = box30597_15_gram26_run0 := by decide +kernel

private theorem box30597_15_gram26_run : box30597_15_gram24_right.bind (run row30597Orientation.signs 4 0xb1a2b361a2516370) = box30597_15_gram26_run0 :=
  box30597_15_gram26_run0_eq

private def box30597_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram26_run0 0 0 1 2 (133674102369104) false).map Grid.toRows)
private def box30597_15_gram26_left : Option (Grid 12) := box30597_15_gram26_leftRows.map Grid.ofRows
private theorem box30597_15_gram26_left_eq : splitChild? row30597Orientation.signs box30597_15_gram26_run0 0 0 1 2 (133674102369104) false = box30597_15_gram26_left := by decide +kernel

private def box30597_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram26_run0 0 0 1 2 (133674102369104) true).map Grid.toRows)
private def box30597_15_gram26_right : Option (Grid 12) := box30597_15_gram26_rightRows.map Grid.ofRows
private theorem box30597_15_gram26_right_eq : splitChild? row30597Orientation.signs box30597_15_gram26_run0 0 0 1 2 (133674102369104) true = box30597_15_gram26_right := by decide +kernel

private def box30597_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram26_left.bind (run row30597Orientation.signs 22 0x40b990b797b4b0939043b4a2a4714071b761b361b261b061a75143b9b4a2b1a2715261527052b261a2515021))).map Grid.toRows)
private def box30597_15_gram27_run0 : Option (Grid 12) := box30597_15_gram27_run0Rows.map Grid.ofRows
private theorem box30597_15_gram27_run0_eq : (box30597_15_gram26_left.bind (run row30597Orientation.signs 22 0x40b990b797b4b0939043b4a2a4714071b761b361b261b061a75143b9b4a2b1a2715261527052b261a2515021)) = box30597_15_gram27_run0 := by decide +kernel

private theorem box30597_15_gram27_run : box30597_15_gram26_left.bind (run row30597Orientation.signs 22 0x40b990b797b4b0939043b4a2a4714071b761b361b261b061a75143b9b4a2b1a2715261527052b261a2515021) = box30597_15_gram27_run0 :=
  box30597_15_gram27_run0_eq

def box30597_15_gram27 : Tree 12 := .close 22 0x40b990b797b4b0939043b4a2a4714071b761b361b261b061a75143b9b4a2b1a2715261527052b261a2515021
private theorem box30597_15_gram27_checked : box30597_15_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram27_run (by decide +kernel)

private def box30597_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram26_right.bind (run row30597Orientation.signs 28 0x714040b990b79764b0939043b4a2a47164714071b761b361b261b061a751637043b9b4a2b1a27152615270526052b361b261a25150213120))).map Grid.toRows)
private def box30597_15_gram28_run0 : Option (Grid 12) := box30597_15_gram28_run0Rows.map Grid.ofRows
private theorem box30597_15_gram28_run0_eq : (box30597_15_gram26_right.bind (run row30597Orientation.signs 28 0x714040b990b79764b0939043b4a2a47164714071b761b361b261b061a751637043b9b4a2b1a27152615270526052b361b261a25150213120)) = box30597_15_gram28_run0 := by decide +kernel

private theorem box30597_15_gram28_run : box30597_15_gram26_right.bind (run row30597Orientation.signs 28 0x714040b990b79764b0939043b4a2a47164714071b761b361b261b061a751637043b9b4a2b1a27152615270526052b361b261a25150213120) = box30597_15_gram28_run0 :=
  box30597_15_gram28_run0_eq

def box30597_15_gram28 : Tree 12 := .close 28 0x714040b990b79764b0939043b4a2a47164714071b761b361b261b061a751637043b9b4a2b1a27152615270526052b361b261a25150213120
private theorem box30597_15_gram28_checked : box30597_15_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram28_run (by decide +kernel)

def box30597_15_gram26 : Tree 12 := .split 4 0xb1a2b361a2516370 1 2 (133674102369104) box30597_15_gram27 box30597_15_gram28
private theorem box30597_15_gram26_checked : box30597_15_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram26_run box30597_15_gram26_left_eq box30597_15_gram26_right_eq box30597_15_gram27_checked box30597_15_gram28_checked

def box30597_15_gram24 : Tree 12 := .split 37 0x73545370735463215370735463716350534043b997647354b4a2a4714071a451b3215370312040766475427573545471a751537032707320b1a27152615270526052a251502153203210 1 10 (140427607230234) box30597_15_gram25 box30597_15_gram26
private theorem box30597_15_gram24_checked : box30597_15_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram24_run box30597_15_gram24_left_eq box30597_15_gram24_right_eq box30597_15_gram25_checked box30597_15_gram26_checked

def box30597_15_gram22 : Tree 12 := .split 0 0x0 1 2 (127187433879248) box30597_15_gram23 box30597_15_gram24
private theorem box30597_15_gram22_checked : box30597_15_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram22_run box30597_15_gram22_left_eq box30597_15_gram22_right_eq box30597_15_gram23_checked box30597_15_gram24_checked

def box30597_15_gram18 : Tree 12 := .split 6 0x645254713270715270525021 1 10 (132730801628100) box30597_15_gram19 box30597_15_gram22
private theorem box30597_15_gram18_checked : box30597_15_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram18_run box30597_15_gram18_left_eq box30597_15_gram18_right_eq box30597_15_gram19_checked box30597_15_gram22_checked

private def box30597_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram17_right.bind (run row30597Orientation.signs 1 0x3120))).map Grid.toRows)
private def box30597_15_gram29_run0 : Option (Grid 12) := box30597_15_gram29_run0Rows.map Grid.ofRows
private theorem box30597_15_gram29_run0_eq : (box30597_15_gram17_right.bind (run row30597Orientation.signs 1 0x3120)) = box30597_15_gram29_run0 := by decide +kernel

private theorem box30597_15_gram29_run : box30597_15_gram17_right.bind (run row30597Orientation.signs 1 0x3120) = box30597_15_gram29_run0 :=
  box30597_15_gram29_run0_eq

private def box30597_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram29_run0 0 0 1 10 (132730801628100) false).map Grid.toRows)
private def box30597_15_gram29_left : Option (Grid 12) := box30597_15_gram29_leftRows.map Grid.ofRows
private theorem box30597_15_gram29_left_eq : splitChild? row30597Orientation.signs box30597_15_gram29_run0 0 0 1 10 (132730801628100) false = box30597_15_gram29_left := by decide +kernel

private def box30597_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram29_run0 0 0 1 10 (132730801628100) true).map Grid.toRows)
private def box30597_15_gram29_right : Option (Grid 12) := box30597_15_gram29_rightRows.map Grid.ofRows
private theorem box30597_15_gram29_right_eq : splitChild? row30597Orientation.signs box30597_15_gram29_run0 0 0 1 10 (132730801628100) true = box30597_15_gram29_right := by decide +kernel

private def box30597_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram29_left.bind (run row30597Orientation.signs 1 0xa621))).map Grid.toRows)
private def box30597_15_gram30_run0 : Option (Grid 12) := box30597_15_gram30_run0Rows.map Grid.ofRows
private theorem box30597_15_gram30_run0_eq : (box30597_15_gram29_left.bind (run row30597Orientation.signs 1 0xa621)) = box30597_15_gram30_run0 := by decide +kernel

private theorem box30597_15_gram30_run : box30597_15_gram29_left.bind (run row30597Orientation.signs 1 0xa621) = box30597_15_gram30_run0 :=
  box30597_15_gram30_run0_eq

private def box30597_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram30_run0 0 0 1 2 (153134107838674) false).map Grid.toRows)
private def box30597_15_gram30_left : Option (Grid 12) := box30597_15_gram30_leftRows.map Grid.ofRows
private theorem box30597_15_gram30_left_eq : splitChild? row30597Orientation.signs box30597_15_gram30_run0 0 0 1 2 (153134107838674) false = box30597_15_gram30_left := by decide +kernel

private def box30597_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram30_run0 0 0 1 2 (153134107838674) true).map Grid.toRows)
private def box30597_15_gram30_right : Option (Grid 12) := box30597_15_gram30_rightRows.map Grid.ofRows
private theorem box30597_15_gram30_right_eq : splitChild? row30597Orientation.signs box30597_15_gram30_run0 0 0 1 2 (153134107838674) true = box30597_15_gram30_right := by decide +kernel

private def box30597_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram30_left.bind (run row30597Orientation.signs 18 0x6371635153707354a4515370312064757354645254715370327053107152615270525021))).map Grid.toRows)
private def box30597_15_gram31_run0 : Option (Grid 12) := box30597_15_gram31_run0Rows.map Grid.ofRows
private theorem box30597_15_gram31_run0_eq : (box30597_15_gram30_left.bind (run row30597Orientation.signs 18 0x6371635153707354a4515370312064757354645254715370327053107152615270525021)) = box30597_15_gram31_run0 := by decide +kernel

private theorem box30597_15_gram31_run : box30597_15_gram30_left.bind (run row30597Orientation.signs 18 0x6371635153707354a4515370312064757354645254715370327053107152615270525021) = box30597_15_gram31_run0 :=
  box30597_15_gram31_run0_eq

private def box30597_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram31_run0 0 0 1 10 (125033996025966) false).map Grid.toRows)
private def box30597_15_gram31_left : Option (Grid 12) := box30597_15_gram31_leftRows.map Grid.ofRows
private theorem box30597_15_gram31_left_eq : splitChild? row30597Orientation.signs box30597_15_gram31_run0 0 0 1 10 (125033996025966) false = box30597_15_gram31_left := by decide +kernel

private def box30597_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram31_run0 0 0 1 10 (125033996025966) true).map Grid.toRows)
private def box30597_15_gram31_right : Option (Grid 12) := box30597_15_gram31_rightRows.map Grid.ofRows
private theorem box30597_15_gram31_right_eq : splitChild? row30597Orientation.signs box30597_15_gram31_run0 0 0 1 10 (125033996025966) true = box30597_15_gram31_right := by decide +kernel

private def box30597_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram31_left.bind (run row30597Orientation.signs 7 0x7354537073545370735453707354))).map Grid.toRows)
private def box30597_15_gram32_run0 : Option (Grid 12) := box30597_15_gram32_run0Rows.map Grid.ofRows
private theorem box30597_15_gram32_run0_eq : (box30597_15_gram31_left.bind (run row30597Orientation.signs 7 0x7354537073545370735453707354)) = box30597_15_gram32_run0 := by decide +kernel

private theorem box30597_15_gram32_run : box30597_15_gram31_left.bind (run row30597Orientation.signs 7 0x7354537073545370735453707354) = box30597_15_gram32_run0 :=
  box30597_15_gram32_run0_eq

private def box30597_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram32_run0 0 0 1 2 (146647439348817) false).map Grid.toRows)
private def box30597_15_gram32_left : Option (Grid 12) := box30597_15_gram32_leftRows.map Grid.ofRows
private theorem box30597_15_gram32_left_eq : splitChild? row30597Orientation.signs box30597_15_gram32_run0 0 0 1 2 (146647439348817) false = box30597_15_gram32_left := by decide +kernel

private def box30597_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram32_run0 0 0 1 2 (146647439348817) true).map Grid.toRows)
private def box30597_15_gram32_right : Option (Grid 12) := box30597_15_gram32_rightRows.map Grid.ofRows
private theorem box30597_15_gram32_right_eq : splitChild? row30597Orientation.signs box30597_15_gram32_run0 0 0 1 2 (146647439348817) true = box30597_15_gram32_right := by decide +kernel

private def box30597_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram32_left.bind (run row30597Orientation.signs 26 0xb093b361b06190316370316091b797647354b1a263b164715471b761b361b261637053703170b1a27152615270526052a2515021))).map Grid.toRows)
private def box30597_15_gram33_run0 : Option (Grid 12) := box30597_15_gram33_run0Rows.map Grid.ofRows
private theorem box30597_15_gram33_run0_eq : (box30597_15_gram32_left.bind (run row30597Orientation.signs 26 0xb093b361b06190316370316091b797647354b1a263b164715471b761b361b261637053703170b1a27152615270526052a2515021)) = box30597_15_gram33_run0 := by decide +kernel

private theorem box30597_15_gram33_run : box30597_15_gram32_left.bind (run row30597Orientation.signs 26 0xb093b361b06190316370316091b797647354b1a263b164715471b761b361b261637053703170b1a27152615270526052a2515021) = box30597_15_gram33_run0 :=
  box30597_15_gram33_run0_eq

def box30597_15_gram33 : Tree 12 := .close 26 0xb093b361b06190316370316091b797647354b1a263b164715471b761b361b261637053703170b1a27152615270526052a2515021
private theorem box30597_15_gram33_checked : box30597_15_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram33_run (by decide +kernel)

private def box30597_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram32_right.bind (run row30597Orientation.signs 22 0xb093b371b0619031316091b79764735463b16471b371b761637053703170b1a27152615270526052a2515021))).map Grid.toRows)
private def box30597_15_gram34_run0 : Option (Grid 12) := box30597_15_gram34_run0Rows.map Grid.ofRows
private theorem box30597_15_gram34_run0_eq : (box30597_15_gram32_right.bind (run row30597Orientation.signs 22 0xb093b371b0619031316091b79764735463b16471b371b761637053703170b1a27152615270526052a2515021)) = box30597_15_gram34_run0 := by decide +kernel

private theorem box30597_15_gram34_run : box30597_15_gram32_right.bind (run row30597Orientation.signs 22 0xb093b371b0619031316091b79764735463b16471b371b761637053703170b1a27152615270526052a2515021) = box30597_15_gram34_run0 :=
  box30597_15_gram34_run0_eq

def box30597_15_gram34 : Tree 12 := .close 22 0xb093b371b0619031316091b79764735463b16471b371b761637053703170b1a27152615270526052a2515021
private theorem box30597_15_gram34_checked : box30597_15_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram34_run (by decide +kernel)

def box30597_15_gram32 : Tree 12 := .split 7 0x7354537073545370735453707354 1 2 (146647439348817) box30597_15_gram33 box30597_15_gram34
private theorem box30597_15_gram32_checked : box30597_15_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram32_run box30597_15_gram32_left_eq box30597_15_gram32_right_eq box30597_15_gram33_checked box30597_15_gram34_checked

private def box30597_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram31_right.bind (run row30597Orientation.signs 18 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a370b761b1a2a471a751a251a051))).map Grid.toRows)
private def box30597_15_gram35_run0 : Option (Grid 12) := box30597_15_gram35_run0Rows.map Grid.ofRows
private theorem box30597_15_gram35_run0_eq : (box30597_15_gram31_right.bind (run row30597Orientation.signs 18 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a370b761b1a2a471a751a251a051)) = box30597_15_gram35_run0 := by decide +kernel

private theorem box30597_15_gram35_run : box30597_15_gram31_right.bind (run row30597Orientation.signs 18 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a370b761b1a2a471a751a251a051) = box30597_15_gram35_run0 :=
  box30597_15_gram35_run0_eq

private def box30597_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram35_run0 0 0 1 2 (146647439348817) false).map Grid.toRows)
private def box30597_15_gram35_left : Option (Grid 12) := box30597_15_gram35_leftRows.map Grid.ofRows
private theorem box30597_15_gram35_left_eq : splitChild? row30597Orientation.signs box30597_15_gram35_run0 0 0 1 2 (146647439348817) false = box30597_15_gram35_left := by decide +kernel

private def box30597_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram35_run0 0 0 1 2 (146647439348817) true).map Grid.toRows)
private def box30597_15_gram35_right : Option (Grid 12) := box30597_15_gram35_rightRows.map Grid.ofRows
private theorem box30597_15_gram35_right_eq : splitChild? row30597Orientation.signs box30597_15_gram35_run0 0 0 1 2 (146647439348817) true = box30597_15_gram35_right := by decide +kernel

private def box30597_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram35_left.bind (run row30597Orientation.signs 23 0xb093b361b06190316370316091b79764735463b164715471b371637053703170b1a27152615270526052a2515021))).map Grid.toRows)
private def box30597_15_gram36_run0 : Option (Grid 12) := box30597_15_gram36_run0Rows.map Grid.ofRows
private theorem box30597_15_gram36_run0_eq : (box30597_15_gram35_left.bind (run row30597Orientation.signs 23 0xb093b361b06190316370316091b79764735463b164715471b371637053703170b1a27152615270526052a2515021)) = box30597_15_gram36_run0 := by decide +kernel

private theorem box30597_15_gram36_run : box30597_15_gram35_left.bind (run row30597Orientation.signs 23 0xb093b361b06190316370316091b79764735463b164715471b371637053703170b1a27152615270526052a2515021) = box30597_15_gram36_run0 :=
  box30597_15_gram36_run0_eq

def box30597_15_gram36 : Tree 12 := .close 23 0xb093b361b06190316370316091b79764735463b164715471b371637053703170b1a27152615270526052a2515021
private theorem box30597_15_gram36_checked : box30597_15_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram36_run (by decide +kernel)

private def box30597_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram35_right.bind (run row30597Orientation.signs 32 0x706363b1b160316073a8b0939043b1a263b1b3714071b761b261b061a751a3706370317043b973a8b4a2b1a2715261527052605242a1b371a251a05140515021a3703170))).map Grid.toRows)
private def box30597_15_gram37_run0 : Option (Grid 12) := box30597_15_gram37_run0Rows.map Grid.ofRows
private theorem box30597_15_gram37_run0_eq : (box30597_15_gram35_right.bind (run row30597Orientation.signs 32 0x706363b1b160316073a8b0939043b1a263b1b3714071b761b261b061a751a3706370317043b973a8b4a2b1a2715261527052605242a1b371a251a05140515021a3703170)) = box30597_15_gram37_run0 := by decide +kernel

private def box30597_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram37_run0.bind (run row30597Orientation.signs 2 0x706363b1))).map Grid.toRows)
private def box30597_15_gram37_run32 : Option (Grid 12) := box30597_15_gram37_run32Rows.map Grid.ofRows
private theorem box30597_15_gram37_run32_eq : (box30597_15_gram37_run0.bind (run row30597Orientation.signs 2 0x706363b1)) = box30597_15_gram37_run32 := by decide +kernel

private theorem box30597_15_gram37_run : box30597_15_gram35_right.bind (run row30597Orientation.signs 34 0x706363b1b160316073a8b0939043b1a263b1b3714071b761b261b061a751a3706370317043b973a8b4a2b1a2715261527052605242a1b371a251a05140515021a3703170) = box30597_15_gram37_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0x706363b1b160316073a8b0939043b1a263b1b3714071b761b261b061a751a3706370317043b973a8b4a2b1a2715261527052605242a1b371a251a05140515021a3703170 box30597_15_gram37_run0_eq (box30597_15_gram37_run32_eq)

def box30597_15_gram37 : Tree 12 := .close 34 0x706363b1b160316073a8b0939043b1a263b1b3714071b761b261b061a751a3706370317043b973a8b4a2b1a2715261527052605242a1b371a251a05140515021a3703170
private theorem box30597_15_gram37_checked : box30597_15_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram37_run (by decide +kernel)

def box30597_15_gram35 : Tree 12 := .split 18 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a370b761b1a2a471a751a251a051 1 2 (146647439348817) box30597_15_gram36 box30597_15_gram37
private theorem box30597_15_gram35_checked : box30597_15_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram35_run box30597_15_gram35_left_eq box30597_15_gram35_right_eq box30597_15_gram36_checked box30597_15_gram37_checked

def box30597_15_gram31 : Tree 12 := .split 18 0x6371635153707354a4515370312064757354645254715370327053107152615270525021 1 10 (125033996025966) box30597_15_gram32 box30597_15_gram35
private theorem box30597_15_gram31_checked : box30597_15_gram31.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram31_run box30597_15_gram31_left_eq box30597_15_gram31_right_eq box30597_15_gram32_checked box30597_15_gram35_checked

private def box30597_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram30_right.bind (run row30597Orientation.signs 23 0x73a86351a3705370317073a88175a37085a7a675735454716371a061a751537053107152615270526052a0515021))).map Grid.toRows)
private def box30597_15_gram38_run0 : Option (Grid 12) := box30597_15_gram38_run0Rows.map Grid.ofRows
private theorem box30597_15_gram38_run0_eq : (box30597_15_gram30_right.bind (run row30597Orientation.signs 23 0x73a86351a3705370317073a88175a37085a7a675735454716371a061a751537053107152615270526052a0515021)) = box30597_15_gram38_run0 := by decide +kernel

private theorem box30597_15_gram38_run : box30597_15_gram30_right.bind (run row30597Orientation.signs 23 0x73a86351a3705370317073a88175a37085a7a675735454716371a061a751537053107152615270526052a0515021) = box30597_15_gram38_run0 :=
  box30597_15_gram38_run0_eq

private def box30597_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram38_run0 0 0 1 10 (125033996025966) false).map Grid.toRows)
private def box30597_15_gram38_left : Option (Grid 12) := box30597_15_gram38_leftRows.map Grid.ofRows
private theorem box30597_15_gram38_left_eq : splitChild? row30597Orientation.signs box30597_15_gram38_run0 0 0 1 10 (125033996025966) false = box30597_15_gram38_left := by decide +kernel

private def box30597_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram38_run0 0 0 1 10 (125033996025966) true).map Grid.toRows)
private def box30597_15_gram38_right : Option (Grid 12) := box30597_15_gram38_rightRows.map Grid.ofRows
private theorem box30597_15_gram38_right_eq : splitChild? row30597Orientation.signs box30597_15_gram38_run0 0 0 1 10 (125033996025966) true = box30597_15_gram38_right := by decide +kernel

private def box30597_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram38_left.bind (run row30597Orientation.signs 22 0xb076b0939043b37143717361b7314031316073a863b1b371b761a3706370317073a8b1a2a061a751a251a370))).map Grid.toRows)
private def box30597_15_gram39_run0 : Option (Grid 12) := box30597_15_gram39_run0Rows.map Grid.ofRows
private theorem box30597_15_gram39_run0_eq : (box30597_15_gram38_left.bind (run row30597Orientation.signs 22 0xb076b0939043b37143717361b7314031316073a863b1b371b761a3706370317073a8b1a2a061a751a251a370)) = box30597_15_gram39_run0 := by decide +kernel

private theorem box30597_15_gram39_run : box30597_15_gram38_left.bind (run row30597Orientation.signs 22 0xb076b0939043b37143717361b7314031316073a863b1b371b761a3706370317073a8b1a2a061a751a251a370) = box30597_15_gram39_run0 :=
  box30597_15_gram39_run0_eq

def box30597_15_gram39 : Tree 12 := .close 22 0xb076b0939043b37143717361b7314031316073a863b1b371b761a3706370317073a8b1a2a061a751a251a370
private theorem box30597_15_gram39_checked : box30597_15_gram39.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram39_run (by decide +kernel)

private def box30597_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram38_right.bind (run row30597Orientation.signs 11 0xa0b6b083b871b371b761b061806181a7b1a2a751a251))).map Grid.toRows)
private def box30597_15_gram40_run0 : Option (Grid 12) := box30597_15_gram40_run0Rows.map Grid.ofRows
private theorem box30597_15_gram40_run0_eq : (box30597_15_gram38_right.bind (run row30597Orientation.signs 11 0xa0b6b083b871b371b761b061806181a7b1a2a751a251)) = box30597_15_gram40_run0 := by decide +kernel

private theorem box30597_15_gram40_run : box30597_15_gram38_right.bind (run row30597Orientation.signs 11 0xa0b6b083b871b371b761b061806181a7b1a2a751a251) = box30597_15_gram40_run0 :=
  box30597_15_gram40_run0_eq

def box30597_15_gram40 : Tree 12 := .close 11 0xa0b6b083b871b371b761b061806181a7b1a2a751a251
private theorem box30597_15_gram40_checked : box30597_15_gram40.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram40_run (by decide +kernel)

def box30597_15_gram38 : Tree 12 := .split 23 0x73a86351a3705370317073a88175a37085a7a675735454716371a061a751537053107152615270526052a0515021 1 10 (125033996025966) box30597_15_gram39 box30597_15_gram40
private theorem box30597_15_gram38_checked : box30597_15_gram38.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram38_run box30597_15_gram38_left_eq box30597_15_gram38_right_eq box30597_15_gram39_checked box30597_15_gram40_checked

def box30597_15_gram30 : Tree 12 := .split 1 0xa621 1 2 (153134107838674) box30597_15_gram31 box30597_15_gram38
private theorem box30597_15_gram30_checked : box30597_15_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram30_run box30597_15_gram30_left_eq box30597_15_gram30_right_eq box30597_15_gram31_checked box30597_15_gram38_checked

private theorem box30597_15_gram41_run : box30597_15_gram29_right.bind (run row30597Orientation.signs 0 0x0) = box30597_15_gram29_right :=
  run_from_zero row30597Orientation.signs 0 box30597_15_gram29_right

private def box30597_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram29_right 0 0 1 2 (153134107838674) false).map Grid.toRows)
private def box30597_15_gram41_left : Option (Grid 12) := box30597_15_gram41_leftRows.map Grid.ofRows
private theorem box30597_15_gram41_left_eq : splitChild? row30597Orientation.signs box30597_15_gram29_right 0 0 1 2 (153134107838674) false = box30597_15_gram41_left := by decide +kernel

private def box30597_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram29_right 0 0 1 2 (153134107838674) true).map Grid.toRows)
private def box30597_15_gram41_right : Option (Grid 12) := box30597_15_gram41_rightRows.map Grid.ofRows
private theorem box30597_15_gram41_right_eq : splitChild? row30597Orientation.signs box30597_15_gram29_right 0 0 1 2 (153134107838674) true = box30597_15_gram41_right := by decide +kernel

private def box30597_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram41_left.bind (run row30597Orientation.signs 22 0x73a8a37073a8a37063716351537073a8a370312073545471a7515370327053107152615270526052a0515021))).map Grid.toRows)
private def box30597_15_gram42_run0 : Option (Grid 12) := box30597_15_gram42_run0Rows.map Grid.ofRows
private theorem box30597_15_gram42_run0_eq : (box30597_15_gram41_left.bind (run row30597Orientation.signs 22 0x73a8a37073a8a37063716351537073a8a370312073545471a7515370327053107152615270526052a0515021)) = box30597_15_gram42_run0 := by decide +kernel

private theorem box30597_15_gram42_run : box30597_15_gram41_left.bind (run row30597Orientation.signs 22 0x73a8a37073a8a37063716351537073a8a370312073545471a7515370327053107152615270526052a0515021) = box30597_15_gram42_run0 :=
  box30597_15_gram42_run0_eq

private def box30597_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram42_run0 0 0 1 10 (140427607230234) false).map Grid.toRows)
private def box30597_15_gram42_left : Option (Grid 12) := box30597_15_gram42_leftRows.map Grid.ofRows
private theorem box30597_15_gram42_left_eq : splitChild? row30597Orientation.signs box30597_15_gram42_run0 0 0 1 10 (140427607230234) false = box30597_15_gram42_left := by decide +kernel

private def box30597_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram42_run0 0 0 1 10 (140427607230234) true).map Grid.toRows)
private def box30597_15_gram42_right : Option (Grid 12) := box30597_15_gram42_rightRows.map Grid.ofRows
private theorem box30597_15_gram42_right_eq : splitChild? row30597Orientation.signs box30597_15_gram42_run0 0 0 1 10 (140427607230234) true = box30597_15_gram42_right := by decide +kernel

private def box30597_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram42_left.bind (run row30597Orientation.signs 32 0xb093b371b761b0619031b160316073a891b3b093904363b1b371a371437173614031316073a863b1b371b761b061a3706370317073a861a5a675b1a2a751a251a051a370))).map Grid.toRows)
private def box30597_15_gram43_run0 : Option (Grid 12) := box30597_15_gram43_run0Rows.map Grid.ofRows
private theorem box30597_15_gram43_run0_eq : (box30597_15_gram42_left.bind (run row30597Orientation.signs 32 0xb093b371b761b0619031b160316073a891b3b093904363b1b371a371437173614031316073a863b1b371b761b061a3706370317073a861a5a675b1a2a751a251a051a370)) = box30597_15_gram43_run0 := by decide +kernel

private def box30597_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram43_run0.bind (run row30597Orientation.signs 2 0xb093b371))).map Grid.toRows)
private def box30597_15_gram43_run32 : Option (Grid 12) := box30597_15_gram43_run32Rows.map Grid.ofRows
private theorem box30597_15_gram43_run32_eq : (box30597_15_gram43_run0.bind (run row30597Orientation.signs 2 0xb093b371)) = box30597_15_gram43_run32 := by decide +kernel

private theorem box30597_15_gram43_run : box30597_15_gram42_left.bind (run row30597Orientation.signs 34 0xb093b371b761b0619031b160316073a891b3b093904363b1b371a371437173614031316073a863b1b371b761b061a3706370317073a861a5a675b1a2a751a251a051a370) = box30597_15_gram43_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0xb093b371b761b0619031b160316073a891b3b093904363b1b371a371437173614031316073a863b1b371b761b061a3706370317073a861a5a675b1a2a751a251a051a370 box30597_15_gram43_run0_eq (box30597_15_gram43_run32_eq)

def box30597_15_gram43 : Tree 12 := .close 34 0xb093b371b761b0619031b160316073a891b3b093904363b1b371a371437173614031316073a863b1b371b761b061a3706370317073a861a5a675b1a2a751a251a051a370
private theorem box30597_15_gram43_checked : box30597_15_gram43.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram43_run (by decide +kernel)

private def box30597_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram42_right.bind (run row30597Orientation.signs 32 0x63b16370b160316073a870a8b076b0938063904363b1b371a371637143717361b7314031316073a863b1b371b761a3706370317073a861a5a675b1a2a751a251a051a370))).map Grid.toRows)
private def box30597_15_gram44_run0 : Option (Grid 12) := box30597_15_gram44_run0Rows.map Grid.ofRows
private theorem box30597_15_gram44_run0_eq : (box30597_15_gram42_right.bind (run row30597Orientation.signs 32 0x63b16370b160316073a870a8b076b0938063904363b1b371a371637143717361b7314031316073a863b1b371b761a3706370317073a861a5a675b1a2a751a251a051a370)) = box30597_15_gram44_run0 := by decide +kernel

private def box30597_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram44_run0.bind (run row30597Orientation.signs 2 0x63b16370))).map Grid.toRows)
private def box30597_15_gram44_run32 : Option (Grid 12) := box30597_15_gram44_run32Rows.map Grid.ofRows
private theorem box30597_15_gram44_run32_eq : (box30597_15_gram44_run0.bind (run row30597Orientation.signs 2 0x63b16370)) = box30597_15_gram44_run32 := by decide +kernel

private theorem box30597_15_gram44_run : box30597_15_gram42_right.bind (run row30597Orientation.signs 34 0x63b16370b160316073a870a8b076b0938063904363b1b371a371637143717361b7314031316073a863b1b371b761a3706370317073a861a5a675b1a2a751a251a051a370) = box30597_15_gram44_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0x63b16370b160316073a870a8b076b0938063904363b1b371a371637143717361b7314031316073a863b1b371b761a3706370317073a861a5a675b1a2a751a251a051a370 box30597_15_gram44_run0_eq (box30597_15_gram44_run32_eq)

def box30597_15_gram44 : Tree 12 := .close 34 0x63b16370b160316073a870a8b076b0938063904363b1b371a371637143717361b7314031316073a863b1b371b761a3706370317073a861a5a675b1a2a751a251a051a370
private theorem box30597_15_gram44_checked : box30597_15_gram44.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram44_run (by decide +kernel)

def box30597_15_gram42 : Tree 12 := .split 22 0x73a8a37073a8a37063716351537073a8a370312073545471a7515370327053107152615270526052a0515021 1 10 (140427607230234) box30597_15_gram43 box30597_15_gram44
private theorem box30597_15_gram42_checked : box30597_15_gram42.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram42_run box30597_15_gram42_left_eq box30597_15_gram42_right_eq box30597_15_gram43_checked box30597_15_gram44_checked

private def box30597_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram41_right.bind (run row30597Orientation.signs 32 0xb07373b1b761b0613170b16073a8b083b871b371b8618061a370317073a881a78175a37085a773545471b761b061a061a751537053106175b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_15_gram45_run0 : Option (Grid 12) := box30597_15_gram45_run0Rows.map Grid.ofRows
private theorem box30597_15_gram45_run0_eq : (box30597_15_gram41_right.bind (run row30597Orientation.signs 32 0xb07373b1b761b0613170b16073a8b083b871b371b8618061a370317073a881a78175a37085a773545471b761b061a061a751537053106175b1a27152615270526052a251a0515021)) = box30597_15_gram45_run0 := by decide +kernel

private def box30597_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram45_run0.bind (run row30597Orientation.signs 4 0xb07373b1b761b061))).map Grid.toRows)
private def box30597_15_gram45_run32 : Option (Grid 12) := box30597_15_gram45_run32Rows.map Grid.ofRows
private theorem box30597_15_gram45_run32_eq : (box30597_15_gram45_run0.bind (run row30597Orientation.signs 4 0xb07373b1b761b061)) = box30597_15_gram45_run32 := by decide +kernel

private theorem box30597_15_gram45_run : box30597_15_gram41_right.bind (run row30597Orientation.signs 36 0xb07373b1b761b0613170b16073a8b083b871b371b8618061a370317073a881a78175a37085a773545471b761b061a061a751537053106175b1a27152615270526052a251a0515021) = box30597_15_gram45_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xb07373b1b761b0613170b16073a8b083b871b371b8618061a370317073a881a78175a37085a773545471b761b061a061a751537053106175b1a27152615270526052a251a0515021 box30597_15_gram45_run0_eq (box30597_15_gram45_run32_eq)

def box30597_15_gram45 : Tree 12 := .close 36 0xb07373b1b761b0613170b16073a8b083b871b371b8618061a370317073a881a78175a37085a773545471b761b061a061a751537053106175b1a27152615270526052a251a0515021
private theorem box30597_15_gram45_checked : box30597_15_gram45.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram45_run (by decide +kernel)

def box30597_15_gram41 : Tree 12 := .split 0 0x0 1 2 (153134107838674) box30597_15_gram42 box30597_15_gram45
private theorem box30597_15_gram41_checked : box30597_15_gram41.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram41_run box30597_15_gram41_left_eq box30597_15_gram41_right_eq box30597_15_gram42_checked box30597_15_gram45_checked

def box30597_15_gram29 : Tree 12 := .split 1 0x3120 1 10 (132730801628100) box30597_15_gram30 box30597_15_gram41
private theorem box30597_15_gram29_checked : box30597_15_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram29_run box30597_15_gram29_left_eq box30597_15_gram29_right_eq box30597_15_gram30_checked box30597_15_gram41_checked

def box30597_15_gram17 : Tree 12 := .split 0 0x0 1 2 (140160770858961) box30597_15_gram18 box30597_15_gram29
theorem box30597_15_gram17_checked : box30597_15_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram17_run box30597_15_gram17_left_eq box30597_15_gram17_right_eq box30597_15_gram18_checked box30597_15_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

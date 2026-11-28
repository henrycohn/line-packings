module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.Bounds

/-! # Gram checks for row 30597 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_12_gram15_run : box30597_12_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_12_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_12_gram3_right

private def box30597_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram3_right 0 0 1 2 (143035946882135) false).map Grid.toRows)
private def box30597_12_gram15_left : Option (Grid 12) := box30597_12_gram15_leftRows.map Grid.ofRows
private theorem box30597_12_gram15_left_eq : splitChild? row30597Orientation.signs box30597_12_gram3_right 0 0 1 2 (143035946882135) false = box30597_12_gram15_left := by decide +kernel

private def box30597_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram3_right 0 0 1 2 (143035946882135) true).map Grid.toRows)
private def box30597_12_gram15_right : Option (Grid 12) := box30597_12_gram15_rightRows.map Grid.ofRows
private theorem box30597_12_gram15_right_eq : splitChild? row30597Orientation.signs box30597_12_gram3_right 0 0 1 2 (143035946882135) true = box30597_12_gram15_right := by decide +kernel

private def box30597_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram15_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021))).map Grid.toRows)
private def box30597_12_gram16_run0 : Option (Grid 12) := box30597_12_gram16_run0Rows.map Grid.ofRows
private theorem box30597_12_gram16_run0_eq : (box30597_12_gram15_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021)) = box30597_12_gram16_run0 := by decide +kernel

private theorem box30597_12_gram16_run : box30597_12_gram15_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021) = box30597_12_gram16_run0 :=
  box30597_12_gram16_run0_eq

private def box30597_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram16_run0 0 0 1 10 (125459186818347) false).map Grid.toRows)
private def box30597_12_gram16_left : Option (Grid 12) := box30597_12_gram16_leftRows.map Grid.ofRows
private theorem box30597_12_gram16_left_eq : splitChild? row30597Orientation.signs box30597_12_gram16_run0 0 0 1 10 (125459186818347) false = box30597_12_gram16_left := by decide +kernel

private def box30597_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram16_run0 0 0 1 10 (125459186818347) true).map Grid.toRows)
private def box30597_12_gram16_right : Option (Grid 12) := box30597_12_gram16_rightRows.map Grid.ofRows
private theorem box30597_12_gram16_right_eq : splitChild? row30597Orientation.signs box30597_12_gram16_run0 0 0 1 10 (125459186818347) true = box30597_12_gram16_right := by decide +kernel

private def box30597_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram16_left.bind (run row30597Orientation.signs 7 0xa265a675a4754275a75171a5a621))).map Grid.toRows)
private def box30597_12_gram17_run0 : Option (Grid 12) := box30597_12_gram17_run0Rows.map Grid.ofRows
private theorem box30597_12_gram17_run0_eq : (box30597_12_gram16_left.bind (run row30597Orientation.signs 7 0xa265a675a4754275a75171a5a621)) = box30597_12_gram17_run0 := by decide +kernel

private theorem box30597_12_gram17_run : box30597_12_gram16_left.bind (run row30597Orientation.signs 7 0xa265a675a4754275a75171a5a621) = box30597_12_gram17_run0 :=
  box30597_12_gram17_run0_eq

private def box30597_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram17_run0 0 0 1 2 (129647017682388) false).map Grid.toRows)
private def box30597_12_gram17_left : Option (Grid 12) := box30597_12_gram17_leftRows.map Grid.ofRows
private theorem box30597_12_gram17_left_eq : splitChild? row30597Orientation.signs box30597_12_gram17_run0 0 0 1 2 (129647017682388) false = box30597_12_gram17_left := by decide +kernel

private def box30597_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram17_run0 0 0 1 2 (129647017682388) true).map Grid.toRows)
private def box30597_12_gram17_right : Option (Grid 12) := box30597_12_gram17_rightRows.map Grid.ofRows
private theorem box30597_12_gram17_right_eq : splitChild? row30597Orientation.signs box30597_12_gram17_run0 0 0 1 2 (129647017682388) true = box30597_12_gram17_right := by decide +kernel

private def box30597_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram17_left.bind (run row30597Orientation.signs 28 0x10747052504140b9b094b4a2b261b061904191b740766475427597b4b4a2b1a2a4715471b761a751a265b1a27152615270526052a6215021))).map Grid.toRows)
private def box30597_12_gram18_run0 : Option (Grid 12) := box30597_12_gram18_run0Rows.map Grid.ofRows
private theorem box30597_12_gram18_run0_eq : (box30597_12_gram17_left.bind (run row30597Orientation.signs 28 0x10747052504140b9b094b4a2b261b061904191b740766475427597b4b4a2b1a2a4715471b761a751a265b1a27152615270526052a6215021)) = box30597_12_gram18_run0 := by decide +kernel

private theorem box30597_12_gram18_run : box30597_12_gram17_left.bind (run row30597Orientation.signs 28 0x10747052504140b9b094b4a2b261b061904191b740766475427597b4b4a2b1a2a4715471b761a751a265b1a27152615270526052a6215021) = box30597_12_gram18_run0 :=
  box30597_12_gram18_run0_eq

def box30597_12_gram18 : Tree 12 := .close 28 0x10747052504140b9b094b4a2b261b061904191b740766475427597b4b4a2b1a2a4715471b761a751a265b1a27152615270526052a6215021
private theorem box30597_12_gram18_checked : box30597_12_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram18_run (by decide +kernel)

private def box30597_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram17_right.bind (run row30597Orientation.signs 32 0x735453707354537073545370735453707354537073546321537073546371b761537063507354b1a25370a26597647354534031204076a6756475437542755471a7515370327073205320715261527052605250213210))).map Grid.toRows)
private def box30597_12_gram19_run0 : Option (Grid 12) := box30597_12_gram19_run0Rows.map Grid.ofRows
private theorem box30597_12_gram19_run0_eq : (box30597_12_gram17_right.bind (run row30597Orientation.signs 32 0x735453707354537073545370735453707354537073546321537073546371b761537063507354b1a25370a26597647354534031204076a6756475437542755471a7515370327073205320715261527052605250213210)) = box30597_12_gram19_run0 := by decide +kernel

private def box30597_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram19_run0.bind (run row30597Orientation.signs 11 0x73545370735453707354537073545370735453707354))).map Grid.toRows)
private def box30597_12_gram19_run32 : Option (Grid 12) := box30597_12_gram19_run32Rows.map Grid.ofRows
private theorem box30597_12_gram19_run32_eq : (box30597_12_gram19_run0.bind (run row30597Orientation.signs 11 0x73545370735453707354537073545370735453707354)) = box30597_12_gram19_run32 := by decide +kernel

private theorem box30597_12_gram19_run : box30597_12_gram17_right.bind (run row30597Orientation.signs 43 0x735453707354537073545370735453707354537073546321537073546371b761537063507354b1a25370a26597647354534031204076a6756475437542755471a7515370327073205320715261527052605250213210) = box30597_12_gram19_run32 :=
  run_from_eq row30597Orientation.signs 32 11 0x735453707354537073545370735453707354537073546321537073546371b761537063507354b1a25370a26597647354534031204076a6756475437542755471a7515370327073205320715261527052605250213210 box30597_12_gram19_run0_eq (box30597_12_gram19_run32_eq)

private def box30597_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram19_run32 0 0 1 10 (117146050507318) false).map Grid.toRows)
private def box30597_12_gram19_left : Option (Grid 12) := box30597_12_gram19_leftRows.map Grid.ofRows
private theorem box30597_12_gram19_left_eq : splitChild? row30597Orientation.signs box30597_12_gram19_run32 0 0 1 10 (117146050507318) false = box30597_12_gram19_left := by decide +kernel

private def box30597_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram19_run32 0 0 1 10 (117146050507318) true).map Grid.toRows)
private def box30597_12_gram19_right : Option (Grid 12) := box30597_12_gram19_rightRows.map Grid.ofRows
private theorem box30597_12_gram19_right_eq : splitChild? row30597Orientation.signs box30597_12_gram19_run32 0 0 1 10 (117146050507318) true = box30597_12_gram19_right := by decide +kernel

private def box30597_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram19_left.bind (run row30597Orientation.signs 25 0xa0b6b093b3619041637063ba91b7b1a2b342a37043b9a26597b47354b342b761537043b9a675b4a2b1a2a471b371a751a051))).map Grid.toRows)
private def box30597_12_gram20_run0 : Option (Grid 12) := box30597_12_gram20_run0Rows.map Grid.ofRows
private theorem box30597_12_gram20_run0_eq : (box30597_12_gram19_left.bind (run row30597Orientation.signs 25 0xa0b6b093b3619041637063ba91b7b1a2b342a37043b9a26597b47354b342b761537043b9a675b4a2b1a2a471b371a751a051)) = box30597_12_gram20_run0 := by decide +kernel

private theorem box30597_12_gram20_run : box30597_12_gram19_left.bind (run row30597Orientation.signs 25 0xa0b6b093b3619041637063ba91b7b1a2b342a37043b9a26597b47354b342b761537043b9a675b4a2b1a2a471b371a751a051) = box30597_12_gram20_run0 :=
  box30597_12_gram20_run0_eq

def box30597_12_gram20 : Tree 12 := .close 25 0xa0b6b093b3619041637063ba91b7b1a2b342a37043b9a26597b47354b342b761537043b9a675b4a2b1a2a471b371a751a051
private theorem box30597_12_gram20_checked : box30597_12_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram20_run (by decide +kernel)

private def box30597_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram19_right.bind (run row30597Orientation.signs 17 0xa0b6b0939043b370b76043b9b093b361b0619041b321637091b7b4a2b1a2a471a051))).map Grid.toRows)
private def box30597_12_gram21_run0 : Option (Grid 12) := box30597_12_gram21_run0Rows.map Grid.ofRows
private theorem box30597_12_gram21_run0_eq : (box30597_12_gram19_right.bind (run row30597Orientation.signs 17 0xa0b6b0939043b370b76043b9b093b361b0619041b321637091b7b4a2b1a2a471a051)) = box30597_12_gram21_run0 := by decide +kernel

private theorem box30597_12_gram21_run : box30597_12_gram19_right.bind (run row30597Orientation.signs 17 0xa0b6b0939043b370b76043b9b093b361b0619041b321637091b7b4a2b1a2a471a051) = box30597_12_gram21_run0 :=
  box30597_12_gram21_run0_eq

def box30597_12_gram21 : Tree 12 := .close 17 0xa0b6b0939043b370b76043b9b093b361b0619041b321637091b7b4a2b1a2a471a051
private theorem box30597_12_gram21_checked : box30597_12_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram21_run (by decide +kernel)

def box30597_12_gram19 : Tree 12 := .split 43 0x735453707354537073545370735453707354537073546321537073546371b761537063507354b1a25370a26597647354534031204076a6756475437542755471a7515370327073205320715261527052605250213210 1 10 (117146050507318) box30597_12_gram20 box30597_12_gram21
private theorem box30597_12_gram19_checked : box30597_12_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram19_run box30597_12_gram19_left_eq box30597_12_gram19_right_eq box30597_12_gram20_checked box30597_12_gram21_checked

def box30597_12_gram17 : Tree 12 := .split 7 0xa265a675a4754275a75171a5a621 1 2 (129647017682388) box30597_12_gram18 box30597_12_gram19
private theorem box30597_12_gram17_checked : box30597_12_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram17_run box30597_12_gram17_left_eq box30597_12_gram17_right_eq box30597_12_gram18_checked box30597_12_gram19_checked

private theorem box30597_12_gram22_run : box30597_12_gram16_right.bind (run row30597Orientation.signs 0 0x0) = box30597_12_gram16_right :=
  run_from_zero row30597Orientation.signs 0 box30597_12_gram16_right

private def box30597_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram16_right 0 0 1 2 (129647017682388) false).map Grid.toRows)
private def box30597_12_gram22_left : Option (Grid 12) := box30597_12_gram22_leftRows.map Grid.ofRows
private theorem box30597_12_gram22_left_eq : splitChild? row30597Orientation.signs box30597_12_gram16_right 0 0 1 2 (129647017682388) false = box30597_12_gram22_left := by decide +kernel

private def box30597_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram16_right 0 0 1 2 (129647017682388) true).map Grid.toRows)
private def box30597_12_gram22_right : Option (Grid 12) := box30597_12_gram22_rightRows.map Grid.ofRows
private theorem box30597_12_gram22_right_eq : splitChild? row30597Orientation.signs box30597_12_gram16_right 0 0 1 2 (129647017682388) true = box30597_12_gram22_right := by decide +kernel

private def box30597_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram22_left.bind (run row30597Orientation.signs 32 0x714040b9b061904140b991b7b093b4a2b1a2b761b261b0619041b32191b79764b1a2b761b2613120407664754275b1a2a4715471a7513270a475a765a2657152615270526052a6215021))).map Grid.toRows)
private def box30597_12_gram23_run0 : Option (Grid 12) := box30597_12_gram23_run0Rows.map Grid.ofRows
private theorem box30597_12_gram23_run0_eq : (box30597_12_gram22_left.bind (run row30597Orientation.signs 32 0x714040b9b061904140b991b7b093b4a2b1a2b761b261b0619041b32191b79764b1a2b761b2613120407664754275b1a2a4715471a7513270a475a765a2657152615270526052a6215021)) = box30597_12_gram23_run0 := by decide +kernel

private def box30597_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram23_run0.bind (run row30597Orientation.signs 5 0x714040b9b061904140b9))).map Grid.toRows)
private def box30597_12_gram23_run32 : Option (Grid 12) := box30597_12_gram23_run32Rows.map Grid.ofRows
private theorem box30597_12_gram23_run32_eq : (box30597_12_gram23_run0.bind (run row30597Orientation.signs 5 0x714040b9b061904140b9)) = box30597_12_gram23_run32 := by decide +kernel

private theorem box30597_12_gram23_run : box30597_12_gram22_left.bind (run row30597Orientation.signs 37 0x714040b9b061904140b991b7b093b4a2b1a2b761b261b0619041b32191b79764b1a2b761b2613120407664754275b1a2a4715471a7513270a475a765a2657152615270526052a6215021) = box30597_12_gram23_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0x714040b9b061904140b991b7b093b4a2b1a2b761b261b0619041b32191b79764b1a2b761b2613120407664754275b1a2a4715471a7513270a475a765a2657152615270526052a6215021 box30597_12_gram23_run0_eq (box30597_12_gram23_run32_eq)

def box30597_12_gram23 : Tree 12 := .close 37 0x714040b9b061904140b991b7b093b4a2b1a2b761b261b0619041b32191b79764b1a2b761b2613120407664754275b1a2a4715471a7513270a475a765a2657152615270526052a6215021
private theorem box30597_12_gram23_checked : box30597_12_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram23_run (by decide +kernel)

private def box30597_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram22_right.bind (run row30597Orientation.signs 32 0x735453707354537073545370735453707354632153707354637153706350735453707354a451b3215340312040766475437542755471a7515370327073205320b1a27152615270526052a251a05150213210))).map Grid.toRows)
private def box30597_12_gram24_run0 : Option (Grid 12) := box30597_12_gram24_run0Rows.map Grid.ofRows
private theorem box30597_12_gram24_run0_eq : (box30597_12_gram22_right.bind (run row30597Orientation.signs 32 0x735453707354537073545370735453707354632153707354637153706350735453707354a451b3215340312040766475437542755471a7515370327073205320b1a27152615270526052a251a05150213210)) = box30597_12_gram24_run0 := by decide +kernel

private def box30597_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram24_run0.bind (run row30597Orientation.signs 9 0x735453707354537073545370735453707354))).map Grid.toRows)
private def box30597_12_gram24_run32 : Option (Grid 12) := box30597_12_gram24_run32Rows.map Grid.ofRows
private theorem box30597_12_gram24_run32_eq : (box30597_12_gram24_run0.bind (run row30597Orientation.signs 9 0x735453707354537073545370735453707354)) = box30597_12_gram24_run32 := by decide +kernel

private theorem box30597_12_gram24_run : box30597_12_gram22_right.bind (run row30597Orientation.signs 41 0x735453707354537073545370735453707354632153707354637153706350735453707354a451b3215340312040766475437542755471a7515370327073205320b1a27152615270526052a251a05150213210) = box30597_12_gram24_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0x735453707354537073545370735453707354632153707354637153706350735453707354a451b3215340312040766475437542755471a7515370327073205320b1a27152615270526052a251a05150213210 box30597_12_gram24_run0_eq (box30597_12_gram24_run32_eq)

private def box30597_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram24_run32 0 0 1 10 (133772323129376) false).map Grid.toRows)
private def box30597_12_gram24_left : Option (Grid 12) := box30597_12_gram24_leftRows.map Grid.ofRows
private theorem box30597_12_gram24_left_eq : splitChild? row30597Orientation.signs box30597_12_gram24_run32 0 0 1 10 (133772323129376) false = box30597_12_gram24_left := by decide +kernel

private def box30597_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram24_run32 0 0 1 10 (133772323129376) true).map Grid.toRows)
private def box30597_12_gram24_right : Option (Grid 12) := box30597_12_gram24_rightRows.map Grid.ofRows
private theorem box30597_12_gram24_right_eq : splitChild? row30597Orientation.signs box30597_12_gram24_run32 0 0 1 10 (133772323129376) true = box30597_12_gram24_right := by decide +kernel

private def box30597_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram24_left.bind (run row30597Orientation.signs 32 0x70a8a0b6a765b09380639043a6b163b1a061a6b031b0b370b760b16043b973a8b0939043b361b061a37043b9a675b4a2b1a2a471b361a751a251a051a6216370))).map Grid.toRows)
private def box30597_12_gram25_run0 : Option (Grid 12) := box30597_12_gram25_run0Rows.map Grid.ofRows
private theorem box30597_12_gram25_run0_eq : (box30597_12_gram24_left.bind (run row30597Orientation.signs 32 0x70a8a0b6a765b09380639043a6b163b1a061a6b031b0b370b760b16043b973a8b0939043b361b061a37043b9a675b4a2b1a2a471b361a751a251a051a6216370)) = box30597_12_gram25_run0 := by decide +kernel

private theorem box30597_12_gram25_run : box30597_12_gram24_left.bind (run row30597Orientation.signs 32 0x70a8a0b6a765b09380639043a6b163b1a061a6b031b0b370b760b16043b973a8b0939043b361b061a37043b9a675b4a2b1a2a471b361a751a251a051a6216370) = box30597_12_gram25_run0 :=
  box30597_12_gram25_run0_eq

def box30597_12_gram25 : Tree 12 := .close 32 0x70a8a0b6a765b09380639043a6b163b1a061a6b031b0b370b760b16043b973a8b0939043b361b061a37043b9a675b4a2b1a2a471b361a751a251a051a6216370
private theorem box30597_12_gram25_checked : box30597_12_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram25_run (by decide +kernel)

private def box30597_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram24_right.bind (run row30597Orientation.signs 24 0xa0b6b0939043b370b76043b973a8b0939043b361b061a370637043b973a8b4a2b1a2a471b361a751a251a621a3706370))).map Grid.toRows)
private def box30597_12_gram26_run0 : Option (Grid 12) := box30597_12_gram26_run0Rows.map Grid.ofRows
private theorem box30597_12_gram26_run0_eq : (box30597_12_gram24_right.bind (run row30597Orientation.signs 24 0xa0b6b0939043b370b76043b973a8b0939043b361b061a370637043b973a8b4a2b1a2a471b361a751a251a621a3706370)) = box30597_12_gram26_run0 := by decide +kernel

private theorem box30597_12_gram26_run : box30597_12_gram24_right.bind (run row30597Orientation.signs 24 0xa0b6b0939043b370b76043b973a8b0939043b361b061a370637043b973a8b4a2b1a2a471b361a751a251a621a3706370) = box30597_12_gram26_run0 :=
  box30597_12_gram26_run0_eq

def box30597_12_gram26 : Tree 12 := .close 24 0xa0b6b0939043b370b76043b973a8b0939043b361b061a370637043b973a8b4a2b1a2a471b361a751a251a621a3706370
private theorem box30597_12_gram26_checked : box30597_12_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram26_run (by decide +kernel)

def box30597_12_gram24 : Tree 12 := .split 41 0x735453707354537073545370735453707354632153707354637153706350735453707354a451b3215340312040766475437542755471a7515370327073205320b1a27152615270526052a251a05150213210 1 10 (133772323129376) box30597_12_gram25 box30597_12_gram26
private theorem box30597_12_gram24_checked : box30597_12_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram24_run box30597_12_gram24_left_eq box30597_12_gram24_right_eq box30597_12_gram25_checked box30597_12_gram26_checked

def box30597_12_gram22 : Tree 12 := .split 0 0x0 1 2 (129647017682388) box30597_12_gram23 box30597_12_gram24
private theorem box30597_12_gram22_checked : box30597_12_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram22_run box30597_12_gram22_left_eq box30597_12_gram22_right_eq box30597_12_gram23_checked box30597_12_gram24_checked

def box30597_12_gram16 : Tree 12 := .split 6 0x64525471b062715260525021 1 10 (125459186818347) box30597_12_gram17 box30597_12_gram22
private theorem box30597_12_gram16_checked : box30597_12_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram16_run box30597_12_gram16_left_eq box30597_12_gram16_right_eq box30597_12_gram17_checked box30597_12_gram22_checked

private def box30597_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram15_right.bind (run row30597Orientation.signs 5 0xb0626052502131203210))).map Grid.toRows)
private def box30597_12_gram27_run0 : Option (Grid 12) := box30597_12_gram27_run0Rows.map Grid.ofRows
private theorem box30597_12_gram27_run0_eq : (box30597_12_gram15_right.bind (run row30597Orientation.signs 5 0xb0626052502131203210)) = box30597_12_gram27_run0 := by decide +kernel

private theorem box30597_12_gram27_run : box30597_12_gram15_right.bind (run row30597Orientation.signs 5 0xb0626052502131203210) = box30597_12_gram27_run0 :=
  box30597_12_gram27_run0_eq

private def box30597_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram27_run0 0 0 1 10 (125459186818347) false).map Grid.toRows)
private def box30597_12_gram27_left : Option (Grid 12) := box30597_12_gram27_leftRows.map Grid.ofRows
private theorem box30597_12_gram27_left_eq : splitChild? row30597Orientation.signs box30597_12_gram27_run0 0 0 1 10 (125459186818347) false = box30597_12_gram27_left := by decide +kernel

private def box30597_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram27_run0 0 0 1 10 (125459186818347) true).map Grid.toRows)
private def box30597_12_gram27_right : Option (Grid 12) := box30597_12_gram27_rightRows.map Grid.ofRows
private theorem box30597_12_gram27_right_eq : splitChild? row30597Orientation.signs box30597_12_gram27_run0 0 0 1 10 (125459186818347) true = box30597_12_gram27_right := by decide +kernel

private theorem box30597_12_gram28_run : box30597_12_gram27_left.bind (run row30597Orientation.signs 0 0x0) = box30597_12_gram27_left :=
  run_from_zero row30597Orientation.signs 0 box30597_12_gram27_left

private def box30597_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram27_left 0 0 1 2 (156424876081882) false).map Grid.toRows)
private def box30597_12_gram28_left : Option (Grid 12) := box30597_12_gram28_leftRows.map Grid.ofRows
private theorem box30597_12_gram28_left_eq : splitChild? row30597Orientation.signs box30597_12_gram27_left 0 0 1 2 (156424876081882) false = box30597_12_gram28_left := by decide +kernel

private def box30597_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram27_left 0 0 1 2 (156424876081882) true).map Grid.toRows)
private def box30597_12_gram28_right : Option (Grid 12) := box30597_12_gram28_rightRows.map Grid.ofRows
private theorem box30597_12_gram28_right_eq : splitChild? row30597Orientation.signs box30597_12_gram27_left 0 0 1 2 (156424876081882) true = box30597_12_gram28_right := by decide +kernel

private def box30597_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram28_left.bind (run row30597Orientation.signs 25 0x7354637153703170735453707354a45140515370312073545471a751a65153703270632053107152615270526052a0515021))).map Grid.toRows)
private def box30597_12_gram29_run0 : Option (Grid 12) := box30597_12_gram29_run0Rows.map Grid.ofRows
private theorem box30597_12_gram29_run0_eq : (box30597_12_gram28_left.bind (run row30597Orientation.signs 25 0x7354637153703170735453707354a45140515370312073545471a751a65153703270632053107152615270526052a0515021)) = box30597_12_gram29_run0 := by decide +kernel

private theorem box30597_12_gram29_run : box30597_12_gram28_left.bind (run row30597Orientation.signs 25 0x7354637153703170735453707354a45140515370312073545471a751a65153703270632053107152615270526052a0515021) = box30597_12_gram29_run0 :=
  box30597_12_gram29_run0_eq

private def box30597_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram29_run0 0 0 1 10 (117146050507318) false).map Grid.toRows)
private def box30597_12_gram29_left : Option (Grid 12) := box30597_12_gram29_leftRows.map Grid.ofRows
private theorem box30597_12_gram29_left_eq : splitChild? row30597Orientation.signs box30597_12_gram29_run0 0 0 1 10 (117146050507318) false = box30597_12_gram29_left := by decide +kernel

private def box30597_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram29_run0 0 0 1 10 (117146050507318) true).map Grid.toRows)
private def box30597_12_gram29_right : Option (Grid 12) := box30597_12_gram29_rightRows.map Grid.ofRows
private theorem box30597_12_gram29_right_eq : splitChild? row30597Orientation.signs box30597_12_gram29_run0 0 0 1 10 (117146050507318) true = box30597_12_gram29_right := by decide +kernel

private def box30597_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram29_left.bind (run row30597Orientation.signs 17 0xb3616370317063ba7354b371b761a3705370a6757354b1a2a471a751a251a0515370))).map Grid.toRows)
private def box30597_12_gram30_run0 : Option (Grid 12) := box30597_12_gram30_run0Rows.map Grid.ofRows
private theorem box30597_12_gram30_run0_eq : (box30597_12_gram29_left.bind (run row30597Orientation.signs 17 0xb3616370317063ba7354b371b761a3705370a6757354b1a2a471a751a251a0515370)) = box30597_12_gram30_run0 := by decide +kernel

private theorem box30597_12_gram30_run : box30597_12_gram29_left.bind (run row30597Orientation.signs 17 0xb3616370317063ba7354b371b761a3705370a6757354b1a2a471a751a251a0515370) = box30597_12_gram30_run0 :=
  box30597_12_gram30_run0_eq

private def box30597_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram30_run0 0 0 1 2 (149730411482008) false).map Grid.toRows)
private def box30597_12_gram30_left : Option (Grid 12) := box30597_12_gram30_leftRows.map Grid.ofRows
private theorem box30597_12_gram30_left_eq : splitChild? row30597Orientation.signs box30597_12_gram30_run0 0 0 1 2 (149730411482008) false = box30597_12_gram30_left := by decide +kernel

private def box30597_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram30_run0 0 0 1 2 (149730411482008) true).map Grid.toRows)
private def box30597_12_gram30_right : Option (Grid 12) := box30597_12_gram30_rightRows.map Grid.ofRows
private theorem box30597_12_gram30_right_eq : splitChild? row30597Orientation.signs box30597_12_gram30_run0 0 0 1 2 (149730411482008) true = box30597_12_gram30_right := by decide +kernel

private def box30597_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram30_left.bind (run row30597Orientation.signs 25 0x40b990b797b4b0939043b4a242a1a4714071b761b361b261b061a751637043b9b4a2b1a2715261527052605242a1a2515021))).map Grid.toRows)
private def box30597_12_gram31_run0 : Option (Grid 12) := box30597_12_gram31_run0Rows.map Grid.ofRows
private theorem box30597_12_gram31_run0_eq : (box30597_12_gram30_left.bind (run row30597Orientation.signs 25 0x40b990b797b4b0939043b4a242a1a4714071b761b361b261b061a751637043b9b4a2b1a2715261527052605242a1a2515021)) = box30597_12_gram31_run0 := by decide +kernel

private theorem box30597_12_gram31_run : box30597_12_gram30_left.bind (run row30597Orientation.signs 25 0x40b990b797b4b0939043b4a242a1a4714071b761b361b261b061a751637043b9b4a2b1a2715261527052605242a1a2515021) = box30597_12_gram31_run0 :=
  box30597_12_gram31_run0_eq

def box30597_12_gram31 : Tree 12 := .close 25 0x40b990b797b4b0939043b4a242a1a4714071b761b361b261b061a751637043b9b4a2b1a2715261527052605242a1a2515021
private theorem box30597_12_gram31_checked : box30597_12_gram31.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram31_run (by decide +kernel)

private def box30597_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram30_right.bind (run row30597Orientation.signs 22 0xa210a0b6a675b0939043b3714071b761b061a751317043b9b4a2b1a2715261527052605242a1a25140515021))).map Grid.toRows)
private def box30597_12_gram32_run0 : Option (Grid 12) := box30597_12_gram32_run0Rows.map Grid.ofRows
private theorem box30597_12_gram32_run0_eq : (box30597_12_gram30_right.bind (run row30597Orientation.signs 22 0xa210a0b6a675b0939043b3714071b761b061a751317043b9b4a2b1a2715261527052605242a1a25140515021)) = box30597_12_gram32_run0 := by decide +kernel

private theorem box30597_12_gram32_run : box30597_12_gram30_right.bind (run row30597Orientation.signs 22 0xa210a0b6a675b0939043b3714071b761b061a751317043b9b4a2b1a2715261527052605242a1a25140515021) = box30597_12_gram32_run0 :=
  box30597_12_gram32_run0_eq

def box30597_12_gram32 : Tree 12 := .close 22 0xa210a0b6a675b0939043b3714071b761b061a751317043b9b4a2b1a2715261527052605242a1a25140515021
private theorem box30597_12_gram32_checked : box30597_12_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram32_run (by decide +kernel)

def box30597_12_gram30 : Tree 12 := .split 17 0xb3616370317063ba7354b371b761a3705370a6757354b1a2a471a751a251a0515370 1 2 (149730411482008) box30597_12_gram31 box30597_12_gram32
private theorem box30597_12_gram30_checked : box30597_12_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram30_run box30597_12_gram30_left_eq box30597_12_gram30_right_eq box30597_12_gram31_checked box30597_12_gram32_checked

private def box30597_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram29_right.bind (run row30597Orientation.signs 23 0xa210a0b6b0939043b371317043b973a873b1b371b761a370317073a8a675b4a2b1a242a1a471a061a751a251a370))).map Grid.toRows)
private def box30597_12_gram33_run0 : Option (Grid 12) := box30597_12_gram33_run0Rows.map Grid.ofRows
private theorem box30597_12_gram33_run0_eq : (box30597_12_gram29_right.bind (run row30597Orientation.signs 23 0xa210a0b6b0939043b371317043b973a873b1b371b761a370317073a8a675b4a2b1a242a1a471a061a751a251a370)) = box30597_12_gram33_run0 := by decide +kernel

private theorem box30597_12_gram33_run : box30597_12_gram29_right.bind (run row30597Orientation.signs 23 0xa210a0b6b0939043b371317043b973a873b1b371b761a370317073a8a675b4a2b1a242a1a471a061a751a251a370) = box30597_12_gram33_run0 :=
  box30597_12_gram33_run0_eq

def box30597_12_gram33 : Tree 12 := .close 23 0xa210a0b6b0939043b371317043b973a873b1b371b761a370317073a8a675b4a2b1a242a1a471a061a751a251a370
private theorem box30597_12_gram33_checked : box30597_12_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram33_run (by decide +kernel)

def box30597_12_gram29 : Tree 12 := .split 25 0x7354637153703170735453707354a45140515370312073545471a751a65153703270632053107152615270526052a0515021 1 10 (117146050507318) box30597_12_gram30 box30597_12_gram33
private theorem box30597_12_gram29_checked : box30597_12_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram29_run box30597_12_gram29_left_eq box30597_12_gram29_right_eq box30597_12_gram30_checked box30597_12_gram33_checked

private def box30597_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram28_right.bind (run row30597Orientation.signs 32 0xa751a731a37073603160a12073a831a7a083806363b1b371a3716370312032ba73a831a7b371b7618061a3703270317073a8b1a273b186716371a3703170632073a88175a265a061a37085a7a6757354705260525471b761a0615061a751a65153707320532032106175b1a2715261527052a251a0515021))).map Grid.toRows)
private def box30597_12_gram34_run0 : Option (Grid 12) := box30597_12_gram34_run0Rows.map Grid.ofRows
private theorem box30597_12_gram34_run0_eq : (box30597_12_gram28_right.bind (run row30597Orientation.signs 32 0xa751a731a37073603160a12073a831a7a083806363b1b371a3716370312032ba73a831a7b371b7618061a3703270317073a8b1a273b186716371a3703170632073a88175a265a061a37085a7a6757354705260525471b761a0615061a751a65153707320532032106175b1a2715261527052a251a0515021)) = box30597_12_gram34_run0 := by decide +kernel

private def box30597_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram34_run0.bind (run row30597Orientation.signs 28 0xa751a731a37073603160a12073a831a7a083806363b1b371a3716370312032ba73a831a7b371b7618061a3703270317073a8b1a273b18671))).map Grid.toRows)
private def box30597_12_gram34_run32 : Option (Grid 12) := box30597_12_gram34_run32Rows.map Grid.ofRows
private theorem box30597_12_gram34_run32_eq : (box30597_12_gram34_run0.bind (run row30597Orientation.signs 28 0xa751a731a37073603160a12073a831a7a083806363b1b371a3716370312032ba73a831a7b371b7618061a3703270317073a8b1a273b18671)) = box30597_12_gram34_run32 := by decide +kernel

private theorem box30597_12_gram34_run : box30597_12_gram28_right.bind (run row30597Orientation.signs 60 0xa751a731a37073603160a12073a831a7a083806363b1b371a3716370312032ba73a831a7b371b7618061a3703270317073a8b1a273b186716371a3703170632073a88175a265a061a37085a7a6757354705260525471b761a0615061a751a65153707320532032106175b1a2715261527052a251a0515021) = box30597_12_gram34_run32 :=
  run_from_eq row30597Orientation.signs 32 28 0xa751a731a37073603160a12073a831a7a083806363b1b371a3716370312032ba73a831a7b371b7618061a3703270317073a8b1a273b186716371a3703170632073a88175a265a061a37085a7a6757354705260525471b761a0615061a751a65153707320532032106175b1a2715261527052a251a0515021 box30597_12_gram34_run0_eq (box30597_12_gram34_run32_eq)

def box30597_12_gram34 : Tree 12 := .close 60 0xa751a731a37073603160a12073a831a7a083806363b1b371a3716370312032ba73a831a7b371b7618061a3703270317073a8b1a273b186716371a3703170632073a88175a265a061a37085a7a6757354705260525471b761a0615061a751a65153707320532032106175b1a2715261527052a251a0515021
private theorem box30597_12_gram34_checked : box30597_12_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram34_run (by decide +kernel)

def box30597_12_gram28 : Tree 12 := .split 0 0x0 1 2 (156424876081882) box30597_12_gram29 box30597_12_gram34
private theorem box30597_12_gram28_checked : box30597_12_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram28_run box30597_12_gram28_left_eq box30597_12_gram28_right_eq box30597_12_gram29_checked box30597_12_gram34_checked

private theorem box30597_12_gram35_run : box30597_12_gram27_right.bind (run row30597Orientation.signs 0 0x0) = box30597_12_gram27_right :=
  run_from_zero row30597Orientation.signs 0 box30597_12_gram27_right

private def box30597_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram27_right 0 0 1 2 (156424876081882) false).map Grid.toRows)
private def box30597_12_gram35_left : Option (Grid 12) := box30597_12_gram35_leftRows.map Grid.ofRows
private theorem box30597_12_gram35_left_eq : splitChild? row30597Orientation.signs box30597_12_gram27_right 0 0 1 2 (156424876081882) false = box30597_12_gram35_left := by decide +kernel

private def box30597_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram27_right 0 0 1 2 (156424876081882) true).map Grid.toRows)
private def box30597_12_gram35_right : Option (Grid 12) := box30597_12_gram35_rightRows.map Grid.ofRows
private theorem box30597_12_gram35_right_eq : splitChild? row30597Orientation.signs box30597_12_gram27_right 0 0 1 2 (156424876081882) true = box30597_12_gram35_right := by decide +kernel

private def box30597_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram35_left.bind (run row30597Orientation.signs 32 0x431040b990b890a831b6b476b076a9b398b3b8a3b893b093b1738073806373b163b1b371a37163717361b7319031316073a863b1b371a3706370317073a8a37073a86351a370537073a8a061a3704076a6756475735464525471b761a751a621537073205310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_12_gram36_run0 : Option (Grid 12) := box30597_12_gram36_run0Rows.map Grid.ofRows
private theorem box30597_12_gram36_run0_eq : (box30597_12_gram35_left.bind (run row30597Orientation.signs 32 0x431040b990b890a831b6b476b076a9b398b3b8a3b893b093b1738073806373b163b1b371a37163717361b7319031316073a863b1b371a3706370317073a8a37073a86351a370537073a8a061a3704076a6756475735464525471b761a751a621537073205310b1a27152615270526052a251a0515021)) = box30597_12_gram36_run0 := by decide +kernel

private def box30597_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram36_run0.bind (run row30597Orientation.signs 27 0x431040b990b890a831b6b476b076a9b398b3b8a3b893b093b1738073806373b163b1b371a37163717361b7319031316073a863b1b371))).map Grid.toRows)
private def box30597_12_gram36_run32 : Option (Grid 12) := box30597_12_gram36_run32Rows.map Grid.ofRows
private theorem box30597_12_gram36_run32_eq : (box30597_12_gram36_run0.bind (run row30597Orientation.signs 27 0x431040b990b890a831b6b476b076a9b398b3b8a3b893b093b1738073806373b163b1b371a37163717361b7319031316073a863b1b371)) = box30597_12_gram36_run32 := by decide +kernel

private theorem box30597_12_gram36_run : box30597_12_gram35_left.bind (run row30597Orientation.signs 59 0x431040b990b890a831b6b476b076a9b398b3b8a3b893b093b1738073806373b163b1b371a37163717361b7319031316073a863b1b371a3706370317073a8a37073a86351a370537073a8a061a3704076a6756475735464525471b761a751a621537073205310b1a27152615270526052a251a0515021) = box30597_12_gram36_run32 :=
  run_from_eq row30597Orientation.signs 32 27 0x431040b990b890a831b6b476b076a9b398b3b8a3b893b093b1738073806373b163b1b371a37163717361b7319031316073a863b1b371a3706370317073a8a37073a86351a370537073a8a061a3704076a6756475735464525471b761a751a621537073205310b1a27152615270526052a251a0515021 box30597_12_gram36_run0_eq (box30597_12_gram36_run32_eq)

def box30597_12_gram36 : Tree 12 := .close 59 0x431040b990b890a831b6b476b076a9b398b3b8a3b893b093b1738073806373b163b1b371a37163717361b7319031316073a863b1b371a3706370317073a8a37073a86351a370537073a8a061a3704076a6756475735464525471b761a751a621537073205310b1a27152615270526052a251a0515021
private theorem box30597_12_gram36_checked : box30597_12_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram36_run (by decide +kernel)

private def box30597_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram35_right.bind (run row30597Orientation.signs 27 0xa0b6b083b871b3718061317073a881a78175a37085a7a67573545471b761a751a6515370b1a27152615270526052a251a05150215320))).map Grid.toRows)
private def box30597_12_gram37_run0 : Option (Grid 12) := box30597_12_gram37_run0Rows.map Grid.ofRows
private theorem box30597_12_gram37_run0_eq : (box30597_12_gram35_right.bind (run row30597Orientation.signs 27 0xa0b6b083b871b3718061317073a881a78175a37085a7a67573545471b761a751a6515370b1a27152615270526052a251a05150215320)) = box30597_12_gram37_run0 := by decide +kernel

private theorem box30597_12_gram37_run : box30597_12_gram35_right.bind (run row30597Orientation.signs 27 0xa0b6b083b871b3718061317073a881a78175a37085a7a67573545471b761a751a6515370b1a27152615270526052a251a05150215320) = box30597_12_gram37_run0 :=
  box30597_12_gram37_run0_eq

def box30597_12_gram37 : Tree 12 := .close 27 0xa0b6b083b871b3718061317073a881a78175a37085a7a67573545471b761a751a6515370b1a27152615270526052a251a05150215320
private theorem box30597_12_gram37_checked : box30597_12_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram37_run (by decide +kernel)

def box30597_12_gram35 : Tree 12 := .split 0 0x0 1 2 (156424876081882) box30597_12_gram36 box30597_12_gram37
private theorem box30597_12_gram35_checked : box30597_12_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram35_run box30597_12_gram35_left_eq box30597_12_gram35_right_eq box30597_12_gram36_checked box30597_12_gram37_checked

def box30597_12_gram27 : Tree 12 := .split 5 0xb0626052502131203210 1 10 (125459186818347) box30597_12_gram28 box30597_12_gram35
private theorem box30597_12_gram27_checked : box30597_12_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram27_run box30597_12_gram27_left_eq box30597_12_gram27_right_eq box30597_12_gram28_checked box30597_12_gram35_checked

def box30597_12_gram15 : Tree 12 := .split 0 0x0 1 2 (143035946882135) box30597_12_gram16 box30597_12_gram27
theorem box30597_12_gram15_checked : box30597_12_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram15_run box30597_12_gram15_left_eq box30597_12_gram15_right_eq box30597_12_gram16_checked box30597_12_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

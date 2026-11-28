module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.Bounds

/-! # Gram checks for row 30597 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_14_gram15_run : box30597_14_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_14_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_14_gram3_right

private def box30597_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram3_right 0 0 1 2 (141132187083008) false).map Grid.toRows)
private def box30597_14_gram15_left : Option (Grid 12) := box30597_14_gram15_leftRows.map Grid.ofRows
private theorem box30597_14_gram15_left_eq : splitChild? row30597Orientation.signs box30597_14_gram3_right 0 0 1 2 (141132187083008) false = box30597_14_gram15_left := by decide +kernel

private def box30597_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram3_right 0 0 1 2 (141132187083008) true).map Grid.toRows)
private def box30597_14_gram15_right : Option (Grid 12) := box30597_14_gram15_rightRows.map Grid.ofRows
private theorem box30597_14_gram15_right_eq : splitChild? row30597Orientation.signs box30597_14_gram3_right 0 0 1 2 (141132187083008) true = box30597_14_gram15_right := by decide +kernel

private def box30597_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram15_left.bind (run row30597Orientation.signs 8 0x645254713270b0627152705260525021))).map Grid.toRows)
private def box30597_14_gram16_run0 : Option (Grid 12) := box30597_14_gram16_run0Rows.map Grid.ofRows
private theorem box30597_14_gram16_run0_eq : (box30597_14_gram15_left.bind (run row30597Orientation.signs 8 0x645254713270b0627152705260525021)) = box30597_14_gram16_run0 := by decide +kernel

private theorem box30597_14_gram16_run : box30597_14_gram15_left.bind (run row30597Orientation.signs 8 0x645254713270b0627152705260525021) = box30597_14_gram16_run0 :=
  box30597_14_gram16_run0_eq

private def box30597_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram16_run0 0 0 1 10 (130258569077478) false).map Grid.toRows)
private def box30597_14_gram16_left : Option (Grid 12) := box30597_14_gram16_leftRows.map Grid.ofRows
private theorem box30597_14_gram16_left_eq : splitChild? row30597Orientation.signs box30597_14_gram16_run0 0 0 1 10 (130258569077478) false = box30597_14_gram16_left := by decide +kernel

private def box30597_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram16_run0 0 0 1 10 (130258569077478) true).map Grid.toRows)
private def box30597_14_gram16_right : Option (Grid 12) := box30597_14_gram16_rightRows.map Grid.ofRows
private theorem box30597_14_gram16_right_eq : splitChild? row30597Orientation.signs box30597_14_gram16_run0 0 0 1 10 (130258569077478) true = box30597_14_gram16_right := by decide +kernel

private def box30597_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram16_left.bind (run row30597Orientation.signs 7 0xa47542755471a75171a5a265a621))).map Grid.toRows)
private def box30597_14_gram17_run0 : Option (Grid 12) := box30597_14_gram17_run0Rows.map Grid.ofRows
private theorem box30597_14_gram17_run0_eq : (box30597_14_gram16_left.bind (run row30597Orientation.signs 7 0xa47542755471a75171a5a265a621)) = box30597_14_gram17_run0 := by decide +kernel

private theorem box30597_14_gram17_run : box30597_14_gram16_left.bind (run row30597Orientation.signs 7 0xa47542755471a75171a5a265a621) = box30597_14_gram17_run0 :=
  box30597_14_gram17_run0_eq

private def box30597_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram17_run0 0 0 1 2 (128019592275486) false).map Grid.toRows)
private def box30597_14_gram17_left : Option (Grid 12) := box30597_14_gram17_leftRows.map Grid.ofRows
private theorem box30597_14_gram17_left_eq : splitChild? row30597Orientation.signs box30597_14_gram17_run0 0 0 1 2 (128019592275486) false = box30597_14_gram17_left := by decide +kernel

private def box30597_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram17_run0 0 0 1 2 (128019592275486) true).map Grid.toRows)
private def box30597_14_gram17_right : Option (Grid 12) := box30597_14_gram17_rightRows.map Grid.ofRows
private theorem box30597_14_gram17_right_eq : splitChild? row30597Orientation.signs box30597_14_gram17_run0 0 0 1 2 (128019592275486) true = box30597_14_gram17_right := by decide +kernel

private def box30597_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram17_left.bind (run row30597Orientation.signs 32 0xa0b6b094b4a2b261421040b9b094b4a2b1a2b261b061904191b74076a6756475427597b4b4a2b1a2a4715471b761b261a061a751a265b1a27152615270526052a6215021))).map Grid.toRows)
private def box30597_14_gram18_run0 : Option (Grid 12) := box30597_14_gram18_run0Rows.map Grid.ofRows
private theorem box30597_14_gram18_run0_eq : (box30597_14_gram17_left.bind (run row30597Orientation.signs 32 0xa0b6b094b4a2b261421040b9b094b4a2b1a2b261b061904191b74076a6756475427597b4b4a2b1a2a4715471b761b261a061a751a265b1a27152615270526052a6215021)) = box30597_14_gram18_run0 := by decide +kernel

private def box30597_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram18_run0.bind (run row30597Orientation.signs 2 0xa0b6b094))).map Grid.toRows)
private def box30597_14_gram18_run32 : Option (Grid 12) := box30597_14_gram18_run32Rows.map Grid.ofRows
private theorem box30597_14_gram18_run32_eq : (box30597_14_gram18_run0.bind (run row30597Orientation.signs 2 0xa0b6b094)) = box30597_14_gram18_run32 := by decide +kernel

private theorem box30597_14_gram18_run : box30597_14_gram17_left.bind (run row30597Orientation.signs 34 0xa0b6b094b4a2b261421040b9b094b4a2b1a2b261b061904191b74076a6756475427597b4b4a2b1a2a4715471b761b261a061a751a265b1a27152615270526052a6215021) = box30597_14_gram18_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0xa0b6b094b4a2b261421040b9b094b4a2b1a2b261b061904191b74076a6756475427597b4b4a2b1a2a4715471b761b261a061a751a265b1a27152615270526052a6215021 box30597_14_gram18_run0_eq (box30597_14_gram18_run32_eq)

def box30597_14_gram18 : Tree 12 := .close 34 0xa0b6b094b4a2b261421040b9b094b4a2b1a2b261b061904191b74076a6756475427597b4b4a2b1a2a4715471b761b261a061a751a265b1a27152615270526052a6215021
private theorem box30597_14_gram18_checked : box30597_14_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram18_run (by decide +kernel)

private def box30597_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram17_right.bind (run row30597Orientation.signs 32 0xb1a2b162b2a1b261b160b0939043b3616370b16043b97354b0939043b3616370537043b97354b361b061b321637053707354b4a2b1a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071a751b32132704075a265b1a27152615270526052a621502131203210))).map Grid.toRows)
private def box30597_14_gram19_run0 : Option (Grid 12) := box30597_14_gram19_run0Rows.map Grid.ofRows
private theorem box30597_14_gram19_run0_eq : (box30597_14_gram17_right.bind (run row30597Orientation.signs 32 0xb1a2b162b2a1b261b160b0939043b3616370b16043b97354b0939043b3616370537043b97354b361b061b321637053707354b4a2b1a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071a751b32132704075a265b1a27152615270526052a621502131203210)) = box30597_14_gram19_run0 := by decide +kernel

private def box30597_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram19_run0.bind (run row30597Orientation.signs 26 0xb1a2b162b2a1b261b160b0939043b3616370b16043b97354b0939043b3616370537043b97354b361b061b321637053707354b4a2))).map Grid.toRows)
private def box30597_14_gram19_run32 : Option (Grid 12) := box30597_14_gram19_run32Rows.map Grid.ofRows
private theorem box30597_14_gram19_run32_eq : (box30597_14_gram19_run0.bind (run row30597Orientation.signs 26 0xb1a2b162b2a1b261b160b0939043b3616370b16043b97354b0939043b3616370537043b97354b361b061b321637053707354b4a2)) = box30597_14_gram19_run32 := by decide +kernel

private theorem box30597_14_gram19_run : box30597_14_gram17_right.bind (run row30597Orientation.signs 58 0xb1a2b162b2a1b261b160b0939043b3616370b16043b97354b0939043b3616370537043b97354b361b061b321637053707354b4a2b1a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071a751b32132704075a265b1a27152615270526052a621502131203210) = box30597_14_gram19_run32 :=
  run_from_eq row30597Orientation.signs 32 26 0xb1a2b162b2a1b261b160b0939043b3616370b16043b97354b0939043b3616370537043b97354b361b061b321637053707354b4a2b1a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071a751b32132704075a265b1a27152615270526052a621502131203210 box30597_14_gram19_run0_eq (box30597_14_gram19_run32_eq)

def box30597_14_gram19 : Tree 12 := .close 58 0xb1a2b162b2a1b261b160b0939043b3616370b16043b97354b0939043b3616370537043b97354b361b061b321637053707354b4a2b1a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071a751b32132704075a265b1a27152615270526052a621502131203210
private theorem box30597_14_gram19_checked : box30597_14_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram19_run (by decide +kernel)

def box30597_14_gram17 : Tree 12 := .split 7 0xa47542755471a75171a5a265a621 1 2 (128019592275486) box30597_14_gram18 box30597_14_gram19
private theorem box30597_14_gram17_checked : box30597_14_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram17_run box30597_14_gram17_left_eq box30597_14_gram17_right_eq box30597_14_gram18_checked box30597_14_gram19_checked

private theorem box30597_14_gram20_run : box30597_14_gram16_right.bind (run row30597Orientation.signs 0 0x0) = box30597_14_gram16_right :=
  run_from_zero row30597Orientation.signs 0 box30597_14_gram16_right

private def box30597_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram16_right 0 0 1 2 (128019592275486) false).map Grid.toRows)
private def box30597_14_gram20_left : Option (Grid 12) := box30597_14_gram20_leftRows.map Grid.ofRows
private theorem box30597_14_gram20_left_eq : splitChild? row30597Orientation.signs box30597_14_gram16_right 0 0 1 2 (128019592275486) false = box30597_14_gram20_left := by decide +kernel

private def box30597_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram16_right 0 0 1 2 (128019592275486) true).map Grid.toRows)
private def box30597_14_gram20_right : Option (Grid 12) := box30597_14_gram20_rightRows.map Grid.ofRows
private theorem box30597_14_gram20_right_eq : splitChild? row30597Orientation.signs box30597_14_gram16_right 0 0 1 2 (128019592275486) true = box30597_14_gram20_right := by decide +kernel

private def box30597_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram20_left.bind (run row30597Orientation.signs 32 0x714040b9b0619041b16040b991b7b093b1a2b761b361b261b0619041b16040b9b093b4a2b361b0619041637091b77354b1a2b761b2616321537063507354b1a2b26153707354b1a2b261537097647354b1a253203120407664754275a47154713270a475a765a2657152615270526052a6215021))).map Grid.toRows)
private def box30597_14_gram21_run0 : Option (Grid 12) := box30597_14_gram21_run0Rows.map Grid.ofRows
private theorem box30597_14_gram21_run0_eq : (box30597_14_gram20_left.bind (run row30597Orientation.signs 32 0x714040b9b0619041b16040b991b7b093b1a2b761b361b261b0619041b16040b9b093b4a2b361b0619041637091b77354b1a2b761b2616321537063507354b1a2b26153707354b1a2b261537097647354b1a253203120407664754275a47154713270a475a765a2657152615270526052a6215021)) = box30597_14_gram21_run0 := by decide +kernel

private def box30597_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram21_run0.bind (run row30597Orientation.signs 26 0x714040b9b0619041b16040b991b7b093b1a2b761b361b261b0619041b16040b9b093b4a2b361b0619041637091b77354b1a2b761))).map Grid.toRows)
private def box30597_14_gram21_run32 : Option (Grid 12) := box30597_14_gram21_run32Rows.map Grid.ofRows
private theorem box30597_14_gram21_run32_eq : (box30597_14_gram21_run0.bind (run row30597Orientation.signs 26 0x714040b9b0619041b16040b991b7b093b1a2b761b361b261b0619041b16040b9b093b4a2b361b0619041637091b77354b1a2b761)) = box30597_14_gram21_run32 := by decide +kernel

private theorem box30597_14_gram21_run : box30597_14_gram20_left.bind (run row30597Orientation.signs 58 0x714040b9b0619041b16040b991b7b093b1a2b761b361b261b0619041b16040b9b093b4a2b361b0619041637091b77354b1a2b761b2616321537063507354b1a2b26153707354b1a2b261537097647354b1a253203120407664754275a47154713270a475a765a2657152615270526052a6215021) = box30597_14_gram21_run32 :=
  run_from_eq row30597Orientation.signs 32 26 0x714040b9b0619041b16040b991b7b093b1a2b761b361b261b0619041b16040b9b093b4a2b361b0619041637091b77354b1a2b761b2616321537063507354b1a2b26153707354b1a2b261537097647354b1a253203120407664754275a47154713270a475a765a2657152615270526052a6215021 box30597_14_gram21_run0_eq (box30597_14_gram21_run32_eq)

def box30597_14_gram21 : Tree 12 := .close 58 0x714040b9b0619041b16040b991b7b093b1a2b761b361b261b0619041b16040b9b093b4a2b361b0619041637091b77354b1a2b761b2616321537063507354b1a2b26153707354b1a2b261537097647354b1a253203120407664754275a47154713270a475a765a2657152615270526052a6215021
private theorem box30597_14_gram21_checked : box30597_14_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram21_run (by decide +kernel)

private def box30597_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram20_right.bind (run row30597Orientation.signs 32 0x73545370735463715370635073545370976473544071a451b3215370312064754275407573545471a75153703270b1a27152615270526052a251a05150215320))).map Grid.toRows)
private def box30597_14_gram22_run0 : Option (Grid 12) := box30597_14_gram22_run0Rows.map Grid.ofRows
private theorem box30597_14_gram22_run0_eq : (box30597_14_gram20_right.bind (run row30597Orientation.signs 32 0x73545370735463715370635073545370976473544071a451b3215370312064754275407573545471a75153703270b1a27152615270526052a251a05150215320)) = box30597_14_gram22_run0 := by decide +kernel

private theorem box30597_14_gram22_run : box30597_14_gram20_right.bind (run row30597Orientation.signs 32 0x73545370735463715370635073545370976473544071a451b3215370312064754275407573545471a75153703270b1a27152615270526052a251a05150215320) = box30597_14_gram22_run0 :=
  box30597_14_gram22_run0_eq

private def box30597_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram22_run0 0 0 1 10 (138165654343981) false).map Grid.toRows)
private def box30597_14_gram22_left : Option (Grid 12) := box30597_14_gram22_leftRows.map Grid.ofRows
private theorem box30597_14_gram22_left_eq : splitChild? row30597Orientation.signs box30597_14_gram22_run0 0 0 1 10 (138165654343981) false = box30597_14_gram22_left := by decide +kernel

private def box30597_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram22_run0 0 0 1 10 (138165654343981) true).map Grid.toRows)
private def box30597_14_gram22_right : Option (Grid 12) := box30597_14_gram22_rightRows.map Grid.ofRows
private theorem box30597_14_gram22_right_eq : splitChild? row30597Orientation.signs box30597_14_gram22_run0 0 0 1 10 (138165654343981) true = box30597_14_gram22_right := by decide +kernel

private def box30597_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram22_left.bind (run row30597Orientation.signs 32 0x70a8a087a7658063a6b163b1a061a6b0b1603120b0939043b1a232b1b361b261b061b16043b9b0939043b361b061637043b9a6757354b4a2b1a2a471b361a751a251a051a62163705370))).map Grid.toRows)
private def box30597_14_gram23_run0 : Option (Grid 12) := box30597_14_gram23_run0Rows.map Grid.ofRows
private theorem box30597_14_gram23_run0_eq : (box30597_14_gram22_left.bind (run row30597Orientation.signs 32 0x70a8a087a7658063a6b163b1a061a6b0b1603120b0939043b1a232b1b361b261b061b16043b9b0939043b361b061637043b9a6757354b4a2b1a2a471b361a751a251a051a62163705370)) = box30597_14_gram23_run0 := by decide +kernel

private def box30597_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram23_run0.bind (run row30597Orientation.signs 5 0x70a8a087a7658063a6b1))).map Grid.toRows)
private def box30597_14_gram23_run32 : Option (Grid 12) := box30597_14_gram23_run32Rows.map Grid.ofRows
private theorem box30597_14_gram23_run32_eq : (box30597_14_gram23_run0.bind (run row30597Orientation.signs 5 0x70a8a087a7658063a6b1)) = box30597_14_gram23_run32 := by decide +kernel

private theorem box30597_14_gram23_run : box30597_14_gram22_left.bind (run row30597Orientation.signs 37 0x70a8a087a7658063a6b163b1a061a6b0b1603120b0939043b1a232b1b361b261b061b16043b9b0939043b361b061637043b9a6757354b4a2b1a2a471b361a751a251a051a62163705370) = box30597_14_gram23_run32 :=
  run_from_eq row30597Orientation.signs 32 5 0x70a8a087a7658063a6b163b1a061a6b0b1603120b0939043b1a232b1b361b261b061b16043b9b0939043b361b061637043b9a6757354b4a2b1a2a471b361a751a251a051a62163705370 box30597_14_gram23_run0_eq (box30597_14_gram23_run32_eq)

def box30597_14_gram23 : Tree 12 := .close 37 0x70a8a087a7658063a6b163b1a061a6b0b1603120b0939043b1a232b1b361b261b061b16043b9b0939043b361b061637043b9a6757354b4a2b1a2a471b361a751a251a051a62163705370
private theorem box30597_14_gram23_checked : box30597_14_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram23_run (by decide +kernel)

private def box30597_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram22_right.bind (run row30597Orientation.signs 32 0xb093b361b06190316370b160316073a891b7b0939043b1a263b1b761b261b370a370b760b16043b9b0939043b361637043b973a8b361b061a370637073a8b4a2b1a2a471a751a251a051a370))).map Grid.toRows)
private def box30597_14_gram24_run0 : Option (Grid 12) := box30597_14_gram24_run0Rows.map Grid.ofRows
private theorem box30597_14_gram24_run0_eq : (box30597_14_gram22_right.bind (run row30597Orientation.signs 32 0xb093b361b06190316370b160316073a891b7b0939043b1a263b1b761b261b370a370b760b16043b9b0939043b361637043b973a8b361b061a370637073a8b4a2b1a2a471a751a251a051a370)) = box30597_14_gram24_run0 := by decide +kernel

private def box30597_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram24_run0.bind (run row30597Orientation.signs 6 0xb093b361b06190316370b160))).map Grid.toRows)
private def box30597_14_gram24_run32 : Option (Grid 12) := box30597_14_gram24_run32Rows.map Grid.ofRows
private theorem box30597_14_gram24_run32_eq : (box30597_14_gram24_run0.bind (run row30597Orientation.signs 6 0xb093b361b06190316370b160)) = box30597_14_gram24_run32 := by decide +kernel

private theorem box30597_14_gram24_run : box30597_14_gram22_right.bind (run row30597Orientation.signs 38 0xb093b361b06190316370b160316073a891b7b0939043b1a263b1b761b261b370a370b760b16043b9b0939043b361637043b973a8b361b061a370637073a8b4a2b1a2a471a751a251a051a370) = box30597_14_gram24_run32 :=
  run_from_eq row30597Orientation.signs 32 6 0xb093b361b06190316370b160316073a891b7b0939043b1a263b1b761b261b370a370b760b16043b9b0939043b361637043b973a8b361b061a370637073a8b4a2b1a2a471a751a251a051a370 box30597_14_gram24_run0_eq (box30597_14_gram24_run32_eq)

def box30597_14_gram24 : Tree 12 := .close 38 0xb093b361b06190316370b160316073a891b7b0939043b1a263b1b761b261b370a370b760b16043b9b0939043b361637043b973a8b361b061a370637073a8b4a2b1a2a471a751a251a051a370
private theorem box30597_14_gram24_checked : box30597_14_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram24_run (by decide +kernel)

def box30597_14_gram22 : Tree 12 := .split 32 0x73545370735463715370635073545370976473544071a451b3215370312064754275407573545471a75153703270b1a27152615270526052a251a05150215320 1 10 (138165654343981) box30597_14_gram23 box30597_14_gram24
private theorem box30597_14_gram22_checked : box30597_14_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram22_run box30597_14_gram22_left_eq box30597_14_gram22_right_eq box30597_14_gram23_checked box30597_14_gram24_checked

def box30597_14_gram20 : Tree 12 := .split 0 0x0 1 2 (128019592275486) box30597_14_gram21 box30597_14_gram22
private theorem box30597_14_gram20_checked : box30597_14_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram20_run box30597_14_gram20_left_eq box30597_14_gram20_right_eq box30597_14_gram21_checked box30597_14_gram22_checked

def box30597_14_gram16 : Tree 12 := .split 8 0x645254713270b0627152705260525021 1 10 (130258569077478) box30597_14_gram17 box30597_14_gram20
private theorem box30597_14_gram16_checked : box30597_14_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram16_run box30597_14_gram16_left_eq box30597_14_gram16_right_eq box30597_14_gram17_checked box30597_14_gram20_checked

private def box30597_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram15_right.bind (run row30597Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box30597_14_gram25_run0 : Option (Grid 12) := box30597_14_gram25_run0Rows.map Grid.ofRows
private theorem box30597_14_gram25_run0_eq : (box30597_14_gram15_right.bind (run row30597Orientation.signs 2 0x31203210)) = box30597_14_gram25_run0 := by decide +kernel

private theorem box30597_14_gram25_run : box30597_14_gram15_right.bind (run row30597Orientation.signs 2 0x31203210) = box30597_14_gram25_run0 :=
  box30597_14_gram25_run0_eq

private def box30597_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram25_run0 0 0 1 10 (130258569077478) false).map Grid.toRows)
private def box30597_14_gram25_left : Option (Grid 12) := box30597_14_gram25_leftRows.map Grid.ofRows
private theorem box30597_14_gram25_left_eq : splitChild? row30597Orientation.signs box30597_14_gram25_run0 0 0 1 10 (130258569077478) false = box30597_14_gram25_left := by decide +kernel

private def box30597_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram25_run0 0 0 1 10 (130258569077478) true).map Grid.toRows)
private def box30597_14_gram25_right : Option (Grid 12) := box30597_14_gram25_rightRows.map Grid.ofRows
private theorem box30597_14_gram25_right_eq : splitChild? row30597Orientation.signs box30597_14_gram25_run0 0 0 1 10 (130258569077478) true = box30597_14_gram25_right := by decide +kernel

private def box30597_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram25_left.bind (run row30597Orientation.signs 1 0xa621))).map Grid.toRows)
private def box30597_14_gram26_run0 : Option (Grid 12) := box30597_14_gram26_run0Rows.map Grid.ofRows
private theorem box30597_14_gram26_run0_eq : (box30597_14_gram25_left.bind (run row30597Orientation.signs 1 0xa621)) = box30597_14_gram26_run0 := by decide +kernel

private theorem box30597_14_gram26_run : box30597_14_gram25_left.bind (run row30597Orientation.signs 1 0xa621) = box30597_14_gram26_run0 :=
  box30597_14_gram26_run0_eq

private def box30597_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram26_run0 0 0 1 2 (154244781890530) false).map Grid.toRows)
private def box30597_14_gram26_left : Option (Grid 12) := box30597_14_gram26_leftRows.map Grid.ofRows
private theorem box30597_14_gram26_left_eq : splitChild? row30597Orientation.signs box30597_14_gram26_run0 0 0 1 2 (154244781890530) false = box30597_14_gram26_left := by decide +kernel

private def box30597_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram26_run0 0 0 1 2 (154244781890530) true).map Grid.toRows)
private def box30597_14_gram26_right : Option (Grid 12) := box30597_14_gram26_rightRows.map Grid.ofRows
private theorem box30597_14_gram26_right_eq : splitChild? row30597Orientation.signs box30597_14_gram26_run0 0 0 1 2 (154244781890530) true = box30597_14_gram26_right := by decide +kernel

private def box30597_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram26_left.bind (run row30597Orientation.signs 32 0x73545370735453707354b371b76153707354b1a2637153703170a2657354a451405153703120a67573545471a751537032707320632053107152615270526052a0515021))).map Grid.toRows)
private def box30597_14_gram27_run0 : Option (Grid 12) := box30597_14_gram27_run0Rows.map Grid.ofRows
private theorem box30597_14_gram27_run0_eq : (box30597_14_gram26_left.bind (run row30597Orientation.signs 32 0x73545370735453707354b371b76153707354b1a2637153703170a2657354a451405153703120a67573545471a751537032707320632053107152615270526052a0515021)) = box30597_14_gram27_run0 := by decide +kernel

private def box30597_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram27_run0.bind (run row30597Orientation.signs 2 0x73545370))).map Grid.toRows)
private def box30597_14_gram27_run32 : Option (Grid 12) := box30597_14_gram27_run32Rows.map Grid.ofRows
private theorem box30597_14_gram27_run32_eq : (box30597_14_gram27_run0.bind (run row30597Orientation.signs 2 0x73545370)) = box30597_14_gram27_run32 := by decide +kernel

private theorem box30597_14_gram27_run : box30597_14_gram26_left.bind (run row30597Orientation.signs 34 0x73545370735453707354b371b76153707354b1a2637153703170a2657354a451405153703120a67573545471a751537032707320632053107152615270526052a0515021) = box30597_14_gram27_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0x73545370735453707354b371b76153707354b1a2637153703170a2657354a451405153703120a67573545471a751537032707320632053107152615270526052a0515021 box30597_14_gram27_run0_eq (box30597_14_gram27_run32_eq)

private def box30597_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram27_run32 0 0 1 10 (122351483810975) false).map Grid.toRows)
private def box30597_14_gram27_left : Option (Grid 12) := box30597_14_gram27_leftRows.map Grid.ofRows
private theorem box30597_14_gram27_left_eq : splitChild? row30597Orientation.signs box30597_14_gram27_run32 0 0 1 10 (122351483810975) false = box30597_14_gram27_left := by decide +kernel

private def box30597_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram27_run32 0 0 1 10 (122351483810975) true).map Grid.toRows)
private def box30597_14_gram27_right : Option (Grid 12) := box30597_14_gram27_rightRows.map Grid.ofRows
private theorem box30597_14_gram27_right_eq : splitChild? row30597Orientation.signs box30597_14_gram27_run32 0 0 1 10 (122351483810975) true = box30597_14_gram27_right := by decide +kernel

private def box30597_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram27_left.bind (run row30597Orientation.signs 12 0xb36163703170735453707354b1a2a471a751a451a2515370))).map Grid.toRows)
private def box30597_14_gram28_run0 : Option (Grid 12) := box30597_14_gram28_run0Rows.map Grid.ofRows
private theorem box30597_14_gram28_run0_eq : (box30597_14_gram27_left.bind (run row30597Orientation.signs 12 0xb36163703170735453707354b1a2a471a751a451a2515370)) = box30597_14_gram28_run0 := by decide +kernel

private theorem box30597_14_gram28_run : box30597_14_gram27_left.bind (run row30597Orientation.signs 12 0xb36163703170735453707354b1a2a471a751a451a2515370) = box30597_14_gram28_run0 :=
  box30597_14_gram28_run0_eq

private def box30597_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram28_run0 0 0 1 2 (147688484486769) false).map Grid.toRows)
private def box30597_14_gram28_left : Option (Grid 12) := box30597_14_gram28_leftRows.map Grid.ofRows
private theorem box30597_14_gram28_left_eq : splitChild? row30597Orientation.signs box30597_14_gram28_run0 0 0 1 2 (147688484486769) false = box30597_14_gram28_left := by decide +kernel

private def box30597_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram28_run0 0 0 1 2 (147688484486769) true).map Grid.toRows)
private def box30597_14_gram28_right : Option (Grid 12) := box30597_14_gram28_rightRows.map Grid.ofRows
private theorem box30597_14_gram28_right_eq : splitChild? row30597Orientation.signs box30597_14_gram28_run0 0 0 1 2 (147688484486769) true = box30597_14_gram28_right := by decide +kernel

private def box30597_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram28_left.bind (run row30597Orientation.signs 32 0xb093b361b06190416370b160316063ba91b7a67597b47354b0939043b4a2b1a2a47154714071b761b361b261b061a751a37063705370317043b9b4a2b1a2715261527052605242a1a251a0515021))).map Grid.toRows)
private def box30597_14_gram29_run0 : Option (Grid 12) := box30597_14_gram29_run0Rows.map Grid.ofRows
private theorem box30597_14_gram29_run0_eq : (box30597_14_gram28_left.bind (run row30597Orientation.signs 32 0xb093b361b06190416370b160316063ba91b7a67597b47354b0939043b4a2b1a2a47154714071b761b361b261b061a751a37063705370317043b9b4a2b1a2715261527052605242a1a251a0515021)) = box30597_14_gram29_run0 := by decide +kernel

private def box30597_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram29_run0.bind (run row30597Orientation.signs 7 0xb093b361b06190416370b1603160))).map Grid.toRows)
private def box30597_14_gram29_run32 : Option (Grid 12) := box30597_14_gram29_run32Rows.map Grid.ofRows
private theorem box30597_14_gram29_run32_eq : (box30597_14_gram29_run0.bind (run row30597Orientation.signs 7 0xb093b361b06190416370b1603160)) = box30597_14_gram29_run32 := by decide +kernel

private theorem box30597_14_gram29_run : box30597_14_gram28_left.bind (run row30597Orientation.signs 39 0xb093b361b06190416370b160316063ba91b7a67597b47354b0939043b4a2b1a2a47154714071b761b361b261b061a751a37063705370317043b9b4a2b1a2715261527052605242a1a251a0515021) = box30597_14_gram29_run32 :=
  run_from_eq row30597Orientation.signs 32 7 0xb093b361b06190416370b160316063ba91b7a67597b47354b0939043b4a2b1a2a47154714071b761b361b261b061a751a37063705370317043b9b4a2b1a2715261527052605242a1a251a0515021 box30597_14_gram29_run0_eq (box30597_14_gram29_run32_eq)

def box30597_14_gram29 : Tree 12 := .close 39 0xb093b361b06190416370b160316063ba91b7a67597b47354b0939043b4a2b1a2a47154714071b761b361b261b061a751a37063705370317043b9b4a2b1a2715261527052605242a1a251a0515021
private theorem box30597_14_gram29_checked : box30597_14_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram29_run (by decide +kernel)

private def box30597_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram28_right.bind (run row30597Orientation.signs 26 0xb0939043b371b061312032ba43b973a8b276b4a2a471b3714071b761a751a370b1a2715261527052605242a1a251a05140515021))).map Grid.toRows)
private def box30597_14_gram30_run0 : Option (Grid 12) := box30597_14_gram30_run0Rows.map Grid.ofRows
private theorem box30597_14_gram30_run0_eq : (box30597_14_gram28_right.bind (run row30597Orientation.signs 26 0xb0939043b371b061312032ba43b973a8b276b4a2a471b3714071b761a751a370b1a2715261527052605242a1a251a05140515021)) = box30597_14_gram30_run0 := by decide +kernel

private theorem box30597_14_gram30_run : box30597_14_gram28_right.bind (run row30597Orientation.signs 26 0xb0939043b371b061312032ba43b973a8b276b4a2a471b3714071b761a751a370b1a2715261527052605242a1a251a05140515021) = box30597_14_gram30_run0 :=
  box30597_14_gram30_run0_eq

def box30597_14_gram30 : Tree 12 := .close 26 0xb0939043b371b061312032ba43b973a8b276b4a2a471b3714071b761a751a370b1a2715261527052605242a1a251a05140515021
private theorem box30597_14_gram30_checked : box30597_14_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram30_run (by decide +kernel)

def box30597_14_gram28 : Tree 12 := .split 12 0xb36163703170735453707354b1a2a471a751a451a2515370 1 2 (147688484486769) box30597_14_gram29 box30597_14_gram30
private theorem box30597_14_gram28_checked : box30597_14_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram28_run box30597_14_gram28_left_eq box30597_14_gram28_right_eq box30597_14_gram29_checked box30597_14_gram30_checked

private def box30597_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram27_right.bind (run row30597Orientation.signs 32 0xa6b0a610a0b6b0939043b371b761b0614031b160316073a8b093904363b1b371b761a37063703170b16043b973a8b093904373b1b371a370317043b973a8b371a370317073a8a37073a8b761b061a37073a8b4a2b1a242a1a471a061a751a251a051a370))).map Grid.toRows)
private def box30597_14_gram31_run0 : Option (Grid 12) := box30597_14_gram31_run0Rows.map Grid.ofRows
private theorem box30597_14_gram31_run0_eq : (box30597_14_gram27_right.bind (run row30597Orientation.signs 32 0xa6b0a610a0b6b0939043b371b761b0614031b160316073a8b093904363b1b371b761a37063703170b16043b973a8b093904373b1b371a370317043b973a8b371a370317073a8a37073a8b761b061a37073a8b4a2b1a242a1a471a061a751a251a051a370)) = box30597_14_gram31_run0 := by decide +kernel

private def box30597_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram31_run0.bind (run row30597Orientation.signs 18 0xa6b0a610a0b6b0939043b371b761b0614031b160316073a8b093904363b1b371b761a370))).map Grid.toRows)
private def box30597_14_gram31_run32 : Option (Grid 12) := box30597_14_gram31_run32Rows.map Grid.ofRows
private theorem box30597_14_gram31_run32_eq : (box30597_14_gram31_run0.bind (run row30597Orientation.signs 18 0xa6b0a610a0b6b0939043b371b761b0614031b160316073a8b093904363b1b371b761a370)) = box30597_14_gram31_run32 := by decide +kernel

private theorem box30597_14_gram31_run : box30597_14_gram27_right.bind (run row30597Orientation.signs 50 0xa6b0a610a0b6b0939043b371b761b0614031b160316073a8b093904363b1b371b761a37063703170b16043b973a8b093904373b1b371a370317043b973a8b371a370317073a8a37073a8b761b061a37073a8b4a2b1a242a1a471a061a751a251a051a370) = box30597_14_gram31_run32 :=
  run_from_eq row30597Orientation.signs 32 18 0xa6b0a610a0b6b0939043b371b761b0614031b160316073a8b093904363b1b371b761a37063703170b16043b973a8b093904373b1b371a370317043b973a8b371a370317073a8a37073a8b761b061a37073a8b4a2b1a242a1a471a061a751a251a051a370 box30597_14_gram31_run0_eq (box30597_14_gram31_run32_eq)

def box30597_14_gram31 : Tree 12 := .close 50 0xa6b0a610a0b6b0939043b371b761b0614031b160316073a8b093904363b1b371b761a37063703170b16043b973a8b093904373b1b371a370317043b973a8b371a370317073a8a37073a8b761b061a37073a8b4a2b1a242a1a471a061a751a251a051a370
private theorem box30597_14_gram31_checked : box30597_14_gram31.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram31_run (by decide +kernel)

def box30597_14_gram27 : Tree 12 := .split 34 0x73545370735453707354b371b76153707354b1a2637153703170a2657354a451405153703120a67573545471a751537032707320632053107152615270526052a0515021 1 10 (122351483810975) box30597_14_gram28 box30597_14_gram31
private theorem box30597_14_gram27_checked : box30597_14_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram27_run box30597_14_gram27_left_eq box30597_14_gram27_right_eq box30597_14_gram28_checked box30597_14_gram31_checked

private def box30597_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram26_right.bind (run row30597Orientation.signs 32 0x70b6b076b0939043b37143717361b7314031316063b1b3716370317063ba73a873b1b371b761a370317073a8b1a26351a370537073a8a265a061a370a67573545471a751537073205310321061757152615270526052a0515021))).map Grid.toRows)
private def box30597_14_gram32_run0 : Option (Grid 12) := box30597_14_gram32_run0Rows.map Grid.ofRows
private theorem box30597_14_gram32_run0_eq : (box30597_14_gram26_right.bind (run row30597Orientation.signs 32 0x70b6b076b0939043b37143717361b7314031316063b1b3716370317063ba73a873b1b371b761a370317073a8b1a26351a370537073a8a265a061a370a67573545471a751537073205310321061757152615270526052a0515021)) = box30597_14_gram32_run0 := by decide +kernel

private def box30597_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram32_run0.bind (run row30597Orientation.signs 13 0x70b6b076b0939043b37143717361b7314031316063b1b3716370))).map Grid.toRows)
private def box30597_14_gram32_run32 : Option (Grid 12) := box30597_14_gram32_run32Rows.map Grid.ofRows
private theorem box30597_14_gram32_run32_eq : (box30597_14_gram32_run0.bind (run row30597Orientation.signs 13 0x70b6b076b0939043b37143717361b7314031316063b1b3716370)) = box30597_14_gram32_run32 := by decide +kernel

private theorem box30597_14_gram32_run : box30597_14_gram26_right.bind (run row30597Orientation.signs 45 0x70b6b076b0939043b37143717361b7314031316063b1b3716370317063ba73a873b1b371b761a370317073a8b1a26351a370537073a8a265a061a370a67573545471a751537073205310321061757152615270526052a0515021) = box30597_14_gram32_run32 :=
  run_from_eq row30597Orientation.signs 32 13 0x70b6b076b0939043b37143717361b7314031316063b1b3716370317063ba73a873b1b371b761a370317073a8b1a26351a370537073a8a265a061a370a67573545471a751537073205310321061757152615270526052a0515021 box30597_14_gram32_run0_eq (box30597_14_gram32_run32_eq)

def box30597_14_gram32 : Tree 12 := .close 45 0x70b6b076b0939043b37143717361b7314031316063b1b3716370317063ba73a873b1b371b761a370317073a8b1a26351a370537073a8a265a061a370a67573545471a751537073205310321061757152615270526052a0515021
private theorem box30597_14_gram32_checked : box30597_14_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram32_run (by decide +kernel)

def box30597_14_gram26 : Tree 12 := .split 1 0xa621 1 2 (154244781890530) box30597_14_gram27 box30597_14_gram32
private theorem box30597_14_gram26_checked : box30597_14_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram26_run box30597_14_gram26_left_eq box30597_14_gram26_right_eq box30597_14_gram27_checked box30597_14_gram32_checked

private theorem box30597_14_gram33_run : box30597_14_gram25_right.bind (run row30597Orientation.signs 0 0x0) = box30597_14_gram25_right :=
  run_from_zero row30597Orientation.signs 0 box30597_14_gram25_right

private def box30597_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram25_right 0 0 1 2 (154244781890530) false).map Grid.toRows)
private def box30597_14_gram33_left : Option (Grid 12) := box30597_14_gram33_leftRows.map Grid.ofRows
private theorem box30597_14_gram33_left_eq : splitChild? row30597Orientation.signs box30597_14_gram25_right 0 0 1 2 (154244781890530) false = box30597_14_gram33_left := by decide +kernel

private def box30597_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram25_right 0 0 1 2 (154244781890530) true).map Grid.toRows)
private def box30597_14_gram33_right : Option (Grid 12) := box30597_14_gram33_rightRows.map Grid.ofRows
private theorem box30597_14_gram33_right_eq : splitChild? row30597Orientation.signs box30597_14_gram25_right 0 0 1 2 (154244781890530) true = box30597_14_gram33_right := by decide +kernel

private def box30597_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram33_left.bind (run row30597Orientation.signs 24 0x73a8a37073a8a37073a86351a370537073a8a370312073545471a75153703270732053107152615270526052a0515021))).map Grid.toRows)
private def box30597_14_gram34_run0 : Option (Grid 12) := box30597_14_gram34_run0Rows.map Grid.ofRows
private theorem box30597_14_gram34_run0_eq : (box30597_14_gram33_left.bind (run row30597Orientation.signs 24 0x73a8a37073a8a37073a86351a370537073a8a370312073545471a75153703270732053107152615270526052a0515021)) = box30597_14_gram34_run0 := by decide +kernel

private theorem box30597_14_gram34_run : box30597_14_gram33_left.bind (run row30597Orientation.signs 24 0x73a8a37073a8a37073a86351a370537073a8a370312073545471a75153703270732053107152615270526052a0515021) = box30597_14_gram34_run0 :=
  box30597_14_gram34_run0_eq

private def box30597_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram34_run0 0 0 1 10 (138165654343981) false).map Grid.toRows)
private def box30597_14_gram34_left : Option (Grid 12) := box30597_14_gram34_leftRows.map Grid.ofRows
private theorem box30597_14_gram34_left_eq : splitChild? row30597Orientation.signs box30597_14_gram34_run0 0 0 1 10 (138165654343981) false = box30597_14_gram34_left := by decide +kernel

private def box30597_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram34_run0 0 0 1 10 (138165654343981) true).map Grid.toRows)
private def box30597_14_gram34_right : Option (Grid 12) := box30597_14_gram34_rightRows.map Grid.ofRows
private theorem box30597_14_gram34_right_eq : splitChild? row30597Orientation.signs box30597_14_gram34_run0 0 0 1 10 (138165654343981) true = box30597_14_gram34_right := by decide +kernel

private def box30597_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram34_left.bind (run row30597Orientation.signs 30 0xb731b760316073a870b6b176b076b093904363b1b371a37143717361b7314031316073a863b1b371b761a370317073a8b1a2a751a251a051a3706370))).map Grid.toRows)
private def box30597_14_gram35_run0 : Option (Grid 12) := box30597_14_gram35_run0Rows.map Grid.ofRows
private theorem box30597_14_gram35_run0_eq : (box30597_14_gram34_left.bind (run row30597Orientation.signs 30 0xb731b760316073a870b6b176b076b093904363b1b371a37143717361b7314031316073a863b1b371b761a370317073a8b1a2a751a251a051a3706370)) = box30597_14_gram35_run0 := by decide +kernel

private theorem box30597_14_gram35_run : box30597_14_gram34_left.bind (run row30597Orientation.signs 30 0xb731b760316073a870b6b176b076b093904363b1b371a37143717361b7314031316073a863b1b371b761a370317073a8b1a2a751a251a051a3706370) = box30597_14_gram35_run0 :=
  box30597_14_gram35_run0_eq

def box30597_14_gram35 : Tree 12 := .close 30 0xb731b760316073a870b6b176b076b093904363b1b371a37143717361b7314031316073a863b1b371b761a370317073a8b1a2a751a251a051a3706370
private theorem box30597_14_gram35_checked : box30597_14_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram35_run (by decide +kernel)

private def box30597_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram34_right.bind (run row30597Orientation.signs 18 0xb173b16373b163b16371316073a863b1b371b761a3706370317073a8b1a2a751a251a051))).map Grid.toRows)
private def box30597_14_gram36_run0 : Option (Grid 12) := box30597_14_gram36_run0Rows.map Grid.ofRows
private theorem box30597_14_gram36_run0_eq : (box30597_14_gram34_right.bind (run row30597Orientation.signs 18 0xb173b16373b163b16371316073a863b1b371b761a3706370317073a8b1a2a751a251a051)) = box30597_14_gram36_run0 := by decide +kernel

private theorem box30597_14_gram36_run : box30597_14_gram34_right.bind (run row30597Orientation.signs 18 0xb173b16373b163b16371316073a863b1b371b761a3706370317073a8b1a2a751a251a051) = box30597_14_gram36_run0 :=
  box30597_14_gram36_run0_eq

def box30597_14_gram36 : Tree 12 := .close 18 0xb173b16373b163b16371316073a863b1b371b761a3706370317073a8b1a2a751a251a051
private theorem box30597_14_gram36_checked : box30597_14_gram36.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram36_run (by decide +kernel)

def box30597_14_gram34 : Tree 12 := .split 24 0x73a8a37073a8a37073a86351a370537073a8a370312073545471a75153703270732053107152615270526052a0515021 1 10 (138165654343981) box30597_14_gram35 box30597_14_gram36
private theorem box30597_14_gram34_checked : box30597_14_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram34_run box30597_14_gram34_left_eq box30597_14_gram34_right_eq box30597_14_gram35_checked box30597_14_gram36_checked

private def box30597_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram33_right.bind (run row30597Orientation.signs 32 0x621060baa0b6b083b871b371b8618061317073a881a78175a061a37085a7a67573545471b761a061a751a65153707320531032106175b1a27152615270526052a2515021))).map Grid.toRows)
private def box30597_14_gram37_run0 : Option (Grid 12) := box30597_14_gram37_run0Rows.map Grid.ofRows
private theorem box30597_14_gram37_run0_eq : (box30597_14_gram33_right.bind (run row30597Orientation.signs 32 0x621060baa0b6b083b871b371b8618061317073a881a78175a061a37085a7a67573545471b761a061a751a65153707320531032106175b1a27152615270526052a2515021)) = box30597_14_gram37_run0 := by decide +kernel

private def box30597_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram37_run0.bind (run row30597Orientation.signs 2 0x621060ba))).map Grid.toRows)
private def box30597_14_gram37_run32 : Option (Grid 12) := box30597_14_gram37_run32Rows.map Grid.ofRows
private theorem box30597_14_gram37_run32_eq : (box30597_14_gram37_run0.bind (run row30597Orientation.signs 2 0x621060ba)) = box30597_14_gram37_run32 := by decide +kernel

private theorem box30597_14_gram37_run : box30597_14_gram33_right.bind (run row30597Orientation.signs 34 0x621060baa0b6b083b871b371b8618061317073a881a78175a061a37085a7a67573545471b761a061a751a65153707320531032106175b1a27152615270526052a2515021) = box30597_14_gram37_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0x621060baa0b6b083b871b371b8618061317073a881a78175a061a37085a7a67573545471b761a061a751a65153707320531032106175b1a27152615270526052a2515021 box30597_14_gram37_run0_eq (box30597_14_gram37_run32_eq)

def box30597_14_gram37 : Tree 12 := .close 34 0x621060baa0b6b083b871b371b8618061317073a881a78175a061a37085a7a67573545471b761a061a751a65153707320531032106175b1a27152615270526052a2515021
private theorem box30597_14_gram37_checked : box30597_14_gram37.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram37_run (by decide +kernel)

def box30597_14_gram33 : Tree 12 := .split 0 0x0 1 2 (154244781890530) box30597_14_gram34 box30597_14_gram37
private theorem box30597_14_gram33_checked : box30597_14_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram33_run box30597_14_gram33_left_eq box30597_14_gram33_right_eq box30597_14_gram34_checked box30597_14_gram37_checked

def box30597_14_gram25 : Tree 12 := .split 2 0x31203210 1 10 (130258569077478) box30597_14_gram26 box30597_14_gram33
private theorem box30597_14_gram25_checked : box30597_14_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram25_run box30597_14_gram25_left_eq box30597_14_gram25_right_eq box30597_14_gram26_checked box30597_14_gram33_checked

def box30597_14_gram15 : Tree 12 := .split 0 0x0 1 2 (141132187083008) box30597_14_gram16 box30597_14_gram25
theorem box30597_14_gram15_checked : box30597_14_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram15_run box30597_14_gram15_left_eq box30597_14_gram15_right_eq box30597_14_gram16_checked box30597_14_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

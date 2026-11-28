module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.Bounds

/-! # Gram checks for row 30597 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30597_13_gram15_run : box30597_13_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_13_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_13_gram3_right

private def box30597_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram3_right 0 0 1 2 (142090523266954) false).map Grid.toRows)
private def box30597_13_gram15_left : Option (Grid 12) := box30597_13_gram15_leftRows.map Grid.ofRows
private theorem box30597_13_gram15_left_eq : splitChild? row30597Orientation.signs box30597_13_gram3_right 0 0 1 2 (142090523266954) false = box30597_13_gram15_left := by decide +kernel

private def box30597_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram3_right 0 0 1 2 (142090523266954) true).map Grid.toRows)
private def box30597_13_gram15_right : Option (Grid 12) := box30597_13_gram15_rightRows.map Grid.ofRows
private theorem box30597_13_gram15_right_eq : splitChild? row30597Orientation.signs box30597_13_gram3_right 0 0 1 2 (142090523266954) true = box30597_13_gram15_right := by decide +kernel

private def box30597_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram15_left.bind (run row30597Orientation.signs 9 0x6475645254713270b0627152705260525021))).map Grid.toRows)
private def box30597_13_gram16_run0 : Option (Grid 12) := box30597_13_gram16_run0Rows.map Grid.ofRows
private theorem box30597_13_gram16_run0_eq : (box30597_13_gram15_left.bind (run row30597Orientation.signs 9 0x6475645254713270b0627152705260525021)) = box30597_13_gram16_run0 := by decide +kernel

private theorem box30597_13_gram16_run : box30597_13_gram15_left.bind (run row30597Orientation.signs 9 0x6475645254713270b0627152705260525021) = box30597_13_gram16_run0 :=
  box30597_13_gram16_run0_eq

private def box30597_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram16_run0 0 0 1 10 (127834932702115) false).map Grid.toRows)
private def box30597_13_gram16_left : Option (Grid 12) := box30597_13_gram16_leftRows.map Grid.ofRows
private theorem box30597_13_gram16_left_eq : splitChild? row30597Orientation.signs box30597_13_gram16_run0 0 0 1 10 (127834932702115) false = box30597_13_gram16_left := by decide +kernel

private def box30597_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram16_run0 0 0 1 10 (127834932702115) true).map Grid.toRows)
private def box30597_13_gram16_right : Option (Grid 12) := box30597_13_gram16_rightRows.map Grid.ofRows
private theorem box30597_13_gram16_right_eq : splitChild? row30597Orientation.signs box30597_13_gram16_run0 0 0 1 10 (127834932702115) true = box30597_13_gram16_right := by decide +kernel

private def box30597_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram16_left.bind (run row30597Orientation.signs 8 0xa265a675a47542755471a75171a5a621))).map Grid.toRows)
private def box30597_13_gram17_run0 : Option (Grid 12) := box30597_13_gram17_run0Rows.map Grid.ofRows
private theorem box30597_13_gram17_run0_eq : (box30597_13_gram16_left.bind (run row30597Orientation.signs 8 0xa265a675a47542755471a75171a5a621)) = box30597_13_gram17_run0 := by decide +kernel

private theorem box30597_13_gram17_run : box30597_13_gram16_left.bind (run row30597Orientation.signs 8 0xa265a675a47542755471a75171a5a621) = box30597_13_gram17_run0 :=
  box30597_13_gram17_run0_eq

private def box30597_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram17_run0 0 0 1 2 (128839454078463) false).map Grid.toRows)
private def box30597_13_gram17_left : Option (Grid 12) := box30597_13_gram17_leftRows.map Grid.ofRows
private theorem box30597_13_gram17_left_eq : splitChild? row30597Orientation.signs box30597_13_gram17_run0 0 0 1 2 (128839454078463) false = box30597_13_gram17_left := by decide +kernel

private def box30597_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram17_run0 0 0 1 2 (128839454078463) true).map Grid.toRows)
private def box30597_13_gram17_right : Option (Grid 12) := box30597_13_gram17_rightRows.map Grid.ofRows
private theorem box30597_13_gram17_right_eq : splitChild? row30597Orientation.signs box30597_13_gram17_run0 0 0 1 2 (128839454078463) true = box30597_13_gram17_right := by decide +kernel

private def box30597_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram17_left.bind (run row30597Orientation.signs 32 0xb076b094b4a2b791b76197419041a4219140421040b991b797b4b094b4a2b1a2b761b261b061904191b7407664754275a26597b4b4a2b1a2a4715471b761a751a621a265b1a27152615270526052a6215021))).map Grid.toRows)
private def box30597_13_gram18_run0 : Option (Grid 12) := box30597_13_gram18_run0Rows.map Grid.ofRows
private theorem box30597_13_gram18_run0_eq : (box30597_13_gram17_left.bind (run row30597Orientation.signs 32 0xb076b094b4a2b791b76197419041a4219140421040b991b797b4b094b4a2b1a2b761b261b061904191b7407664754275a26597b4b4a2b1a2a4715471b761a751a621a265b1a27152615270526052a6215021)) = box30597_13_gram18_run0 := by decide +kernel

private def box30597_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram18_run0.bind (run row30597Orientation.signs 9 0xb076b094b4a2b791b76197419041a4219140))).map Grid.toRows)
private def box30597_13_gram18_run32 : Option (Grid 12) := box30597_13_gram18_run32Rows.map Grid.ofRows
private theorem box30597_13_gram18_run32_eq : (box30597_13_gram18_run0.bind (run row30597Orientation.signs 9 0xb076b094b4a2b791b76197419041a4219140)) = box30597_13_gram18_run32 := by decide +kernel

private theorem box30597_13_gram18_run : box30597_13_gram17_left.bind (run row30597Orientation.signs 41 0xb076b094b4a2b791b76197419041a4219140421040b991b797b4b094b4a2b1a2b761b261b061904191b7407664754275a26597b4b4a2b1a2a4715471b761a751a621a265b1a27152615270526052a6215021) = box30597_13_gram18_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0xb076b094b4a2b791b76197419041a4219140421040b991b797b4b094b4a2b1a2b761b261b061904191b7407664754275a26597b4b4a2b1a2a4715471b761a751a621a265b1a27152615270526052a6215021 box30597_13_gram18_run0_eq (box30597_13_gram18_run32_eq)

def box30597_13_gram18 : Tree 12 := .close 41 0xb076b094b4a2b791b76197419041a4219140421040b991b797b4b094b4a2b1a2b761b261b061904191b7407664754275a26597b4b4a2b1a2a4715471b761a751a621a265b1a27152615270526052a6215021
private theorem box30597_13_gram18_checked : box30597_13_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram18_run (by decide +kernel)

private def box30597_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram17_right.bind (run row30597Orientation.signs 32 0xa210a0b6a265b0939043a6b1b361b16043b9b0939043b361637043b97354b361637053707354b321632153707354b4a2b1a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071b061a751b32132704076b1a27152615270526052a051502131203210))).map Grid.toRows)
private def box30597_13_gram19_run0 : Option (Grid 12) := box30597_13_gram19_run0Rows.map Grid.ofRows
private theorem box30597_13_gram19_run0_eq : (box30597_13_gram17_right.bind (run row30597Orientation.signs 32 0xa210a0b6a265b0939043a6b1b361b16043b9b0939043b361637043b97354b361637053707354b321632153707354b4a2b1a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071b061a751b32132704076b1a27152615270526052a051502131203210)) = box30597_13_gram19_run0 := by decide +kernel

private def box30597_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram19_run0.bind (run row30597Orientation.signs 24 0xa210a0b6a265b0939043a6b1b361b16043b9b0939043b361637043b97354b361637053707354b321632153707354b4a2))).map Grid.toRows)
private def box30597_13_gram19_run32 : Option (Grid 12) := box30597_13_gram19_run32Rows.map Grid.ofRows
private theorem box30597_13_gram19_run32_eq : (box30597_13_gram19_run0.bind (run row30597Orientation.signs 24 0xa210a0b6a265b0939043a6b1b361b16043b9b0939043b361637043b97354b361637053707354b321632153707354b4a2)) = box30597_13_gram19_run32 := by decide +kernel

private theorem box30597_13_gram19_run : box30597_13_gram17_right.bind (run row30597Orientation.signs 56 0xa210a0b6a265b0939043a6b1b361b16043b9b0939043b361637043b97354b361637053707354b321632153707354b4a2b1a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071b061a751b32132704076b1a27152615270526052a051502131203210) = box30597_13_gram19_run32 :=
  run_from_eq row30597Orientation.signs 32 24 0xa210a0b6a265b0939043a6b1b361b16043b9b0939043b361637043b97354b361637053707354b321632153707354b4a2b1a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071b061a751b32132704076b1a27152615270526052a051502131203210 box30597_13_gram19_run0_eq (box30597_13_gram19_run32_eq)

def box30597_13_gram19 : Tree 12 := .close 56 0xa210a0b6a265b0939043a6b1b361b16043b9b0939043b361637043b97354b361637053707354b321632153707354b4a2b1a2637163515370a265735453405320312043b94076a67564754275b4a2a47154714071b061a751b32132704076b1a27152615270526052a051502131203210
private theorem box30597_13_gram19_checked : box30597_13_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram19_run (by decide +kernel)

def box30597_13_gram17 : Tree 12 := .split 8 0xa265a675a47542755471a75171a5a621 1 2 (128839454078463) box30597_13_gram18 box30597_13_gram19
private theorem box30597_13_gram17_checked : box30597_13_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram17_run box30597_13_gram17_left_eq box30597_13_gram17_right_eq box30597_13_gram18_checked box30597_13_gram19_checked

private theorem box30597_13_gram20_run : box30597_13_gram16_right.bind (run row30597Orientation.signs 0 0x0) = box30597_13_gram16_right :=
  run_from_zero row30597Orientation.signs 0 box30597_13_gram16_right

private def box30597_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram16_right 0 0 1 2 (128839454078463) false).map Grid.toRows)
private def box30597_13_gram20_left : Option (Grid 12) := box30597_13_gram20_leftRows.map Grid.ofRows
private theorem box30597_13_gram20_left_eq : splitChild? row30597Orientation.signs box30597_13_gram16_right 0 0 1 2 (128839454078463) false = box30597_13_gram20_left := by decide +kernel

private def box30597_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram16_right 0 0 1 2 (128839454078463) true).map Grid.toRows)
private def box30597_13_gram20_right : Option (Grid 12) := box30597_13_gram20_rightRows.map Grid.ofRows
private theorem box30597_13_gram20_right_eq : splitChild? row30597Orientation.signs box30597_13_gram16_right 0 0 1 2 (128839454078463) true = box30597_13_gram20_right := by decide +kernel

private def box30597_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram20_left.bind (run row30597Orientation.signs 32 0x40b9b0619041b16040b9b093b3619041637040b97354b0939041b32163215370635091b77354b1a2b761b261b06153707354b4a2b1a2b261537097647354b1a2b26153203120407664754275b1a2a47154713270a475a765a2657152615270526052a6215021))).map Grid.toRows)
private def box30597_13_gram21_run0 : Option (Grid 12) := box30597_13_gram21_run0Rows.map Grid.ofRows
private theorem box30597_13_gram21_run0_eq : (box30597_13_gram20_left.bind (run row30597Orientation.signs 32 0x40b9b0619041b16040b9b093b3619041637040b97354b0939041b32163215370635091b77354b1a2b761b261b06153707354b4a2b1a2b261537097647354b1a2b26153203120407664754275b1a2a47154713270a475a765a2657152615270526052a6215021)) = box30597_13_gram21_run0 := by decide +kernel

private def box30597_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram21_run0.bind (run row30597Orientation.signs 19 0x40b9b0619041b16040b9b093b3619041637040b97354b0939041b32163215370635091b77354))).map Grid.toRows)
private def box30597_13_gram21_run32 : Option (Grid 12) := box30597_13_gram21_run32Rows.map Grid.ofRows
private theorem box30597_13_gram21_run32_eq : (box30597_13_gram21_run0.bind (run row30597Orientation.signs 19 0x40b9b0619041b16040b9b093b3619041637040b97354b0939041b32163215370635091b77354)) = box30597_13_gram21_run32 := by decide +kernel

private theorem box30597_13_gram21_run : box30597_13_gram20_left.bind (run row30597Orientation.signs 51 0x40b9b0619041b16040b9b093b3619041637040b97354b0939041b32163215370635091b77354b1a2b761b261b06153707354b4a2b1a2b261537097647354b1a2b26153203120407664754275b1a2a47154713270a475a765a2657152615270526052a6215021) = box30597_13_gram21_run32 :=
  run_from_eq row30597Orientation.signs 32 19 0x40b9b0619041b16040b9b093b3619041637040b97354b0939041b32163215370635091b77354b1a2b761b261b06153707354b4a2b1a2b261537097647354b1a2b26153203120407664754275b1a2a47154713270a475a765a2657152615270526052a6215021 box30597_13_gram21_run0_eq (box30597_13_gram21_run32_eq)

def box30597_13_gram21 : Tree 12 := .close 51 0x40b9b0619041b16040b9b093b3619041637040b97354b0939041b32163215370635091b77354b1a2b761b261b06153707354b4a2b1a2b261537097647354b1a2b26153203120407664754275b1a2a47154713270a475a765a2657152615270526052a6215021
private theorem box30597_13_gram21_checked : box30597_13_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram21_run (by decide +kernel)

private def box30597_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram20_right.bind (run row30597Orientation.signs 32 0x73545370735453707354537073545370735453707354637153706350735453707354a451b321537031204275735454714071a7515370327053204076b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_13_gram22_run0 : Option (Grid 12) := box30597_13_gram22_run0Rows.map Grid.ofRows
private theorem box30597_13_gram22_run0_eq : (box30597_13_gram20_right.bind (run row30597Orientation.signs 32 0x73545370735453707354537073545370735453707354637153706350735453707354a451b321537031204275735454714071a7515370327053204076b1a27152615270526052a251a0515021)) = box30597_13_gram22_run0 := by decide +kernel

private def box30597_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram22_run0.bind (run row30597Orientation.signs 6 0x735453707354537073545370))).map Grid.toRows)
private def box30597_13_gram22_run32 : Option (Grid 12) := box30597_13_gram22_run32Rows.map Grid.ofRows
private theorem box30597_13_gram22_run32_eq : (box30597_13_gram22_run0.bind (run row30597Orientation.signs 6 0x735453707354537073545370)) = box30597_13_gram22_run32 := by decide +kernel

private theorem box30597_13_gram22_run : box30597_13_gram20_right.bind (run row30597Orientation.signs 38 0x73545370735453707354537073545370735453707354637153706350735453707354a451b321537031204275735454714071a7515370327053204076b1a27152615270526052a251a0515021) = box30597_13_gram22_run32 :=
  run_from_eq row30597Orientation.signs 32 6 0x73545370735453707354537073545370735453707354637153706350735453707354a451b321537031204275735454714071a7515370327053204076b1a27152615270526052a251a0515021 box30597_13_gram22_run0_eq (box30597_13_gram22_run32_eq)

private def box30597_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram22_run32 0 0 1 10 (135947438015461) false).map Grid.toRows)
private def box30597_13_gram22_left : Option (Grid 12) := box30597_13_gram22_leftRows.map Grid.ofRows
private theorem box30597_13_gram22_left_eq : splitChild? row30597Orientation.signs box30597_13_gram22_run32 0 0 1 10 (135947438015461) false = box30597_13_gram22_left := by decide +kernel

private def box30597_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram22_run32 0 0 1 10 (135947438015461) true).map Grid.toRows)
private def box30597_13_gram22_right : Option (Grid 12) := box30597_13_gram22_rightRows.map Grid.ofRows
private theorem box30597_13_gram22_right_eq : splitChild? row30597Orientation.signs box30597_13_gram22_run32 0 0 1 10 (135947438015461) true = box30597_13_gram22_right := by decide +kernel

private def box30597_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram22_left.bind (run row30597Orientation.signs 29 0xb162b2a1b16061a5b0939043b1a2b261a6b0b370b760b16043b9b0939043b361b061637043b97354b4a2b1a2a471b361a751a251a05163705370))).map Grid.toRows)
private def box30597_13_gram23_run0 : Option (Grid 12) := box30597_13_gram23_run0Rows.map Grid.ofRows
private theorem box30597_13_gram23_run0_eq : (box30597_13_gram22_left.bind (run row30597Orientation.signs 29 0xb162b2a1b16061a5b0939043b1a2b261a6b0b370b760b16043b9b0939043b361b061637043b97354b4a2b1a2a471b361a751a251a05163705370)) = box30597_13_gram23_run0 := by decide +kernel

private theorem box30597_13_gram23_run : box30597_13_gram22_left.bind (run row30597Orientation.signs 29 0xb162b2a1b16061a5b0939043b1a2b261a6b0b370b760b16043b9b0939043b361b061637043b97354b4a2b1a2a471b361a751a251a05163705370) = box30597_13_gram23_run0 :=
  box30597_13_gram23_run0_eq

def box30597_13_gram23 : Tree 12 := .close 29 0xb162b2a1b16061a5b0939043b1a2b261a6b0b370b760b16043b9b0939043b361b061637043b97354b4a2b1a2a471b361a751a251a05163705370
private theorem box30597_13_gram23_checked : box30597_13_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram23_run (by decide +kernel)

private def box30597_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram22_right.bind (run row30597Orientation.signs 28 0xb1a2b162b2a1b261b160b0939043b37043b973a8b0939043b761b361b061a370637043b973a8b4a2b1a2a471b361a751a251a051a3706370))).map Grid.toRows)
private def box30597_13_gram24_run0 : Option (Grid 12) := box30597_13_gram24_run0Rows.map Grid.ofRows
private theorem box30597_13_gram24_run0_eq : (box30597_13_gram22_right.bind (run row30597Orientation.signs 28 0xb1a2b162b2a1b261b160b0939043b37043b973a8b0939043b761b361b061a370637043b973a8b4a2b1a2a471b361a751a251a051a3706370)) = box30597_13_gram24_run0 := by decide +kernel

private theorem box30597_13_gram24_run : box30597_13_gram22_right.bind (run row30597Orientation.signs 28 0xb1a2b162b2a1b261b160b0939043b37043b973a8b0939043b761b361b061a370637043b973a8b4a2b1a2a471b361a751a251a051a3706370) = box30597_13_gram24_run0 :=
  box30597_13_gram24_run0_eq

def box30597_13_gram24 : Tree 12 := .close 28 0xb1a2b162b2a1b261b160b0939043b37043b973a8b0939043b761b361b061a370637043b973a8b4a2b1a2a471b361a751a251a051a3706370
private theorem box30597_13_gram24_checked : box30597_13_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram24_run (by decide +kernel)

def box30597_13_gram22 : Tree 12 := .split 38 0x73545370735453707354537073545370735453707354637153706350735453707354a451b321537031204275735454714071a7515370327053204076b1a27152615270526052a251a0515021 1 10 (135947438015461) box30597_13_gram23 box30597_13_gram24
private theorem box30597_13_gram22_checked : box30597_13_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram22_run box30597_13_gram22_left_eq box30597_13_gram22_right_eq box30597_13_gram23_checked box30597_13_gram24_checked

def box30597_13_gram20 : Tree 12 := .split 0 0x0 1 2 (128839454078463) box30597_13_gram21 box30597_13_gram22
private theorem box30597_13_gram20_checked : box30597_13_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram20_run box30597_13_gram20_left_eq box30597_13_gram20_right_eq box30597_13_gram21_checked box30597_13_gram22_checked

def box30597_13_gram16 : Tree 12 := .split 9 0x6475645254713270b0627152705260525021 1 10 (127834932702115) box30597_13_gram17 box30597_13_gram20
private theorem box30597_13_gram16_checked : box30597_13_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram16_run box30597_13_gram16_left_eq box30597_13_gram16_right_eq box30597_13_gram17_checked box30597_13_gram20_checked

private def box30597_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram15_right.bind (run row30597Orientation.signs 1 0x3120))).map Grid.toRows)
private def box30597_13_gram25_run0 : Option (Grid 12) := box30597_13_gram25_run0Rows.map Grid.ofRows
private theorem box30597_13_gram25_run0_eq : (box30597_13_gram15_right.bind (run row30597Orientation.signs 1 0x3120)) = box30597_13_gram25_run0 := by decide +kernel

private theorem box30597_13_gram25_run : box30597_13_gram15_right.bind (run row30597Orientation.signs 1 0x3120) = box30597_13_gram25_run0 :=
  box30597_13_gram25_run0_eq

private def box30597_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram25_run0 0 0 1 10 (127834932702115) false).map Grid.toRows)
private def box30597_13_gram25_left : Option (Grid 12) := box30597_13_gram25_leftRows.map Grid.ofRows
private theorem box30597_13_gram25_left_eq : splitChild? row30597Orientation.signs box30597_13_gram25_run0 0 0 1 10 (127834932702115) false = box30597_13_gram25_left := by decide +kernel

private def box30597_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram25_run0 0 0 1 10 (127834932702115) true).map Grid.toRows)
private def box30597_13_gram25_right : Option (Grid 12) := box30597_13_gram25_rightRows.map Grid.ofRows
private theorem box30597_13_gram25_right_eq : splitChild? row30597Orientation.signs box30597_13_gram25_run0 0 0 1 10 (127834932702115) true = box30597_13_gram25_right := by decide +kernel

private def box30597_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram25_left.bind (run row30597Orientation.signs 1 0xa621))).map Grid.toRows)
private def box30597_13_gram26_run0 : Option (Grid 12) := box30597_13_gram26_run0Rows.map Grid.ofRows
private theorem box30597_13_gram26_run0_eq : (box30597_13_gram25_left.bind (run row30597Orientation.signs 1 0xa621)) = box30597_13_gram26_run0 := by decide +kernel

private theorem box30597_13_gram26_run : box30597_13_gram25_left.bind (run row30597Orientation.signs 1 0xa621) = box30597_13_gram26_run0 :=
  box30597_13_gram26_run0_eq

private def box30597_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram26_run0 0 0 1 2 (155341592455445) false).map Grid.toRows)
private def box30597_13_gram26_left : Option (Grid 12) := box30597_13_gram26_leftRows.map Grid.ofRows
private theorem box30597_13_gram26_left_eq : splitChild? row30597Orientation.signs box30597_13_gram26_run0 0 0 1 2 (155341592455445) false = box30597_13_gram26_left := by decide +kernel

private def box30597_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram26_run0 0 0 1 2 (155341592455445) true).map Grid.toRows)
private def box30597_13_gram26_right : Option (Grid 12) := box30597_13_gram26_rightRows.map Grid.ofRows
private theorem box30597_13_gram26_right_eq : splitChild? row30597Orientation.signs box30597_13_gram26_run0 0 0 1 2 (155341592455445) true = box30597_13_gram26_right := by decide +kernel

private def box30597_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram26_left.bind (run row30597Orientation.signs 32 0x7354537073545370735453707354537073545370735463716351537031707354a061a45153703120a67573545471a7515370327053107152615270526052a0515021))).map Grid.toRows)
private def box30597_13_gram27_run0 : Option (Grid 12) := box30597_13_gram27_run0Rows.map Grid.ofRows
private theorem box30597_13_gram27_run0_eq : (box30597_13_gram26_left.bind (run row30597Orientation.signs 32 0x7354537073545370735453707354537073545370735463716351537031707354a061a45153703120a67573545471a7515370327053107152615270526052a0515021)) = box30597_13_gram27_run0 := by decide +kernel

private def box30597_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram27_run0.bind (run row30597Orientation.signs 1 0x7354))).map Grid.toRows)
private def box30597_13_gram27_run32 : Option (Grid 12) := box30597_13_gram27_run32Rows.map Grid.ofRows
private theorem box30597_13_gram27_run32_eq : (box30597_13_gram27_run0.bind (run row30597Orientation.signs 1 0x7354)) = box30597_13_gram27_run32 := by decide +kernel

private theorem box30597_13_gram27_run : box30597_13_gram26_left.bind (run row30597Orientation.signs 33 0x7354537073545370735453707354537073545370735463716351537031707354a061a45153703120a67573545471a7515370327053107152615270526052a0515021) = box30597_13_gram27_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0x7354537073545370735453707354537073545370735463716351537031707354a061a45153703120a67573545471a7515370327053107152615270526052a0515021 box30597_13_gram27_run0_eq (box30597_13_gram27_run32_eq)

private def box30597_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram27_run32 0 0 1 10 (119722427388769) false).map Grid.toRows)
private def box30597_13_gram27_left : Option (Grid 12) := box30597_13_gram27_leftRows.map Grid.ofRows
private theorem box30597_13_gram27_left_eq : splitChild? row30597Orientation.signs box30597_13_gram27_run32 0 0 1 10 (119722427388769) false = box30597_13_gram27_left := by decide +kernel

private def box30597_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram27_run32 0 0 1 10 (119722427388769) true).map Grid.toRows)
private def box30597_13_gram27_right : Option (Grid 12) := box30597_13_gram27_rightRows.map Grid.ofRows
private theorem box30597_13_gram27_right_eq : splitChild? row30597Orientation.signs box30597_13_gram27_run32 0 0 1 10 (119722427388769) true = box30597_13_gram27_right := by decide +kernel

private theorem box30597_13_gram28_run : box30597_13_gram27_left.bind (run row30597Orientation.signs 0 0x0) = box30597_13_gram27_left :=
  run_from_zero row30597Orientation.signs 0 box30597_13_gram27_left

private def box30597_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram27_left 0 0 1 2 (148716057861199) false).map Grid.toRows)
private def box30597_13_gram28_left : Option (Grid 12) := box30597_13_gram28_leftRows.map Grid.ofRows
private theorem box30597_13_gram28_left_eq : splitChild? row30597Orientation.signs box30597_13_gram27_left 0 0 1 2 (148716057861199) false = box30597_13_gram28_left := by decide +kernel

private def box30597_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram27_left 0 0 1 2 (148716057861199) true).map Grid.toRows)
private def box30597_13_gram28_right : Option (Grid 12) := box30597_13_gram28_rightRows.map Grid.ofRows
private theorem box30597_13_gram28_right_eq : splitChild? row30597Orientation.signs box30597_13_gram27_left 0 0 1 2 (148716057861199) true = box30597_13_gram28_right := by decide +kernel

private def box30597_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram28_left.bind (run row30597Orientation.signs 26 0xb093b371b0619041316073a891b797b4b4a2b1a2a4714071b761b261a751a3706370b1a27152615270526052a251a05140515021))).map Grid.toRows)
private def box30597_13_gram29_run0 : Option (Grid 12) := box30597_13_gram29_run0Rows.map Grid.ofRows
private theorem box30597_13_gram29_run0_eq : (box30597_13_gram28_left.bind (run row30597Orientation.signs 26 0xb093b371b0619041316073a891b797b4b4a2b1a2a4714071b761b261a751a3706370b1a27152615270526052a251a05140515021)) = box30597_13_gram29_run0 := by decide +kernel

private theorem box30597_13_gram29_run : box30597_13_gram28_left.bind (run row30597Orientation.signs 26 0xb093b371b0619041316073a891b797b4b4a2b1a2a4714071b761b261a751a3706370b1a27152615270526052a251a05140515021) = box30597_13_gram29_run0 :=
  box30597_13_gram29_run0_eq

def box30597_13_gram29 : Tree 12 := .close 26 0xb093b371b0619041316073a891b797b4b4a2b1a2a4714071b761b261a751a3706370b1a27152615270526052a251a05140515021
private theorem box30597_13_gram29_checked : box30597_13_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram29_run (by decide +kernel)

private def box30597_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram28_right.bind (run row30597Orientation.signs 27 0xa73173a031606340a73063ba43b973a8a675b4a273b1a4716471b3714071b761a751a3703170b1a2715270526052a251a05140515021))).map Grid.toRows)
private def box30597_13_gram30_run0 : Option (Grid 12) := box30597_13_gram30_run0Rows.map Grid.ofRows
private theorem box30597_13_gram30_run0_eq : (box30597_13_gram28_right.bind (run row30597Orientation.signs 27 0xa73173a031606340a73063ba43b973a8a675b4a273b1a4716471b3714071b761a751a3703170b1a2715270526052a251a05140515021)) = box30597_13_gram30_run0 := by decide +kernel

private theorem box30597_13_gram30_run : box30597_13_gram28_right.bind (run row30597Orientation.signs 27 0xa73173a031606340a73063ba43b973a8a675b4a273b1a4716471b3714071b761a751a3703170b1a2715270526052a251a05140515021) = box30597_13_gram30_run0 :=
  box30597_13_gram30_run0_eq

def box30597_13_gram30 : Tree 12 := .close 27 0xa73173a031606340a73063ba43b973a8a675b4a273b1a4716471b3714071b761a751a3703170b1a2715270526052a251a05140515021
private theorem box30597_13_gram30_checked : box30597_13_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram30_run (by decide +kernel)

def box30597_13_gram28 : Tree 12 := .split 0 0x0 1 2 (148716057861199) box30597_13_gram29 box30597_13_gram30
private theorem box30597_13_gram28_checked : box30597_13_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram28_run box30597_13_gram28_left_eq box30597_13_gram28_right_eq box30597_13_gram29_checked box30597_13_gram30_checked

private def box30597_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram27_right.bind (run row30597Orientation.signs 32 0xa0b6a675b093a073904373b1b371a7314031316043b973a873b163b1b371a3706370317063ba73a873b1b371b761a370317073a8a675b4a2b1a242a1a471a061a751a251a051a370))).map Grid.toRows)
private def box30597_13_gram31_run0 : Option (Grid 12) := box30597_13_gram31_run0Rows.map Grid.ofRows
private theorem box30597_13_gram31_run0_eq : (box30597_13_gram27_right.bind (run row30597Orientation.signs 32 0xa0b6a675b093a073904373b1b371a7314031316043b973a873b163b1b371a3706370317063ba73a873b1b371b761a370317073a8a675b4a2b1a242a1a471a061a751a251a051a370)) = box30597_13_gram31_run0 := by decide +kernel

private def box30597_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram31_run0.bind (run row30597Orientation.signs 4 0xa0b6a675b093a073))).map Grid.toRows)
private def box30597_13_gram31_run32 : Option (Grid 12) := box30597_13_gram31_run32Rows.map Grid.ofRows
private theorem box30597_13_gram31_run32_eq : (box30597_13_gram31_run0.bind (run row30597Orientation.signs 4 0xa0b6a675b093a073)) = box30597_13_gram31_run32 := by decide +kernel

private theorem box30597_13_gram31_run : box30597_13_gram27_right.bind (run row30597Orientation.signs 36 0xa0b6a675b093a073904373b1b371a7314031316043b973a873b163b1b371a3706370317063ba73a873b1b371b761a370317073a8a675b4a2b1a242a1a471a061a751a251a051a370) = box30597_13_gram31_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xa0b6a675b093a073904373b1b371a7314031316043b973a873b163b1b371a3706370317063ba73a873b1b371b761a370317073a8a675b4a2b1a242a1a471a061a751a251a051a370 box30597_13_gram31_run0_eq (box30597_13_gram31_run32_eq)

def box30597_13_gram31 : Tree 12 := .close 36 0xa0b6a675b093a073904373b1b371a7314031316043b973a873b163b1b371a3706370317063ba73a873b1b371b761a370317073a8a675b4a2b1a242a1a471a061a751a251a051a370
private theorem box30597_13_gram31_checked : box30597_13_gram31.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram31_run (by decide +kernel)

def box30597_13_gram27 : Tree 12 := .split 33 0x7354537073545370735453707354537073545370735463716351537031707354a061a45153703120a67573545471a7515370327053107152615270526052a0515021 1 10 (119722427388769) box30597_13_gram28 box30597_13_gram31
private theorem box30597_13_gram27_checked : box30597_13_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram27_run box30597_13_gram27_left_eq box30597_13_gram27_right_eq box30597_13_gram28_checked box30597_13_gram31_checked

private def box30597_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram26_right.bind (run row30597Orientation.signs 32 0x50b6b576b076b0939043b37143717361b7314031316063b1b371317063ba73a873b1b371b761a3706370317073a8b1a26351a370537073a8a265a370a67573545471a061a7515370732053207152615270526052a051502131203210))).map Grid.toRows)
private def box30597_13_gram32_run0 : Option (Grid 12) := box30597_13_gram32_run0Rows.map Grid.ofRows
private theorem box30597_13_gram32_run0_eq : (box30597_13_gram26_right.bind (run row30597Orientation.signs 32 0x50b6b576b076b0939043b37143717361b7314031316063b1b371317063ba73a873b1b371b761a3706370317073a8b1a26351a370537073a8a265a370a67573545471a061a7515370732053207152615270526052a051502131203210)) = box30597_13_gram32_run0 := by decide +kernel

private def box30597_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram32_run0.bind (run row30597Orientation.signs 14 0x50b6b576b076b0939043b37143717361b7314031316063b1b3713170))).map Grid.toRows)
private def box30597_13_gram32_run32 : Option (Grid 12) := box30597_13_gram32_run32Rows.map Grid.ofRows
private theorem box30597_13_gram32_run32_eq : (box30597_13_gram32_run0.bind (run row30597Orientation.signs 14 0x50b6b576b076b0939043b37143717361b7314031316063b1b3713170)) = box30597_13_gram32_run32 := by decide +kernel

private theorem box30597_13_gram32_run : box30597_13_gram26_right.bind (run row30597Orientation.signs 46 0x50b6b576b076b0939043b37143717361b7314031316063b1b371317063ba73a873b1b371b761a3706370317073a8b1a26351a370537073a8a265a370a67573545471a061a7515370732053207152615270526052a051502131203210) = box30597_13_gram32_run32 :=
  run_from_eq row30597Orientation.signs 32 14 0x50b6b576b076b0939043b37143717361b7314031316063b1b371317063ba73a873b1b371b761a3706370317073a8b1a26351a370537073a8a265a370a67573545471a061a7515370732053207152615270526052a051502131203210 box30597_13_gram32_run0_eq (box30597_13_gram32_run32_eq)

def box30597_13_gram32 : Tree 12 := .close 46 0x50b6b576b076b0939043b37143717361b7314031316063b1b371317063ba73a873b1b371b761a3706370317073a8b1a26351a370537073a8a265a370a67573545471a061a7515370732053207152615270526052a051502131203210
private theorem box30597_13_gram32_checked : box30597_13_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram32_run (by decide +kernel)

def box30597_13_gram26 : Tree 12 := .split 1 0xa621 1 2 (155341592455445) box30597_13_gram27 box30597_13_gram32
private theorem box30597_13_gram26_checked : box30597_13_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram26_run box30597_13_gram26_left_eq box30597_13_gram26_right_eq box30597_13_gram27_checked box30597_13_gram32_checked

private theorem box30597_13_gram33_run : box30597_13_gram25_right.bind (run row30597Orientation.signs 0 0x0) = box30597_13_gram25_right :=
  run_from_zero row30597Orientation.signs 0 box30597_13_gram25_right

private def box30597_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram25_right 0 0 1 2 (155341592455445) false).map Grid.toRows)
private def box30597_13_gram33_left : Option (Grid 12) := box30597_13_gram33_leftRows.map Grid.ofRows
private theorem box30597_13_gram33_left_eq : splitChild? row30597Orientation.signs box30597_13_gram25_right 0 0 1 2 (155341592455445) false = box30597_13_gram33_left := by decide +kernel

private def box30597_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram25_right 0 0 1 2 (155341592455445) true).map Grid.toRows)
private def box30597_13_gram33_right : Option (Grid 12) := box30597_13_gram33_rightRows.map Grid.ofRows
private theorem box30597_13_gram33_right_eq : splitChild? row30597Orientation.signs box30597_13_gram25_right 0 0 1 2 (155341592455445) true = box30597_13_gram33_right := by decide +kernel

private def box30597_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram33_left.bind (run row30597Orientation.signs 32 0xb16363b1b3716371b160316073a8b076b09363b1b371a371b73190317360316063b1b3716370317073a8a37073a8a37073a86351a3705370317073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_13_gram34_run0 : Option (Grid 12) := box30597_13_gram34_run0Rows.map Grid.ofRows
private theorem box30597_13_gram34_run0_eq : (box30597_13_gram33_left.bind (run row30597Orientation.signs 32 0xb16363b1b3716371b160316073a8b076b09363b1b371a371b73190317360316063b1b3716370317073a8a37073a8a37073a86351a3705370317073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021)) = box30597_13_gram34_run0 := by decide +kernel

private def box30597_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram34_run0.bind (run row30597Orientation.signs 13 0xb16363b1b3716371b160316073a8b076b09363b1b371a371b731))).map Grid.toRows)
private def box30597_13_gram34_run32 : Option (Grid 12) := box30597_13_gram34_run32Rows.map Grid.ofRows
private theorem box30597_13_gram34_run32_eq : (box30597_13_gram34_run0.bind (run row30597Orientation.signs 13 0xb16363b1b3716371b160316073a8b076b09363b1b371a371b731)) = box30597_13_gram34_run32 := by decide +kernel

private theorem box30597_13_gram34_run : box30597_13_gram33_left.bind (run row30597Orientation.signs 45 0xb16363b1b3716371b160316073a8b076b09363b1b371a371b73190317360316063b1b3716370317073a8a37073a8a37073a86351a3705370317073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021) = box30597_13_gram34_run32 :=
  run_from_eq row30597Orientation.signs 32 13 0xb16363b1b3716371b160316073a8b076b09363b1b371a371b73190317360316063b1b3716370317073a8a37073a8a37073a86351a3705370317073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021 box30597_13_gram34_run0_eq (box30597_13_gram34_run32_eq)

def box30597_13_gram34 : Tree 12 := .close 45 0xb16363b1b3716371b160316073a8b076b09363b1b371a371b73190317360316063b1b3716370317073a8a37073a8a37073a86351a3705370317073a8a37073545471b761a75153705310b1a27152615270526052a251a0515021
private theorem box30597_13_gram34_checked : box30597_13_gram34.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram34_run (by decide +kernel)

private def box30597_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram33_right.bind (run row30597Orientation.signs 31 0xa0b6b083b871b371b8618061317073a881a78175a37085a7a67573545471b761b061a751a6515370732053103210b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_13_gram35_run0 : Option (Grid 12) := box30597_13_gram35_run0Rows.map Grid.ofRows
private theorem box30597_13_gram35_run0_eq : (box30597_13_gram33_right.bind (run row30597Orientation.signs 31 0xa0b6b083b871b371b8618061317073a881a78175a37085a7a67573545471b761b061a751a6515370732053103210b1a27152615270526052a251a0515021)) = box30597_13_gram35_run0 := by decide +kernel

private theorem box30597_13_gram35_run : box30597_13_gram33_right.bind (run row30597Orientation.signs 31 0xa0b6b083b871b371b8618061317073a881a78175a37085a7a67573545471b761b061a751a6515370732053103210b1a27152615270526052a251a0515021) = box30597_13_gram35_run0 :=
  box30597_13_gram35_run0_eq

def box30597_13_gram35 : Tree 12 := .close 31 0xa0b6b083b871b371b8618061317073a881a78175a37085a7a67573545471b761b061a751a6515370732053103210b1a27152615270526052a251a0515021
private theorem box30597_13_gram35_checked : box30597_13_gram35.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram35_run (by decide +kernel)

def box30597_13_gram33 : Tree 12 := .split 0 0x0 1 2 (155341592455445) box30597_13_gram34 box30597_13_gram35
private theorem box30597_13_gram33_checked : box30597_13_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram33_run box30597_13_gram33_left_eq box30597_13_gram33_right_eq box30597_13_gram34_checked box30597_13_gram35_checked

def box30597_13_gram25 : Tree 12 := .split 1 0x3120 1 10 (127834932702115) box30597_13_gram26 box30597_13_gram33
private theorem box30597_13_gram25_checked : box30597_13_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram25_run box30597_13_gram25_left_eq box30597_13_gram25_right_eq box30597_13_gram26_checked box30597_13_gram33_checked

def box30597_13_gram15 : Tree 12 := .split 0 0x0 1 2 (142090523266954) box30597_13_gram16 box30597_13_gram25
theorem box30597_13_gram15_checked : box30597_13_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram15_run box30597_13_gram15_left_eq box30597_13_gram15_right_eq box30597_13_gram16_checked box30597_13_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

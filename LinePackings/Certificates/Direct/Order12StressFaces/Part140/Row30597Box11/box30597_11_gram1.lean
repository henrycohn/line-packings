module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box11.Bounds

/-! # Gram checks for row 30597 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051))).map Grid.toRows)
private def box30597_11_gram1_run0 : Option (Grid 12) := box30597_11_gram1_run0Rows.map Grid.ofRows
private theorem box30597_11_gram1_run0_eq : (box30597_11_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051)) = box30597_11_gram1_run0 := by decide +kernel

private theorem box30597_11_gram1_run : box30597_11_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051) = box30597_11_gram1_run0 :=
  box30597_11_gram1_run0_eq

private def box30597_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram1_run0 0 0 1 2 (116915951683039) false).map Grid.toRows)
private def box30597_11_gram1_left : Option (Grid 12) := box30597_11_gram1_leftRows.map Grid.ofRows
private theorem box30597_11_gram1_left_eq : splitChild? row30597Orientation.signs box30597_11_gram1_run0 0 0 1 2 (116915951683039) false = box30597_11_gram1_left := by decide +kernel

private def box30597_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram1_run0 0 0 1 2 (116915951683039) true).map Grid.toRows)
private def box30597_11_gram1_right : Option (Grid 12) := box30597_11_gram1_rightRows.map Grid.ofRows
private theorem box30597_11_gram1_right_eq : splitChild? row30597Orientation.signs box30597_11_gram1_run0 0 0 1 2 (116915951683039) true = box30597_11_gram1_right := by decide +kernel

private def box30597_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram1_left.bind (run row30597Orientation.signs 32 0xa2b1b261b160b094b4a2b1a26052405190415041a421502140b991b7b07642752175b76597b4b0947154b5a2b4a2b1a26152705260525471b76140519041a4215021402191b7b5764275a1752175b765a26597b47154b5a2b4a2b1a271525471b761a621a421b5764275a1752175b765a2657154b5a2b1a271525471b761a621b5762175a2657154b1a25471b761a621a475a1754075a765a265b1a2715270525471a62150212175a2657152a621))).map Grid.toRows)
private def box30597_11_gram2_run0 : Option (Grid 12) := box30597_11_gram2_run0Rows.map Grid.ofRows
private theorem box30597_11_gram2_run0_eq : (box30597_11_gram1_left.bind (run row30597Orientation.signs 32 0xa2b1b261b160b094b4a2b1a26052405190415041a421502140b991b7b07642752175b76597b4b0947154b5a2b4a2b1a26152705260525471b76140519041a4215021402191b7b5764275a1752175b765a26597b47154b5a2b4a2b1a271525471b761a621a421b5764275a1752175b765a2657154b5a2b1a271525471b761a621b5762175a2657154b1a25471b761a621a475a1754075a765a265b1a2715270525471a62150212175a2657152a621)) = box30597_11_gram2_run0 := by decide +kernel

private def box30597_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram2_run0.bind (run row30597Orientation.signs 32 0xa2b1b261b160b094b4a2b1a26052405190415041a421502140b991b7b07642752175b76597b4b0947154b5a2b4a2b1a26152705260525471b76140519041a4215021402191b7b5764275a1752175b765a26597b47154b5a2b4a2b1a271525471b761a621a421b5764275a1752175))).map Grid.toRows)
private def box30597_11_gram2_run32 : Option (Grid 12) := box30597_11_gram2_run32Rows.map Grid.ofRows
private theorem box30597_11_gram2_run32_eq : (box30597_11_gram2_run0.bind (run row30597Orientation.signs 32 0xa2b1b261b160b094b4a2b1a26052405190415041a421502140b991b7b07642752175b76597b4b0947154b5a2b4a2b1a26152705260525471b76140519041a4215021402191b7b5764275a1752175b765a26597b47154b5a2b4a2b1a271525471b761a621a421b5764275a1752175)) = box30597_11_gram2_run32 := by decide +kernel

private def box30597_11_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram2_run32.bind (run row30597Orientation.signs 23 0xa2b1b261b160b094b4a2b1a26052405190415041a421502140b991b7b07642752175b76597b4b0947154b5a2b4a2))).map Grid.toRows)
private def box30597_11_gram2_run64 : Option (Grid 12) := box30597_11_gram2_run64Rows.map Grid.ofRows
private theorem box30597_11_gram2_run64_eq : (box30597_11_gram2_run32.bind (run row30597Orientation.signs 23 0xa2b1b261b160b094b4a2b1a26052405190415041a421502140b991b7b07642752175b76597b4b0947154b5a2b4a2)) = box30597_11_gram2_run64 := by decide +kernel

private theorem box30597_11_gram2_run : box30597_11_gram1_left.bind (run row30597Orientation.signs 87 0xa2b1b261b160b094b4a2b1a26052405190415041a421502140b991b7b07642752175b76597b4b0947154b5a2b4a2b1a26152705260525471b76140519041a4215021402191b7b5764275a1752175b765a26597b47154b5a2b4a2b1a271525471b761a621a421b5764275a1752175b765a2657154b5a2b1a271525471b761a621b5762175a2657154b1a25471b761a621a475a1754075a765a265b1a2715270525471a62150212175a2657152a621) = box30597_11_gram2_run64 :=
  run_from_eq row30597Orientation.signs 32 55 0xa2b1b261b160b094b4a2b1a26052405190415041a421502140b991b7b07642752175b76597b4b0947154b5a2b4a2b1a26152705260525471b76140519041a4215021402191b7b5764275a1752175b765a26597b47154b5a2b4a2b1a271525471b761a621a421b5764275a1752175b765a2657154b5a2b1a271525471b761a621b5762175a2657154b1a25471b761a621a475a1754075a765a265b1a2715270525471a62150212175a2657152a621 box30597_11_gram2_run0_eq (run_from_eq row30597Orientation.signs 32 23 0xa2b1b261b160b094b4a2b1a26052405190415041a421502140b991b7b07642752175b76597b4b0947154b5a2b4a2b1a26152705260525471b76140519041a4215021402191b7b5764275a1752175b765a26597b47154b5a2b4a2b1a271525471b761a621a421b5764275a1752175 box30597_11_gram2_run32_eq (box30597_11_gram2_run64_eq))

def box30597_11_gram2 : Tree 12 := .close 87 0xa2b1b261b160b094b4a2b1a26052405190415041a421502140b991b7b07642752175b76597b4b0947154b5a2b4a2b1a26152705260525471b76140519041a4215021402191b7b5764275a1752175b765a26597b47154b5a2b4a2b1a271525471b761a621a421b5764275a1752175b765a2657154b5a2b1a271525471b761a621b5762175a2657154b1a25471b761a621a475a1754075a765a265b1a2715270525471a62150212175a2657152a621
private theorem box30597_11_gram2_checked : box30597_11_gram2.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram2_run (by decide +kernel)

private def box30597_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_11_gram3_run0 : Option (Grid 12) := box30597_11_gram3_run0Rows.map Grid.ofRows
private theorem box30597_11_gram3_run0_eq : (box30597_11_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_11_gram3_run0 := by decide +kernel

private theorem box30597_11_gram3_run : box30597_11_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_11_gram3_run0 :=
  box30597_11_gram3_run0_eq

private def box30597_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram3_run0 0 0 1 10 (106112545731522) false).map Grid.toRows)
private def box30597_11_gram3_left : Option (Grid 12) := box30597_11_gram3_leftRows.map Grid.ofRows
private theorem box30597_11_gram3_left_eq : splitChild? row30597Orientation.signs box30597_11_gram3_run0 0 0 1 10 (106112545731522) false = box30597_11_gram3_left := by decide +kernel

private def box30597_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram3_run0 0 0 1 10 (106112545731522) true).map Grid.toRows)
private def box30597_11_gram3_right : Option (Grid 12) := box30597_11_gram3_rightRows.map Grid.ofRows
private theorem box30597_11_gram3_right_eq : splitChild? row30597Orientation.signs box30597_11_gram3_run0 0 0 1 10 (106112545731522) true = box30597_11_gram3_right := by decide +kernel

private def box30597_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651))).map Grid.toRows)
private def box30597_11_gram4_run0 : Option (Grid 12) := box30597_11_gram4_run0Rows.map Grid.ofRows
private theorem box30597_11_gram4_run0_eq : (box30597_11_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651)) = box30597_11_gram4_run0 := by decide +kernel

private theorem box30597_11_gram4_run : box30597_11_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651) = box30597_11_gram4_run0 :=
  box30597_11_gram4_run0_eq

private def box30597_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram4_run0 0 0 1 2 (149221392820965) false).map Grid.toRows)
private def box30597_11_gram4_left : Option (Grid 12) := box30597_11_gram4_leftRows.map Grid.ofRows
private theorem box30597_11_gram4_left_eq : splitChild? row30597Orientation.signs box30597_11_gram4_run0 0 0 1 2 (149221392820965) false = box30597_11_gram4_left := by decide +kernel

private def box30597_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram4_run0 0 0 1 2 (149221392820965) true).map Grid.toRows)
private def box30597_11_gram4_right : Option (Grid 12) := box30597_11_gram4_rightRows.map Grid.ofRows
private theorem box30597_11_gram4_right_eq : splitChild? row30597Orientation.signs box30597_11_gram4_run0 0 0 1 2 (149221392820965) true = box30597_11_gram4_right := by decide +kernel

private def box30597_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram4_left.bind (run row30597Orientation.signs 8 0xa265a675a47542755471a751a1757152))).map Grid.toRows)
private def box30597_11_gram5_run0 : Option (Grid 12) := box30597_11_gram5_run0Rows.map Grid.ofRows
private theorem box30597_11_gram5_run0_eq : (box30597_11_gram4_left.bind (run row30597Orientation.signs 8 0xa265a675a47542755471a751a1757152)) = box30597_11_gram5_run0 := by decide +kernel

private theorem box30597_11_gram5_run : box30597_11_gram4_left.bind (run row30597Orientation.signs 8 0xa265a675a47542755471a751a1757152) = box30597_11_gram5_run0 :=
  box30597_11_gram5_run0_eq

private def box30597_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram5_run0 0 0 1 2 (138321448746778) false).map Grid.toRows)
private def box30597_11_gram5_left : Option (Grid 12) := box30597_11_gram5_leftRows.map Grid.ofRows
private theorem box30597_11_gram5_left_eq : splitChild? row30597Orientation.signs box30597_11_gram5_run0 0 0 1 2 (138321448746778) false = box30597_11_gram5_left := by decide +kernel

private def box30597_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram5_run0 0 0 1 2 (138321448746778) true).map Grid.toRows)
private def box30597_11_gram5_right : Option (Grid 12) := box30597_11_gram5_rightRows.map Grid.ofRows
private theorem box30597_11_gram5_right_eq : splitChild? row30597Orientation.signs box30597_11_gram5_run0 0 0 1 2 (138321448746778) true = box30597_11_gram5_right := by decide +kernel

private def box30597_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram5_left.bind (run row30597Orientation.signs 14 0xa0b6b0a6b094b4a2a672a4714071a7517152705260524052a0515021))).map Grid.toRows)
private def box30597_11_gram6_run0 : Option (Grid 12) := box30597_11_gram6_run0Rows.map Grid.ofRows
private theorem box30597_11_gram6_run0_eq : (box30597_11_gram5_left.bind (run row30597Orientation.signs 14 0xa0b6b0a6b094b4a2a672a4714071a7517152705260524052a0515021)) = box30597_11_gram6_run0 := by decide +kernel

private theorem box30597_11_gram6_run : box30597_11_gram5_left.bind (run row30597Orientation.signs 14 0xa0b6b0a6b094b4a2a672a4714071a7517152705260524052a0515021) = box30597_11_gram6_run0 :=
  box30597_11_gram6_run0_eq

def box30597_11_gram6 : Tree 12 := .close 14 0xa0b6b0a6b094b4a2a672a4714071a7517152705260524052a0515021
private theorem box30597_11_gram6_checked : box30597_11_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram6_run (by decide +kernel)

private def box30597_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram5_right.bind (run row30597Orientation.signs 20 0x40b9b094904191b797b4b4a2a4714071b761b061a751b0a64075b1a27152615270526052a0515021))).map Grid.toRows)
private def box30597_11_gram7_run0 : Option (Grid 12) := box30597_11_gram7_run0Rows.map Grid.ofRows
private theorem box30597_11_gram7_run0_eq : (box30597_11_gram5_right.bind (run row30597Orientation.signs 20 0x40b9b094904191b797b4b4a2a4714071b761b061a751b0a64075b1a27152615270526052a0515021)) = box30597_11_gram7_run0 := by decide +kernel

private theorem box30597_11_gram7_run : box30597_11_gram5_right.bind (run row30597Orientation.signs 20 0x40b9b094904191b797b4b4a2a4714071b761b061a751b0a64075b1a27152615270526052a0515021) = box30597_11_gram7_run0 :=
  box30597_11_gram7_run0_eq

def box30597_11_gram7 : Tree 12 := .close 20 0x40b9b094904191b797b4b4a2a4714071b761b061a751b0a64075b1a27152615270526052a0515021
private theorem box30597_11_gram7_checked : box30597_11_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram7_run (by decide +kernel)

def box30597_11_gram5 : Tree 12 := .split 8 0xa265a675a47542755471a751a1757152 1 2 (138321448746778) box30597_11_gram6 box30597_11_gram7
private theorem box30597_11_gram5_checked : box30597_11_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram5_run box30597_11_gram5_left_eq box30597_11_gram5_right_eq box30597_11_gram6_checked box30597_11_gram7_checked

private def box30597_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram4_right.bind (run row30597Orientation.signs 11 0xa451a6755471a7515310b06271526052502131203210))).map Grid.toRows)
private def box30597_11_gram8_run0 : Option (Grid 12) := box30597_11_gram8_run0Rows.map Grid.ofRows
private theorem box30597_11_gram8_run0_eq : (box30597_11_gram4_right.bind (run row30597Orientation.signs 11 0xa451a6755471a7515310b06271526052502131203210)) = box30597_11_gram8_run0 := by decide +kernel

private theorem box30597_11_gram8_run : box30597_11_gram4_right.bind (run row30597Orientation.signs 11 0xa451a6755471a7515310b06271526052502131203210) = box30597_11_gram8_run0 :=
  box30597_11_gram8_run0_eq

private def box30597_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram8_run0 0 0 1 10 (89094451016491) false).map Grid.toRows)
private def box30597_11_gram8_left : Option (Grid 12) := box30597_11_gram8_leftRows.map Grid.ofRows
private theorem box30597_11_gram8_left_eq : splitChild? row30597Orientation.signs box30597_11_gram8_run0 0 0 1 10 (89094451016491) false = box30597_11_gram8_left := by decide +kernel

private def box30597_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram8_run0 0 0 1 10 (89094451016491) true).map Grid.toRows)
private def box30597_11_gram8_right : Option (Grid 12) := box30597_11_gram8_rightRows.map Grid.ofRows
private theorem box30597_11_gram8_right_eq : splitChild? row30597Orientation.signs box30597_11_gram8_run0 0 0 1 10 (89094451016491) true = box30597_11_gram8_right := by decide +kernel

private def box30597_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram8_left.bind (run row30597Orientation.signs 6 0xa26585a771a5a675a751a451))).map Grid.toRows)
private def box30597_11_gram9_run0 : Option (Grid 12) := box30597_11_gram9_run0Rows.map Grid.ofRows
private theorem box30597_11_gram9_run0_eq : (box30597_11_gram8_left.bind (run row30597Orientation.signs 6 0xa26585a771a5a675a751a451)) = box30597_11_gram9_run0 := by decide +kernel

private theorem box30597_11_gram9_run : box30597_11_gram8_left.bind (run row30597Orientation.signs 6 0xa26585a771a5a675a751a451) = box30597_11_gram9_run0 :=
  box30597_11_gram9_run0_eq

private def box30597_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram9_run0 0 0 1 2 (160121336895152) false).map Grid.toRows)
private def box30597_11_gram9_left : Option (Grid 12) := box30597_11_gram9_leftRows.map Grid.ofRows
private theorem box30597_11_gram9_left_eq : splitChild? row30597Orientation.signs box30597_11_gram9_run0 0 0 1 2 (160121336895152) false = box30597_11_gram9_left := by decide +kernel

private def box30597_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram9_run0 0 0 1 2 (160121336895152) true).map Grid.toRows)
private def box30597_11_gram9_right : Option (Grid 12) := box30597_11_gram9_rightRows.map Grid.ofRows
private theorem box30597_11_gram9_right_eq : splitChild? row30597Orientation.signs box30597_11_gram9_run0 0 0 1 2 (160121336895152) true = box30597_11_gram9_right := by decide +kernel

private def box30597_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram9_left.bind (run row30597Orientation.signs 32 0xa03232a1a3213120321032ba31a8b27681a5b3758175b765a2657354a083b7a2b5a28061a370537053a885a781a7b5a6b276a675a2657354b7a25471b761a061a751a651a37053707320a1758175a065b1a271526152705260525021))).map Grid.toRows)
private def box30597_11_gram10_run0 : Option (Grid 12) := box30597_11_gram10_run0Rows.map Grid.ofRows
private theorem box30597_11_gram10_run0_eq : (box30597_11_gram9_left.bind (run row30597Orientation.signs 32 0xa03232a1a3213120321032ba31a8b27681a5b3758175b765a2657354a083b7a2b5a28061a370537053a885a781a7b5a6b276a675a2657354b7a25471b761a061a751a651a37053707320a1758175a065b1a271526152705260525021)) = box30597_11_gram10_run0 := by decide +kernel

private def box30597_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram10_run0.bind (run row30597Orientation.signs 14 0xa03232a1a3213120321032ba31a8b27681a5b3758175b765a2657354))).map Grid.toRows)
private def box30597_11_gram10_run32 : Option (Grid 12) := box30597_11_gram10_run32Rows.map Grid.ofRows
private theorem box30597_11_gram10_run32_eq : (box30597_11_gram10_run0.bind (run row30597Orientation.signs 14 0xa03232a1a3213120321032ba31a8b27681a5b3758175b765a2657354)) = box30597_11_gram10_run32 := by decide +kernel

private theorem box30597_11_gram10_run : box30597_11_gram9_left.bind (run row30597Orientation.signs 46 0xa03232a1a3213120321032ba31a8b27681a5b3758175b765a2657354a083b7a2b5a28061a370537053a885a781a7b5a6b276a675a2657354b7a25471b761a061a751a651a37053707320a1758175a065b1a271526152705260525021) = box30597_11_gram10_run32 :=
  run_from_eq row30597Orientation.signs 32 14 0xa03232a1a3213120321032ba31a8b27681a5b3758175b765a2657354a083b7a2b5a28061a370537053a885a781a7b5a6b276a675a2657354b7a25471b761a061a751a651a37053707320a1758175a065b1a271526152705260525021 box30597_11_gram10_run0_eq (box30597_11_gram10_run32_eq)

def box30597_11_gram10 : Tree 12 := .close 46 0xa03232a1a3213120321032ba31a8b27681a5b3758175b765a2657354a083b7a2b5a28061a370537053a885a781a7b5a6b276a675a2657354b7a25471b761a061a751a651a37053707320a1758175a065b1a271526152705260525021
private theorem box30597_11_gram10_checked : box30597_11_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram10_run (by decide +kernel)

private def box30597_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram9_right.bind (run row30597Orientation.signs 32 0x106363a231a263a132a1a370316063406320321063ba31a7a67564757354b342547143714071a751a37053703170a0657152615270526052734242a14051a021502131203210))).map Grid.toRows)
private def box30597_11_gram11_run0 : Option (Grid 12) := box30597_11_gram11_run0Rows.map Grid.ofRows
private theorem box30597_11_gram11_run0_eq : (box30597_11_gram9_right.bind (run row30597Orientation.signs 32 0x106363a231a263a132a1a370316063406320321063ba31a7a67564757354b342547143714071a751a37053703170a0657152615270526052734242a14051a021502131203210)) = box30597_11_gram11_run0 := by decide +kernel

private def box30597_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram11_run0.bind (run row30597Orientation.signs 3 0x106363a231a2))).map Grid.toRows)
private def box30597_11_gram11_run32 : Option (Grid 12) := box30597_11_gram11_run32Rows.map Grid.ofRows
private theorem box30597_11_gram11_run32_eq : (box30597_11_gram11_run0.bind (run row30597Orientation.signs 3 0x106363a231a2)) = box30597_11_gram11_run32 := by decide +kernel

private theorem box30597_11_gram11_run : box30597_11_gram9_right.bind (run row30597Orientation.signs 35 0x106363a231a263a132a1a370316063406320321063ba31a7a67564757354b342547143714071a751a37053703170a0657152615270526052734242a14051a021502131203210) = box30597_11_gram11_run32 :=
  run_from_eq row30597Orientation.signs 32 3 0x106363a231a263a132a1a370316063406320321063ba31a7a67564757354b342547143714071a751a37053703170a0657152615270526052734242a14051a021502131203210 box30597_11_gram11_run0_eq (box30597_11_gram11_run32_eq)

def box30597_11_gram11 : Tree 12 := .close 35 0x106363a231a263a132a1a370316063406320321063ba31a7a67564757354b342547143714071a751a37053703170a0657152615270526052734242a14051a021502131203210
private theorem box30597_11_gram11_checked : box30597_11_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram11_run (by decide +kernel)

def box30597_11_gram9 : Tree 12 := .split 6 0xa26585a771a5a675a751a451 1 2 (160121336895152) box30597_11_gram10 box30597_11_gram11
private theorem box30597_11_gram9_checked : box30597_11_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram9_run box30597_11_gram9_left_eq box30597_11_gram9_right_eq box30597_11_gram10_checked box30597_11_gram11_checked

private theorem box30597_11_gram12_run : box30597_11_gram8_right.bind (run row30597Orientation.signs 0 0x0) = box30597_11_gram8_right :=
  run_from_zero row30597Orientation.signs 0 box30597_11_gram8_right

private def box30597_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram8_right 0 0 1 2 (160121336895152) false).map Grid.toRows)
private def box30597_11_gram12_left : Option (Grid 12) := box30597_11_gram12_leftRows.map Grid.ofRows
private theorem box30597_11_gram12_left_eq : splitChild? row30597Orientation.signs box30597_11_gram8_right 0 0 1 2 (160121336895152) false = box30597_11_gram12_left := by decide +kernel

private def box30597_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram8_right 0 0 1 2 (160121336895152) true).map Grid.toRows)
private def box30597_11_gram12_right : Option (Grid 12) := box30597_11_gram12_rightRows.map Grid.ofRows
private theorem box30597_11_gram12_right_eq : splitChild? row30597Orientation.signs box30597_11_gram8_right 0 0 1 2 (160121336895152) true = box30597_11_gram12_right := by decide +kernel

private def box30597_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram12_left.bind (run row30597Orientation.signs 32 0xa0b6b093904343b9b371b761b061316063ba7354b4a2b1a242a1b371b761a3705370a2657354b1a2a471a061a451405153703120a675a26573545471a751537032707320632071526152705260525021))).map Grid.toRows)
private def box30597_11_gram13_run0 : Option (Grid 12) := box30597_11_gram13_run0Rows.map Grid.ofRows
private theorem box30597_11_gram13_run0_eq : (box30597_11_gram12_left.bind (run row30597Orientation.signs 32 0xa0b6b093904343b9b371b761b061316063ba7354b4a2b1a242a1b371b761a3705370a2657354b1a2a471a061a451405153703120a675a26573545471a751537032707320632071526152705260525021)) = box30597_11_gram13_run0 := by decide +kernel

private def box30597_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram13_run0.bind (run row30597Orientation.signs 8 0xa0b6b093904343b9b371b761b0613160))).map Grid.toRows)
private def box30597_11_gram13_run32 : Option (Grid 12) := box30597_11_gram13_run32Rows.map Grid.ofRows
private theorem box30597_11_gram13_run32_eq : (box30597_11_gram13_run0.bind (run row30597Orientation.signs 8 0xa0b6b093904343b9b371b761b0613160)) = box30597_11_gram13_run32 := by decide +kernel

private theorem box30597_11_gram13_run : box30597_11_gram12_left.bind (run row30597Orientation.signs 40 0xa0b6b093904343b9b371b761b061316063ba7354b4a2b1a242a1b371b761a3705370a2657354b1a2a471a061a451405153703120a675a26573545471a751537032707320632071526152705260525021) = box30597_11_gram13_run32 :=
  run_from_eq row30597Orientation.signs 32 8 0xa0b6b093904343b9b371b761b061316063ba7354b4a2b1a242a1b371b761a3705370a2657354b1a2a471a061a451405153703120a675a26573545471a751537032707320632071526152705260525021 box30597_11_gram13_run0_eq (box30597_11_gram13_run32_eq)

def box30597_11_gram13 : Tree 12 := .close 40 0xa0b6b093904343b9b371b761b061316063ba7354b4a2b1a242a1b371b761a3705370a2657354b1a2a471a061a451405153703120a675a26573545471a751537032707320632071526152705260525021
private theorem box30597_11_gram13_checked : box30597_11_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram13_run (by decide +kernel)

private def box30597_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram12_right.bind (run row30597Orientation.signs 32 0xa07373a273a1a371a7313120321032ba73a831a7a021a370316063ba73a8a265b3716371a061a37031706320a67573545471b761a061a75153706175b1a27152615270526052734242a1a051a42150213210))).map Grid.toRows)
private def box30597_11_gram14_run0 : Option (Grid 12) := box30597_11_gram14_run0Rows.map Grid.ofRows
private theorem box30597_11_gram14_run0_eq : (box30597_11_gram12_right.bind (run row30597Orientation.signs 32 0xa07373a273a1a371a7313120321032ba73a831a7a021a370316063ba73a8a265b3716371a061a37031706320a67573545471b761a061a75153706175b1a27152615270526052734242a1a051a42150213210)) = box30597_11_gram14_run0 := by decide +kernel

private def box30597_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram14_run0.bind (run row30597Orientation.signs 9 0xa07373a273a1a371a7313120321032ba73a8))).map Grid.toRows)
private def box30597_11_gram14_run32 : Option (Grid 12) := box30597_11_gram14_run32Rows.map Grid.ofRows
private theorem box30597_11_gram14_run32_eq : (box30597_11_gram14_run0.bind (run row30597Orientation.signs 9 0xa07373a273a1a371a7313120321032ba73a8)) = box30597_11_gram14_run32 := by decide +kernel

private theorem box30597_11_gram14_run : box30597_11_gram12_right.bind (run row30597Orientation.signs 41 0xa07373a273a1a371a7313120321032ba73a831a7a021a370316063ba73a8a265b3716371a061a37031706320a67573545471b761a061a75153706175b1a27152615270526052734242a1a051a42150213210) = box30597_11_gram14_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0xa07373a273a1a371a7313120321032ba73a831a7a021a370316063ba73a8a265b3716371a061a37031706320a67573545471b761a061a75153706175b1a27152615270526052734242a1a051a42150213210 box30597_11_gram14_run0_eq (box30597_11_gram14_run32_eq)

def box30597_11_gram14 : Tree 12 := .close 41 0xa07373a273a1a371a7313120321032ba73a831a7a021a370316063ba73a8a265b3716371a061a37031706320a67573545471b761a061a75153706175b1a27152615270526052734242a1a051a42150213210
private theorem box30597_11_gram14_checked : box30597_11_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram14_run (by decide +kernel)

def box30597_11_gram12 : Tree 12 := .split 0 0x0 1 2 (160121336895152) box30597_11_gram13 box30597_11_gram14
private theorem box30597_11_gram12_checked : box30597_11_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram12_run box30597_11_gram12_left_eq box30597_11_gram12_right_eq box30597_11_gram13_checked box30597_11_gram14_checked

def box30597_11_gram8 : Tree 12 := .split 11 0xa451a6755471a7515310b06271526052502131203210 1 10 (89094451016491) box30597_11_gram9 box30597_11_gram12
private theorem box30597_11_gram8_checked : box30597_11_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram8_run box30597_11_gram8_left_eq box30597_11_gram8_right_eq box30597_11_gram9_checked box30597_11_gram12_checked

def box30597_11_gram4 : Tree 12 := .split 3 0x217571a5a651 1 2 (149221392820965) box30597_11_gram5 box30597_11_gram8
private theorem box30597_11_gram4_checked : box30597_11_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram4_run box30597_11_gram4_left_eq box30597_11_gram4_right_eq box30597_11_gram5_checked box30597_11_gram8_checked

private theorem box30597_11_gram15_run : box30597_11_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_11_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_11_gram3_right

private def box30597_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram3_right 0 0 1 2 (143968616326189) false).map Grid.toRows)
private def box30597_11_gram15_left : Option (Grid 12) := box30597_11_gram15_leftRows.map Grid.ofRows
private theorem box30597_11_gram15_left_eq : splitChild? row30597Orientation.signs box30597_11_gram3_right 0 0 1 2 (143968616326189) false = box30597_11_gram15_left := by decide +kernel

private def box30597_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram3_right 0 0 1 2 (143968616326189) true).map Grid.toRows)
private def box30597_11_gram15_right : Option (Grid 12) := box30597_11_gram15_rightRows.map Grid.ofRows
private theorem box30597_11_gram15_right_eq : splitChild? row30597Orientation.signs box30597_11_gram3_right 0 0 1 2 (143968616326189) true = box30597_11_gram15_right := by decide +kernel

private def box30597_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram15_left.bind (run row30597Orientation.signs 7 0x647564525471b062715260525021))).map Grid.toRows)
private def box30597_11_gram16_run0 : Option (Grid 12) := box30597_11_gram16_run0Rows.map Grid.ofRows
private theorem box30597_11_gram16_run0_eq : (box30597_11_gram15_left.bind (run row30597Orientation.signs 7 0x647564525471b062715260525021)) = box30597_11_gram16_run0 := by decide +kernel

private theorem box30597_11_gram16_run : box30597_11_gram15_left.bind (run row30597Orientation.signs 7 0x647564525471b062715260525021) = box30597_11_gram16_run0 :=
  box30597_11_gram16_run0_eq

private def box30597_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram16_run0 0 0 1 10 (123130640446553) false).map Grid.toRows)
private def box30597_11_gram16_left : Option (Grid 12) := box30597_11_gram16_leftRows.map Grid.ofRows
private theorem box30597_11_gram16_left_eq : splitChild? row30597Orientation.signs box30597_11_gram16_run0 0 0 1 10 (123130640446553) false = box30597_11_gram16_left := by decide +kernel

private def box30597_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram16_run0 0 0 1 10 (123130640446553) true).map Grid.toRows)
private def box30597_11_gram16_right : Option (Grid 12) := box30597_11_gram16_rightRows.map Grid.ofRows
private theorem box30597_11_gram16_right_eq : splitChild? row30597Orientation.signs box30597_11_gram16_run0 0 0 1 10 (123130640446553) true = box30597_11_gram16_right := by decide +kernel

private def box30597_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram16_left.bind (run row30597Orientation.signs 8 0x4275a265547171a5a675a751a451a621))).map Grid.toRows)
private def box30597_11_gram17_run0 : Option (Grid 12) := box30597_11_gram17_run0Rows.map Grid.ofRows
private theorem box30597_11_gram17_run0_eq : (box30597_11_gram16_left.bind (run row30597Orientation.signs 8 0x4275a265547171a5a675a751a451a621)) = box30597_11_gram17_run0 := by decide +kernel

private theorem box30597_11_gram17_run : box30597_11_gram16_left.bind (run row30597Orientation.signs 8 0x4275a265547171a5a675a751a451a621) = box30597_11_gram17_run0 :=
  box30597_11_gram17_run0_eq

private def box30597_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram17_run0 0 0 1 2 (130442284004614) false).map Grid.toRows)
private def box30597_11_gram17_left : Option (Grid 12) := box30597_11_gram17_leftRows.map Grid.ofRows
private theorem box30597_11_gram17_left_eq : splitChild? row30597Orientation.signs box30597_11_gram17_run0 0 0 1 2 (130442284004614) false = box30597_11_gram17_left := by decide +kernel

private def box30597_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram17_run0 0 0 1 2 (130442284004614) true).map Grid.toRows)
private def box30597_11_gram17_right : Option (Grid 12) := box30597_11_gram17_rightRows.map Grid.ofRows
private theorem box30597_11_gram17_right_eq : splitChild? row30597Orientation.signs box30597_11_gram17_run0 0 0 1 2 (130442284004614) true = box30597_11_gram17_right := by decide +kernel

private def box30597_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram17_left.bind (run row30597Orientation.signs 25 0x714040b9b094b4a2b061904191b740766475427597b4b4a2b1a2a4715471b761a751a265b1a27152615270526052a6215021))).map Grid.toRows)
private def box30597_11_gram18_run0 : Option (Grid 12) := box30597_11_gram18_run0Rows.map Grid.ofRows
private theorem box30597_11_gram18_run0_eq : (box30597_11_gram17_left.bind (run row30597Orientation.signs 25 0x714040b9b094b4a2b061904191b740766475427597b4b4a2b1a2a4715471b761a751a265b1a27152615270526052a6215021)) = box30597_11_gram18_run0 := by decide +kernel

private theorem box30597_11_gram18_run : box30597_11_gram17_left.bind (run row30597Orientation.signs 25 0x714040b9b094b4a2b061904191b740766475427597b4b4a2b1a2a4715471b761a751a265b1a27152615270526052a6215021) = box30597_11_gram18_run0 :=
  box30597_11_gram18_run0_eq

def box30597_11_gram18 : Tree 12 := .close 25 0x714040b9b094b4a2b061904191b740766475427597b4b4a2b1a2a4715471b761a751a265b1a27152615270526052a6215021
private theorem box30597_11_gram18_checked : box30597_11_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram18_run (by decide +kernel)

private def box30597_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram17_right.bind (run row30597Orientation.signs 32 0x43b9735453707354b342537043b973546321537073546371b761b321537063507354b4a2b1a25370a2659764735453703120a675647542757354a47154714071a7515370327053204076715261527052605250213210))).map Grid.toRows)
private def box30597_11_gram19_run0 : Option (Grid 12) := box30597_11_gram19_run0Rows.map Grid.ofRows
private theorem box30597_11_gram19_run0_eq : (box30597_11_gram17_right.bind (run row30597Orientation.signs 32 0x43b9735453707354b342537043b973546321537073546371b761b321537063507354b4a2b1a25370a2659764735453703120a675647542757354a47154714071a7515370327053204076715261527052605250213210)) = box30597_11_gram19_run0 := by decide +kernel

private def box30597_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram19_run0.bind (run row30597Orientation.signs 11 0x43b9735453707354b342537043b97354632153707354))).map Grid.toRows)
private def box30597_11_gram19_run32 : Option (Grid 12) := box30597_11_gram19_run32Rows.map Grid.ofRows
private theorem box30597_11_gram19_run32_eq : (box30597_11_gram19_run0.bind (run row30597Orientation.signs 11 0x43b9735453707354b342537043b97354632153707354)) = box30597_11_gram19_run32 := by decide +kernel

private theorem box30597_11_gram19_run : box30597_11_gram17_right.bind (run row30597Orientation.signs 43 0x43b9735453707354b342537043b973546321537073546371b761b321537063507354b4a2b1a25370a2659764735453703120a675647542757354a47154714071a7515370327053204076715261527052605250213210) = box30597_11_gram19_run32 :=
  run_from_eq row30597Orientation.signs 32 11 0x43b9735453707354b342537043b973546321537073546371b761b321537063507354b4a2b1a25370a2659764735453703120a675647542757354a47154714071a7515370327053204076715261527052605250213210 box30597_11_gram19_run0_eq (box30597_11_gram19_run32_eq)

private def box30597_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram19_run32 0 0 1 10 (114621593089037) false).map Grid.toRows)
private def box30597_11_gram19_left : Option (Grid 12) := box30597_11_gram19_leftRows.map Grid.ofRows
private theorem box30597_11_gram19_left_eq : splitChild? row30597Orientation.signs box30597_11_gram19_run32 0 0 1 10 (114621593089037) false = box30597_11_gram19_left := by decide +kernel

private def box30597_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram19_run32 0 0 1 10 (114621593089037) true).map Grid.toRows)
private def box30597_11_gram19_right : Option (Grid 12) := box30597_11_gram19_rightRows.map Grid.ofRows
private theorem box30597_11_gram19_right_eq : splitChild? row30597Orientation.signs box30597_11_gram19_run32 0 0 1 10 (114621593089037) true = box30597_11_gram19_right := by decide +kernel

private def box30597_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram19_left.bind (run row30597Orientation.signs 22 0xb093b361b06190416370b1607340314043b940b9b093b342b061904143b991b797b4b4a2b1a2b342a471a751))).map Grid.toRows)
private def box30597_11_gram20_run0 : Option (Grid 12) := box30597_11_gram20_run0Rows.map Grid.ofRows
private theorem box30597_11_gram20_run0_eq : (box30597_11_gram19_left.bind (run row30597Orientation.signs 22 0xb093b361b06190416370b1607340314043b940b9b093b342b061904143b991b797b4b4a2b1a2b342a471a751)) = box30597_11_gram20_run0 := by decide +kernel

private theorem box30597_11_gram20_run : box30597_11_gram19_left.bind (run row30597Orientation.signs 22 0xb093b361b06190416370b1607340314043b940b9b093b342b061904143b991b797b4b4a2b1a2b342a471a751) = box30597_11_gram20_run0 :=
  box30597_11_gram20_run0_eq

def box30597_11_gram20 : Tree 12 := .close 22 0xb093b361b06190416370b1607340314043b940b9b093b342b061904143b991b797b4b4a2b1a2b342a471a751
private theorem box30597_11_gram20_checked : box30597_11_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram20_run (by decide +kernel)

private def box30597_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram19_right.bind (run row30597Orientation.signs 24 0xb093b0a2a2b1b261a0619041a6b0b370b760b16091b7a0b6b093b761b361b0619041b321637091b77354b1a2a0515370))).map Grid.toRows)
private def box30597_11_gram21_run0 : Option (Grid 12) := box30597_11_gram21_run0Rows.map Grid.ofRows
private theorem box30597_11_gram21_run0_eq : (box30597_11_gram19_right.bind (run row30597Orientation.signs 24 0xb093b0a2a2b1b261a0619041a6b0b370b760b16091b7a0b6b093b761b361b0619041b321637091b77354b1a2a0515370)) = box30597_11_gram21_run0 := by decide +kernel

private theorem box30597_11_gram21_run : box30597_11_gram19_right.bind (run row30597Orientation.signs 24 0xb093b0a2a2b1b261a0619041a6b0b370b760b16091b7a0b6b093b761b361b0619041b321637091b77354b1a2a0515370) = box30597_11_gram21_run0 :=
  box30597_11_gram21_run0_eq

def box30597_11_gram21 : Tree 12 := .close 24 0xb093b0a2a2b1b261a0619041a6b0b370b760b16091b7a0b6b093b761b361b0619041b321637091b77354b1a2a0515370
private theorem box30597_11_gram21_checked : box30597_11_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram21_run (by decide +kernel)

def box30597_11_gram19 : Tree 12 := .split 43 0x43b9735453707354b342537043b973546321537073546371b761b321537063507354b4a2b1a25370a2659764735453703120a675647542757354a47154714071a7515370327053204076715261527052605250213210 1 10 (114621593089037) box30597_11_gram20 box30597_11_gram21
private theorem box30597_11_gram19_checked : box30597_11_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram19_run box30597_11_gram19_left_eq box30597_11_gram19_right_eq box30597_11_gram20_checked box30597_11_gram21_checked

def box30597_11_gram17 : Tree 12 := .split 8 0x4275a265547171a5a675a751a451a621 1 2 (130442284004614) box30597_11_gram18 box30597_11_gram19
private theorem box30597_11_gram17_checked : box30597_11_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram17_run box30597_11_gram17_left_eq box30597_11_gram17_right_eq box30597_11_gram18_checked box30597_11_gram19_checked

private theorem box30597_11_gram22_run : box30597_11_gram16_right.bind (run row30597Orientation.signs 0 0x0) = box30597_11_gram16_right :=
  run_from_zero row30597Orientation.signs 0 box30597_11_gram16_right

private def box30597_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram16_right 0 0 1 2 (130442284004614) false).map Grid.toRows)
private def box30597_11_gram22_left : Option (Grid 12) := box30597_11_gram22_leftRows.map Grid.ofRows
private theorem box30597_11_gram22_left_eq : splitChild? row30597Orientation.signs box30597_11_gram16_right 0 0 1 2 (130442284004614) false = box30597_11_gram22_left := by decide +kernel

private def box30597_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram16_right 0 0 1 2 (130442284004614) true).map Grid.toRows)
private def box30597_11_gram22_right : Option (Grid 12) := box30597_11_gram22_rightRows.map Grid.ofRows
private theorem box30597_11_gram22_right_eq : splitChild? row30597Orientation.signs box30597_11_gram16_right 0 0 1 2 (130442284004614) true = box30597_11_gram22_right := by decide +kernel

private def box30597_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram22_left.bind (run row30597Orientation.signs 27 0x40b9904140b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a6215021))).map Grid.toRows)
private def box30597_11_gram23_run0 : Option (Grid 12) := box30597_11_gram23_run0Rows.map Grid.ofRows
private theorem box30597_11_gram23_run0_eq : (box30597_11_gram22_left.bind (run row30597Orientation.signs 27 0x40b9904140b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a6215021)) = box30597_11_gram23_run0 := by decide +kernel

private theorem box30597_11_gram23_run : box30597_11_gram22_left.bind (run row30597Orientation.signs 27 0x40b9904140b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a6215021) = box30597_11_gram23_run0 :=
  box30597_11_gram23_run0_eq

def box30597_11_gram23 : Tree 12 := .close 27 0x40b9904140b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a6215021
private theorem box30597_11_gram23_checked : box30597_11_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram23_run (by decide +kernel)

private def box30597_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram22_right.bind (run row30597Orientation.signs 32 0xa0b6b093a0619041a6b0b370b76073a891b7b0939043b761b361b061b16043b9b093b361a370637073a8b3716321a37073a863716351a370537073a89041a37091b797647354b4a2a47153703120a47564754275735454714071b761b061a75153703270732053204076b1a27152615270526052a251a051a62150213210))).map Grid.toRows)
private def box30597_11_gram24_run0 : Option (Grid 12) := box30597_11_gram24_run0Rows.map Grid.ofRows
private theorem box30597_11_gram24_run0_eq : (box30597_11_gram22_right.bind (run row30597Orientation.signs 32 0xa0b6b093a0619041a6b0b370b76073a891b7b0939043b761b361b061b16043b9b093b361a370637073a8b3716321a37073a863716351a370537073a89041a37091b797647354b4a2a47153703120a47564754275735454714071b761b061a75153703270732053204076b1a27152615270526052a251a051a62150213210)) = box30597_11_gram24_run0 := by decide +kernel

private def box30597_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram24_run0.bind (run row30597Orientation.signs 31 0xa0b6b093a0619041a6b0b370b76073a891b7b0939043b761b361b061b16043b9b093b361a370637073a8b3716321a37073a863716351a370537073a89041))).map Grid.toRows)
private def box30597_11_gram24_run32 : Option (Grid 12) := box30597_11_gram24_run32Rows.map Grid.ofRows
private theorem box30597_11_gram24_run32_eq : (box30597_11_gram24_run0.bind (run row30597Orientation.signs 31 0xa0b6b093a0619041a6b0b370b76073a891b7b0939043b761b361b061b16043b9b093b361a370637073a8b3716321a37073a863716351a370537073a89041)) = box30597_11_gram24_run32 := by decide +kernel

private theorem box30597_11_gram24_run : box30597_11_gram22_right.bind (run row30597Orientation.signs 63 0xa0b6b093a0619041a6b0b370b76073a891b7b0939043b761b361b061b16043b9b093b361a370637073a8b3716321a37073a863716351a370537073a89041a37091b797647354b4a2a47153703120a47564754275735454714071b761b061a75153703270732053204076b1a27152615270526052a251a051a62150213210) = box30597_11_gram24_run32 :=
  run_from_eq row30597Orientation.signs 32 31 0xa0b6b093a0619041a6b0b370b76073a891b7b0939043b761b361b061b16043b9b093b361a370637073a8b3716321a37073a863716351a370537073a89041a37091b797647354b4a2a47153703120a47564754275735454714071b761b061a75153703270732053204076b1a27152615270526052a251a051a62150213210 box30597_11_gram24_run0_eq (box30597_11_gram24_run32_eq)

def box30597_11_gram24 : Tree 12 := .close 63 0xa0b6b093a0619041a6b0b370b76073a891b7b0939043b761b361b061b16043b9b093b361a370637073a8b3716321a37073a863716351a370537073a89041a37091b797647354b4a2a47153703120a47564754275735454714071b761b061a75153703270732053204076b1a27152615270526052a251a051a62150213210
private theorem box30597_11_gram24_checked : box30597_11_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram24_run (by decide +kernel)

def box30597_11_gram22 : Tree 12 := .split 0 0x0 1 2 (130442284004614) box30597_11_gram23 box30597_11_gram24
private theorem box30597_11_gram22_checked : box30597_11_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram22_run box30597_11_gram22_left_eq box30597_11_gram22_right_eq box30597_11_gram23_checked box30597_11_gram24_checked

def box30597_11_gram16 : Tree 12 := .split 7 0x647564525471b062715260525021 1 10 (123130640446553) box30597_11_gram17 box30597_11_gram22
private theorem box30597_11_gram16_checked : box30597_11_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram16_run box30597_11_gram16_left_eq box30597_11_gram16_right_eq box30597_11_gram17_checked box30597_11_gram22_checked

private def box30597_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram15_right.bind (run row30597Orientation.signs 5 0xb0626052502131203210))).map Grid.toRows)
private def box30597_11_gram25_run0 : Option (Grid 12) := box30597_11_gram25_run0Rows.map Grid.ofRows
private theorem box30597_11_gram25_run0_eq : (box30597_11_gram15_right.bind (run row30597Orientation.signs 5 0xb0626052502131203210)) = box30597_11_gram25_run0 := by decide +kernel

private theorem box30597_11_gram25_run : box30597_11_gram15_right.bind (run row30597Orientation.signs 5 0xb0626052502131203210) = box30597_11_gram25_run0 :=
  box30597_11_gram25_run0_eq

private def box30597_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram25_run0 0 0 1 10 (123130640446553) false).map Grid.toRows)
private def box30597_11_gram25_left : Option (Grid 12) := box30597_11_gram25_leftRows.map Grid.ofRows
private theorem box30597_11_gram25_left_eq : splitChild? row30597Orientation.signs box30597_11_gram25_run0 0 0 1 10 (123130640446553) false = box30597_11_gram25_left := by decide +kernel

private def box30597_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram25_run0 0 0 1 10 (123130640446553) true).map Grid.toRows)
private def box30597_11_gram25_right : Option (Grid 12) := box30597_11_gram25_rightRows.map Grid.ofRows
private theorem box30597_11_gram25_right_eq : splitChild? row30597Orientation.signs box30597_11_gram25_run0 0 0 1 10 (123130640446553) true = box30597_11_gram25_right := by decide +kernel

private theorem box30597_11_gram26_run : box30597_11_gram25_left.bind (run row30597Orientation.signs 0 0x0) = box30597_11_gram25_left :=
  run_from_zero row30597Orientation.signs 0 box30597_11_gram25_left

private def box30597_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram25_left 0 0 1 2 (157494948647764) false).map Grid.toRows)
private def box30597_11_gram26_left : Option (Grid 12) := box30597_11_gram26_leftRows.map Grid.ofRows
private theorem box30597_11_gram26_left_eq : splitChild? row30597Orientation.signs box30597_11_gram25_left 0 0 1 2 (157494948647764) false = box30597_11_gram26_left := by decide +kernel

private def box30597_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram25_left 0 0 1 2 (157494948647764) true).map Grid.toRows)
private def box30597_11_gram26_right : Option (Grid 12) := box30597_11_gram26_rightRows.map Grid.ofRows
private theorem box30597_11_gram26_right_eq : splitChild? row30597Orientation.signs box30597_11_gram25_left 0 0 1 2 (157494948647764) true = box30597_11_gram26_right := by decide +kernel

private def box30597_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram26_left.bind (run row30597Orientation.signs 32 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a86371a370317073a8a3707354a061a451405153703120a67573545471a751a651537032707320632053107152615270526052a0515021))).map Grid.toRows)
private def box30597_11_gram27_run0 : Option (Grid 12) := box30597_11_gram27_run0Rows.map Grid.ofRows
private theorem box30597_11_gram27_run0_eq : (box30597_11_gram26_left.bind (run row30597Orientation.signs 32 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a86371a370317073a8a3707354a061a451405153703120a67573545471a751a651537032707320632053107152615270526052a0515021)) = box30597_11_gram27_run0 := by decide +kernel

private def box30597_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram27_run0.bind (run row30597Orientation.signs 10 0x73a8a37073a8a37073a8a37073a8a37073a8a370))).map Grid.toRows)
private def box30597_11_gram27_run32 : Option (Grid 12) := box30597_11_gram27_run32Rows.map Grid.ofRows
private theorem box30597_11_gram27_run32_eq : (box30597_11_gram27_run0.bind (run row30597Orientation.signs 10 0x73a8a37073a8a37073a8a37073a8a37073a8a370)) = box30597_11_gram27_run32 := by decide +kernel

private theorem box30597_11_gram27_run : box30597_11_gram26_left.bind (run row30597Orientation.signs 42 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a86371a370317073a8a3707354a061a451405153703120a67573545471a751a651537032707320632053107152615270526052a0515021) = box30597_11_gram27_run32 :=
  run_from_eq row30597Orientation.signs 32 10 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a86371a370317073a8a3707354a061a451405153703120a67573545471a751a651537032707320632053107152615270526052a0515021 box30597_11_gram27_run0_eq (box30597_11_gram27_run32_eq)

private def box30597_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram27_run32 0 0 1 10 (114621593089037) false).map Grid.toRows)
private def box30597_11_gram27_left : Option (Grid 12) := box30597_11_gram27_leftRows.map Grid.ofRows
private theorem box30597_11_gram27_left_eq : splitChild? row30597Orientation.signs box30597_11_gram27_run32 0 0 1 10 (114621593089037) false = box30597_11_gram27_left := by decide +kernel

private def box30597_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram27_run32 0 0 1 10 (114621593089037) true).map Grid.toRows)
private def box30597_11_gram27_right : Option (Grid 12) := box30597_11_gram27_rightRows.map Grid.ofRows
private theorem box30597_11_gram27_right_eq : splitChild? row30597Orientation.signs box30597_11_gram27_run32 0 0 1 10 (114621593089037) true = box30597_11_gram27_right := by decide +kernel

private def box30597_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram27_left.bind (run row30597Orientation.signs 32 0xa2b1b26121a0b160a210a0b6b0939043b371316063ba43b973a8a265b371b761b061a3706370317073a8a675b4a2b1a242a1a471a061a751a651a251a051a370))).map Grid.toRows)
private def box30597_11_gram28_run0 : Option (Grid 12) := box30597_11_gram28_run0Rows.map Grid.ofRows
private theorem box30597_11_gram28_run0_eq : (box30597_11_gram27_left.bind (run row30597Orientation.signs 32 0xa2b1b26121a0b160a210a0b6b0939043b371316063ba43b973a8a265b371b761b061a3706370317073a8a675b4a2b1a242a1a471a061a751a651a251a051a370)) = box30597_11_gram28_run0 := by decide +kernel

private theorem box30597_11_gram28_run : box30597_11_gram27_left.bind (run row30597Orientation.signs 32 0xa2b1b26121a0b160a210a0b6b0939043b371316063ba43b973a8a265b371b761b061a3706370317073a8a675b4a2b1a242a1a471a061a751a651a251a051a370) = box30597_11_gram28_run0 :=
  box30597_11_gram28_run0_eq

def box30597_11_gram28 : Tree 12 := .close 32 0xa2b1b26121a0b160a210a0b6b0939043b371316063ba43b973a8a265b371b761b061a3706370317073a8a675b4a2b1a242a1a471a061a751a651a251a051a370
private theorem box30597_11_gram28_checked : box30597_11_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram28_run (by decide +kernel)

private def box30597_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram27_right.bind (run row30597Orientation.signs 17 0xa0b6b093a073904373b143b9b371b761317073a8b4a2b1a242a1a471a751a251a051))).map Grid.toRows)
private def box30597_11_gram29_run0 : Option (Grid 12) := box30597_11_gram29_run0Rows.map Grid.ofRows
private theorem box30597_11_gram29_run0_eq : (box30597_11_gram27_right.bind (run row30597Orientation.signs 17 0xa0b6b093a073904373b143b9b371b761317073a8b4a2b1a242a1a471a751a251a051)) = box30597_11_gram29_run0 := by decide +kernel

private theorem box30597_11_gram29_run : box30597_11_gram27_right.bind (run row30597Orientation.signs 17 0xa0b6b093a073904373b143b9b371b761317073a8b4a2b1a242a1a471a751a251a051) = box30597_11_gram29_run0 :=
  box30597_11_gram29_run0_eq

def box30597_11_gram29 : Tree 12 := .close 17 0xa0b6b093a073904373b143b9b371b761317073a8b4a2b1a242a1a471a751a251a051
private theorem box30597_11_gram29_checked : box30597_11_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram29_run (by decide +kernel)

def box30597_11_gram27 : Tree 12 := .split 42 0x73a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a8a37073a86371a370317073a8a3707354a061a451405153703120a67573545471a751a651537032707320632053107152615270526052a0515021 1 10 (114621593089037) box30597_11_gram28 box30597_11_gram29
private theorem box30597_11_gram27_checked : box30597_11_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram27_run box30597_11_gram27_left_eq box30597_11_gram27_right_eq box30597_11_gram28_checked box30597_11_gram29_checked

private def box30597_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram26_right.bind (run row30597Orientation.signs 32 0xa210a0b6b083b871b371b8618061317073a881a78175a265a37085a7a6757354705260525471b761b061a0615061a751a65153707320532032106175b1a27152615270526052a25150213120))).map Grid.toRows)
private def box30597_11_gram30_run0 : Option (Grid 12) := box30597_11_gram30_run0Rows.map Grid.ofRows
private theorem box30597_11_gram30_run0_eq : (box30597_11_gram26_right.bind (run row30597Orientation.signs 32 0xa210a0b6b083b871b371b8618061317073a881a78175a265a37085a7a6757354705260525471b761b061a0615061a751a65153707320532032106175b1a27152615270526052a25150213120)) = box30597_11_gram30_run0 := by decide +kernel

private def box30597_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram30_run0.bind (run row30597Orientation.signs 6 0xa210a0b6b083b871b371b861))).map Grid.toRows)
private def box30597_11_gram30_run32 : Option (Grid 12) := box30597_11_gram30_run32Rows.map Grid.ofRows
private theorem box30597_11_gram30_run32_eq : (box30597_11_gram30_run0.bind (run row30597Orientation.signs 6 0xa210a0b6b083b871b371b861)) = box30597_11_gram30_run32 := by decide +kernel

private theorem box30597_11_gram30_run : box30597_11_gram26_right.bind (run row30597Orientation.signs 38 0xa210a0b6b083b871b371b8618061317073a881a78175a265a37085a7a6757354705260525471b761b061a0615061a751a65153707320532032106175b1a27152615270526052a25150213120) = box30597_11_gram30_run32 :=
  run_from_eq row30597Orientation.signs 32 6 0xa210a0b6b083b871b371b8618061317073a881a78175a265a37085a7a6757354705260525471b761b061a0615061a751a65153707320532032106175b1a27152615270526052a25150213120 box30597_11_gram30_run0_eq (box30597_11_gram30_run32_eq)

def box30597_11_gram30 : Tree 12 := .close 38 0xa210a0b6b083b871b371b8618061317073a881a78175a265a37085a7a6757354705260525471b761b061a0615061a751a65153707320532032106175b1a27152615270526052a25150213120
private theorem box30597_11_gram30_checked : box30597_11_gram30.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram30_run (by decide +kernel)

def box30597_11_gram26 : Tree 12 := .split 0 0x0 1 2 (157494948647764) box30597_11_gram27 box30597_11_gram30
private theorem box30597_11_gram26_checked : box30597_11_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram26_run box30597_11_gram26_left_eq box30597_11_gram26_right_eq box30597_11_gram27_checked box30597_11_gram30_checked

private theorem box30597_11_gram31_run : box30597_11_gram25_right.bind (run row30597Orientation.signs 0 0x0) = box30597_11_gram25_right :=
  run_from_zero row30597Orientation.signs 0 box30597_11_gram25_right

private def box30597_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram25_right 0 0 1 2 (157494948647764) false).map Grid.toRows)
private def box30597_11_gram31_left : Option (Grid 12) := box30597_11_gram31_leftRows.map Grid.ofRows
private theorem box30597_11_gram31_left_eq : splitChild? row30597Orientation.signs box30597_11_gram25_right 0 0 1 2 (157494948647764) false = box30597_11_gram31_left := by decide +kernel

private def box30597_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram25_right 0 0 1 2 (157494948647764) true).map Grid.toRows)
private def box30597_11_gram31_right : Option (Grid 12) := box30597_11_gram31_rightRows.map Grid.ofRows
private theorem box30597_11_gram31_right_eq : splitChild? row30597Orientation.signs box30597_11_gram25_right 0 0 1 2 (157494948647764) true = box30597_11_gram31_right := by decide +kernel

private def box30597_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram31_left.bind (run row30597Orientation.signs 32 0xb173b16363b16371316073a863b1b371a37073a873b1a370317073a86371a370317073a8a37073545471b761a7516370537063205310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_11_gram32_run0 : Option (Grid 12) := box30597_11_gram32_run0Rows.map Grid.ofRows
private theorem box30597_11_gram32_run0_eq : (box30597_11_gram31_left.bind (run row30597Orientation.signs 32 0xb173b16363b16371316073a863b1b371a37073a873b1a370317073a86371a370317073a8a37073545471b761a7516370537063205310b1a27152615270526052a251a0515021)) = box30597_11_gram32_run0 := by decide +kernel

private def box30597_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram32_run0.bind (run row30597Orientation.signs 3 0xb173b16363b1))).map Grid.toRows)
private def box30597_11_gram32_run32 : Option (Grid 12) := box30597_11_gram32_run32Rows.map Grid.ofRows
private theorem box30597_11_gram32_run32_eq : (box30597_11_gram32_run0.bind (run row30597Orientation.signs 3 0xb173b16363b1)) = box30597_11_gram32_run32 := by decide +kernel

private theorem box30597_11_gram32_run : box30597_11_gram31_left.bind (run row30597Orientation.signs 35 0xb173b16363b16371316073a863b1b371a37073a873b1a370317073a86371a370317073a8a37073545471b761a7516370537063205310b1a27152615270526052a251a0515021) = box30597_11_gram32_run32 :=
  run_from_eq row30597Orientation.signs 32 3 0xb173b16363b16371316073a863b1b371a37073a873b1a370317073a86371a370317073a8a37073545471b761a7516370537063205310b1a27152615270526052a251a0515021 box30597_11_gram32_run0_eq (box30597_11_gram32_run32_eq)

def box30597_11_gram32 : Tree 12 := .close 35 0xb173b16363b16371316073a863b1b371a37073a873b1a370317073a86371a370317073a8a37073545471b761a7516370537063205310b1a27152615270526052a251a0515021
private theorem box30597_11_gram32_checked : box30597_11_gram32.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box30597_11_gram32_run (by decide +kernel)

private def box30597_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram31_right.bind (run row30597Orientation.signs 27 0xa0b6b083b871b371317073a881a781758075a37085a7a67573545471b761a751a6515370b1a27152615270526052a251a05150215320))).map Grid.toRows)
private def box30597_11_gram33_run0 : Option (Grid 12) := box30597_11_gram33_run0Rows.map Grid.ofRows
private theorem box30597_11_gram33_run0_eq : (box30597_11_gram31_right.bind (run row30597Orientation.signs 27 0xa0b6b083b871b371317073a881a781758075a37085a7a67573545471b761a751a6515370b1a27152615270526052a251a05150215320)) = box30597_11_gram33_run0 := by decide +kernel

private theorem box30597_11_gram33_run : box30597_11_gram31_right.bind (run row30597Orientation.signs 27 0xa0b6b083b871b371317073a881a781758075a37085a7a67573545471b761a751a6515370b1a27152615270526052a251a05150215320) = box30597_11_gram33_run0 :=
  box30597_11_gram33_run0_eq

def box30597_11_gram33 : Tree 12 := .close 27 0xa0b6b083b871b371317073a881a781758075a37085a7a67573545471b761a751a6515370b1a27152615270526052a251a05150215320
private theorem box30597_11_gram33_checked : box30597_11_gram33.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box30597_11_gram33_run (by decide +kernel)

def box30597_11_gram31 : Tree 12 := .split 0 0x0 1 2 (157494948647764) box30597_11_gram32 box30597_11_gram33
private theorem box30597_11_gram31_checked : box30597_11_gram31.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram31_run box30597_11_gram31_left_eq box30597_11_gram31_right_eq box30597_11_gram32_checked box30597_11_gram33_checked

def box30597_11_gram25 : Tree 12 := .split 5 0xb0626052502131203210 1 10 (123130640446553) box30597_11_gram26 box30597_11_gram31
private theorem box30597_11_gram25_checked : box30597_11_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram25_run box30597_11_gram25_left_eq box30597_11_gram25_right_eq box30597_11_gram26_checked box30597_11_gram31_checked

def box30597_11_gram15 : Tree 12 := .split 0 0x0 1 2 (143968616326189) box30597_11_gram16 box30597_11_gram25
private theorem box30597_11_gram15_checked : box30597_11_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram15_run box30597_11_gram15_left_eq box30597_11_gram15_right_eq box30597_11_gram16_checked box30597_11_gram25_checked

def box30597_11_gram3 : Tree 12 := .split 1 0x3210 1 10 (106112545731522) box30597_11_gram4 box30597_11_gram15
private theorem box30597_11_gram3_checked : box30597_11_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_11_gram3_run box30597_11_gram3_left_eq box30597_11_gram3_right_eq box30597_11_gram4_checked box30597_11_gram15_checked

def box30597_11_gram1 : Tree 12 := .split 4 0xb1a571a521a5a051 1 2 (116915951683039) box30597_11_gram2 box30597_11_gram3
theorem box30597_11_gram1_checked : box30597_11_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_11_gram1_run box30597_11_gram1_left_eq box30597_11_gram1_right_eq box30597_11_gram2_checked box30597_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

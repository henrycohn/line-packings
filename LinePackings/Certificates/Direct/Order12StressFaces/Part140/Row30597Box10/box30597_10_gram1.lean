module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box10.Bounds

/-! # Gram checks for row 30597 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051))).map Grid.toRows)
private def box30597_10_gram1_run0 : Option (Grid 12) := box30597_10_gram1_run0Rows.map Grid.ofRows
private theorem box30597_10_gram1_run0_eq : (box30597_10_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051)) = box30597_10_gram1_run0 := by decide +kernel

private theorem box30597_10_gram1_run : box30597_10_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051) = box30597_10_gram1_run0 :=
  box30597_10_gram1_run0_eq

private def box30597_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram1_run0 0 0 1 2 (117561831487579) false).map Grid.toRows)
private def box30597_10_gram1_left : Option (Grid 12) := box30597_10_gram1_leftRows.map Grid.ofRows
private theorem box30597_10_gram1_left_eq : splitChild? row30597Orientation.signs box30597_10_gram1_run0 0 0 1 2 (117561831487579) false = box30597_10_gram1_left := by decide +kernel

private def box30597_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram1_run0 0 0 1 2 (117561831487579) true).map Grid.toRows)
private def box30597_10_gram1_right : Option (Grid 12) := box30597_10_gram1_rightRows.map Grid.ofRows
private theorem box30597_10_gram1_right_eq : splitChild? row30597Orientation.signs box30597_10_gram1_run0 0 0 1 2 (117561831487579) true = box30597_10_gram1_right := by decide +kernel

private def box30597_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram1_left.bind (run row30597Orientation.signs 32 0xa210a0b6a6752175a075a265b0947154b4a260525471a751405190415041a621a421502140b991b7b07642752175b765a26597b4b0947154b4a2b1a27152705260525471b7619041a621a4215021402191b7b5764275a1752175b76597b47154b5a2b4a2b1a271525471b761a421b5764275a1752175b765a2657154b5a2b1a271525471b7614051a621b57640766475a1752175a2657154b1a2715270525471b761a6215021a475a1752175a765a2657154b1a2b062645271525471a6212175a2657152a621))).map Grid.toRows)
private def box30597_10_gram2_run0 : Option (Grid 12) := box30597_10_gram2_run0Rows.map Grid.ofRows
private theorem box30597_10_gram2_run0_eq : (box30597_10_gram1_left.bind (run row30597Orientation.signs 32 0xa210a0b6a6752175a075a265b0947154b4a260525471a751405190415041a621a421502140b991b7b07642752175b765a26597b4b0947154b4a2b1a27152705260525471b7619041a621a4215021402191b7b5764275a1752175b76597b47154b5a2b4a2b1a271525471b761a421b5764275a1752175b765a2657154b5a2b1a271525471b7614051a621b57640766475a1752175a2657154b1a2715270525471b761a6215021a475a1752175a765a2657154b1a2b062645271525471a6212175a2657152a621)) = box30597_10_gram2_run0 := by decide +kernel

private def box30597_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram2_run0.bind (run row30597Orientation.signs 32 0xa210a0b6a6752175a075a265b0947154b4a260525471a751405190415041a621a421502140b991b7b07642752175b765a26597b4b0947154b4a2b1a27152705260525471b7619041a621a4215021402191b7b5764275a1752175b76597b47154b5a2b4a2b1a271525471b761a421b5764275a1752175b765a2657154b5a2b1a271525471b761))).map Grid.toRows)
private def box30597_10_gram2_run32 : Option (Grid 12) := box30597_10_gram2_run32Rows.map Grid.ofRows
private theorem box30597_10_gram2_run32_eq : (box30597_10_gram2_run0.bind (run row30597Orientation.signs 32 0xa210a0b6a6752175a075a265b0947154b4a260525471a751405190415041a621a421502140b991b7b07642752175b765a26597b4b0947154b4a2b1a27152705260525471b7619041a621a4215021402191b7b5764275a1752175b76597b47154b5a2b4a2b1a271525471b761a421b5764275a1752175b765a2657154b5a2b1a271525471b761)) = box30597_10_gram2_run32 := by decide +kernel

private def box30597_10_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram2_run32.bind (run row30597Orientation.signs 32 0xa210a0b6a6752175a075a265b0947154b4a260525471a751405190415041a621a421502140b991b7b07642752175b765a26597b4b0947154b4a2b1a27152705260525471b761))).map Grid.toRows)
private def box30597_10_gram2_run64 : Option (Grid 12) := box30597_10_gram2_run64Rows.map Grid.ofRows
private theorem box30597_10_gram2_run64_eq : (box30597_10_gram2_run32.bind (run row30597Orientation.signs 32 0xa210a0b6a6752175a075a265b0947154b4a260525471a751405190415041a621a421502140b991b7b07642752175b765a26597b4b0947154b4a2b1a27152705260525471b761)) = box30597_10_gram2_run64 := by decide +kernel

private def box30597_10_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram2_run64.bind (run row30597Orientation.signs 3 0xa210a0b6a675))).map Grid.toRows)
private def box30597_10_gram2_run96 : Option (Grid 12) := box30597_10_gram2_run96Rows.map Grid.ofRows
private theorem box30597_10_gram2_run96_eq : (box30597_10_gram2_run64.bind (run row30597Orientation.signs 3 0xa210a0b6a675)) = box30597_10_gram2_run96 := by decide +kernel

private theorem box30597_10_gram2_run : box30597_10_gram1_left.bind (run row30597Orientation.signs 99 0xa210a0b6a6752175a075a265b0947154b4a260525471a751405190415041a621a421502140b991b7b07642752175b765a26597b4b0947154b4a2b1a27152705260525471b7619041a621a4215021402191b7b5764275a1752175b76597b47154b5a2b4a2b1a271525471b761a421b5764275a1752175b765a2657154b5a2b1a271525471b7614051a621b57640766475a1752175a2657154b1a2715270525471b761a6215021a475a1752175a765a2657154b1a2b062645271525471a6212175a2657152a621) = box30597_10_gram2_run96 :=
  run_from_eq row30597Orientation.signs 32 67 0xa210a0b6a6752175a075a265b0947154b4a260525471a751405190415041a621a421502140b991b7b07642752175b765a26597b4b0947154b4a2b1a27152705260525471b7619041a621a4215021402191b7b5764275a1752175b76597b47154b5a2b4a2b1a271525471b761a421b5764275a1752175b765a2657154b5a2b1a271525471b7614051a621b57640766475a1752175a2657154b1a2715270525471b761a6215021a475a1752175a765a2657154b1a2b062645271525471a6212175a2657152a621 box30597_10_gram2_run0_eq (run_from_eq row30597Orientation.signs 32 35 0xa210a0b6a6752175a075a265b0947154b4a260525471a751405190415041a621a421502140b991b7b07642752175b765a26597b4b0947154b4a2b1a27152705260525471b7619041a621a4215021402191b7b5764275a1752175b76597b47154b5a2b4a2b1a271525471b761a421b5764275a1752175b765a2657154b5a2b1a271525471b761 box30597_10_gram2_run32_eq (run_from_eq row30597Orientation.signs 32 3 0xa210a0b6a6752175a075a265b0947154b4a260525471a751405190415041a621a421502140b991b7b07642752175b765a26597b4b0947154b4a2b1a27152705260525471b761 box30597_10_gram2_run64_eq (box30597_10_gram2_run96_eq)))

def box30597_10_gram2 : Tree 12 := .close 99 0xa210a0b6a6752175a075a265b0947154b4a260525471a751405190415041a621a421502140b991b7b07642752175b765a26597b4b0947154b4a2b1a27152705260525471b7619041a621a4215021402191b7b5764275a1752175b76597b47154b5a2b4a2b1a271525471b761a421b5764275a1752175b765a2657154b5a2b1a271525471b7614051a621b57640766475a1752175a2657154b1a2715270525471b761a6215021a475a1752175a765a2657154b1a2b062645271525471a6212175a2657152a621
private theorem box30597_10_gram2_checked : box30597_10_gram2.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram2_run (by decide +kernel)

private def box30597_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30597_10_gram3_run0 : Option (Grid 12) := box30597_10_gram3_run0Rows.map Grid.ofRows
private theorem box30597_10_gram3_run0_eq : (box30597_10_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_10_gram3_run0 := by decide +kernel

private theorem box30597_10_gram3_run : box30597_10_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_10_gram3_run0 :=
  box30597_10_gram3_run0_eq

private def box30597_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram3_run0 0 0 1 10 (103448004713465) false).map Grid.toRows)
private def box30597_10_gram3_left : Option (Grid 12) := box30597_10_gram3_leftRows.map Grid.ofRows
private theorem box30597_10_gram3_left_eq : splitChild? row30597Orientation.signs box30597_10_gram3_run0 0 0 1 10 (103448004713465) false = box30597_10_gram3_left := by decide +kernel

private def box30597_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram3_run0 0 0 1 10 (103448004713465) true).map Grid.toRows)
private def box30597_10_gram3_right : Option (Grid 12) := box30597_10_gram3_rightRows.map Grid.ofRows
private theorem box30597_10_gram3_right_eq : splitChild? row30597Orientation.signs box30597_10_gram3_run0 0 0 1 10 (103448004713465) true = box30597_10_gram3_right := by decide +kernel

private def box30597_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651))).map Grid.toRows)
private def box30597_10_gram4_run0 : Option (Grid 12) := box30597_10_gram4_run0Rows.map Grid.ofRows
private theorem box30597_10_gram4_run0_eq : (box30597_10_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651)) = box30597_10_gram4_run0 := by decide +kernel

private theorem box30597_10_gram4_run : box30597_10_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651) = box30597_10_gram4_run0 :=
  box30597_10_gram4_run0_eq

private def box30597_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram4_run0 0 0 1 2 (149720018639353) false).map Grid.toRows)
private def box30597_10_gram4_left : Option (Grid 12) := box30597_10_gram4_leftRows.map Grid.ofRows
private theorem box30597_10_gram4_left_eq : splitChild? row30597Orientation.signs box30597_10_gram4_run0 0 0 1 2 (149720018639353) false = box30597_10_gram4_left := by decide +kernel

private def box30597_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram4_run0 0 0 1 2 (149720018639353) true).map Grid.toRows)
private def box30597_10_gram4_right : Option (Grid 12) := box30597_10_gram4_rightRows.map Grid.ofRows
private theorem box30597_10_gram4_right_eq : splitChild? row30597Orientation.signs box30597_10_gram4_run0 0 0 1 2 (149720018639353) true = box30597_10_gram4_right := by decide +kernel

private def box30597_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram4_left.bind (run row30597Orientation.signs 8 0xa265a675a4755471a751a175b0627152))).map Grid.toRows)
private def box30597_10_gram5_run0 : Option (Grid 12) := box30597_10_gram5_run0Rows.map Grid.ofRows
private theorem box30597_10_gram5_run0_eq : (box30597_10_gram4_left.bind (run row30597Orientation.signs 8 0xa265a675a4755471a751a175b0627152)) = box30597_10_gram5_run0 := by decide +kernel

private theorem box30597_10_gram5_run : box30597_10_gram4_left.bind (run row30597Orientation.signs 8 0xa265a675a4755471a751a175b0627152) = box30597_10_gram5_run0 :=
  box30597_10_gram5_run0_eq

private def box30597_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram5_run0 0 0 1 2 (138472261661795) false).map Grid.toRows)
private def box30597_10_gram5_left : Option (Grid 12) := box30597_10_gram5_leftRows.map Grid.ofRows
private theorem box30597_10_gram5_left_eq : splitChild? row30597Orientation.signs box30597_10_gram5_run0 0 0 1 2 (138472261661795) false = box30597_10_gram5_left := by decide +kernel

private def box30597_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram5_run0 0 0 1 2 (138472261661795) true).map Grid.toRows)
private def box30597_10_gram5_right : Option (Grid 12) := box30597_10_gram5_rightRows.map Grid.ofRows
private theorem box30597_10_gram5_right_eq : splitChild? row30597Orientation.signs box30597_10_gram5_run0 0 0 1 2 (138472261661795) true = box30597_10_gram5_right := by decide +kernel

private def box30597_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram5_left.bind (run row30597Orientation.signs 14 0xa0b6b076b094b7a2b4a2a4714071a061a75140757152705260525021))).map Grid.toRows)
private def box30597_10_gram6_run0 : Option (Grid 12) := box30597_10_gram6_run0Rows.map Grid.ofRows
private theorem box30597_10_gram6_run0_eq : (box30597_10_gram5_left.bind (run row30597Orientation.signs 14 0xa0b6b076b094b7a2b4a2a4714071a061a75140757152705260525021)) = box30597_10_gram6_run0 := by decide +kernel

private theorem box30597_10_gram6_run : box30597_10_gram5_left.bind (run row30597Orientation.signs 14 0xa0b6b076b094b7a2b4a2a4714071a061a75140757152705260525021) = box30597_10_gram6_run0 :=
  box30597_10_gram6_run0_eq

def box30597_10_gram6 : Tree 12 := .close 14 0xa0b6b076b094b7a2b4a2a4714071a061a75140757152705260525021
private theorem box30597_10_gram6_checked : box30597_10_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram6_run (by decide +kernel)

private def box30597_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram5_right.bind (run row30597Orientation.signs 23 0xa0b6b094b4a2a061904191b7a675427597b4b4a2a4714071b761a751b0a64075a065b1a271526152705260525021))).map Grid.toRows)
private def box30597_10_gram7_run0 : Option (Grid 12) := box30597_10_gram7_run0Rows.map Grid.ofRows
private theorem box30597_10_gram7_run0_eq : (box30597_10_gram5_right.bind (run row30597Orientation.signs 23 0xa0b6b094b4a2a061904191b7a675427597b4b4a2a4714071b761a751b0a64075a065b1a271526152705260525021)) = box30597_10_gram7_run0 := by decide +kernel

private theorem box30597_10_gram7_run : box30597_10_gram5_right.bind (run row30597Orientation.signs 23 0xa0b6b094b4a2a061904191b7a675427597b4b4a2a4714071b761a751b0a64075a065b1a271526152705260525021) = box30597_10_gram7_run0 :=
  box30597_10_gram7_run0_eq

def box30597_10_gram7 : Tree 12 := .close 23 0xa0b6b094b4a2a061904191b7a675427597b4b4a2a4714071b761a751b0a64075a065b1a271526152705260525021
private theorem box30597_10_gram7_checked : box30597_10_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram7_run (by decide +kernel)

def box30597_10_gram5 : Tree 12 := .split 8 0xa265a675a4755471a751a175b0627152 1 2 (138472261661795) box30597_10_gram6 box30597_10_gram7
private theorem box30597_10_gram5_checked : box30597_10_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram5_run box30597_10_gram5_left_eq box30597_10_gram5_right_eq box30597_10_gram6_checked box30597_10_gram7_checked

private def box30597_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram4_right.bind (run row30597Orientation.signs 11 0xa265a4515310a6755471a7513210b062715250213120))).map Grid.toRows)
private def box30597_10_gram8_run0 : Option (Grid 12) := box30597_10_gram8_run0Rows.map Grid.ofRows
private theorem box30597_10_gram8_run0_eq : (box30597_10_gram4_right.bind (run row30597Orientation.signs 11 0xa265a4515310a6755471a7513210b062715250213120)) = box30597_10_gram8_run0 := by decide +kernel

private theorem box30597_10_gram8_run : box30597_10_gram4_right.bind (run row30597Orientation.signs 11 0xa265a4515310a6755471a7513210b062715250213120) = box30597_10_gram8_run0 :=
  box30597_10_gram8_run0_eq

private def box30597_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram8_run0 0 0 1 10 (86047392479914) false).map Grid.toRows)
private def box30597_10_gram8_left : Option (Grid 12) := box30597_10_gram8_leftRows.map Grid.ofRows
private theorem box30597_10_gram8_left_eq : splitChild? row30597Orientation.signs box30597_10_gram8_run0 0 0 1 10 (86047392479914) false = box30597_10_gram8_left := by decide +kernel

private def box30597_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram8_run0 0 0 1 10 (86047392479914) true).map Grid.toRows)
private def box30597_10_gram8_right : Option (Grid 12) := box30597_10_gram8_rightRows.map Grid.ofRows
private theorem box30597_10_gram8_right_eq : splitChild? row30597Orientation.signs box30597_10_gram8_run0 0 0 1 10 (86047392479914) true = box30597_10_gram8_right := by decide +kernel

private def box30597_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram8_left.bind (run row30597Orientation.signs 10 0xb765b5a281a5a26585a7b5a671a5a675a751a451))).map Grid.toRows)
private def box30597_10_gram9_run0 : Option (Grid 12) := box30597_10_gram9_run0Rows.map Grid.ofRows
private theorem box30597_10_gram9_run0_eq : (box30597_10_gram8_left.bind (run row30597Orientation.signs 10 0xb765b5a281a5a26585a7b5a671a5a675a751a451)) = box30597_10_gram9_run0 := by decide +kernel

private theorem box30597_10_gram9_run : box30597_10_gram8_left.bind (run row30597Orientation.signs 10 0xb765b5a281a5a26585a7b5a671a5a675a751a451) = box30597_10_gram9_run0 :=
  box30597_10_gram9_run0_eq

private def box30597_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram9_run0 0 0 1 2 (160967775616911) false).map Grid.toRows)
private def box30597_10_gram9_left : Option (Grid 12) := box30597_10_gram9_leftRows.map Grid.ofRows
private theorem box30597_10_gram9_left_eq : splitChild? row30597Orientation.signs box30597_10_gram9_run0 0 0 1 2 (160967775616911) false = box30597_10_gram9_left := by decide +kernel

private def box30597_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram9_run0 0 0 1 2 (160967775616911) true).map Grid.toRows)
private def box30597_10_gram9_right : Option (Grid 12) := box30597_10_gram9_rightRows.map Grid.ofRows
private theorem box30597_10_gram9_right_eq : splitChild? row30597Orientation.signs box30597_10_gram9_run0 0 0 1 2 (160967775616911) true = box30597_10_gram9_right := by decide +kernel

private def box30597_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram9_left.bind (run row30597Orientation.signs 32 0xa32132a03120321032ba31a881a58175a083b34242a1a4714371a0618061a451b321a3703170312031a885a781a7b1a6b276a675b4757354b7a2b1a25471a751a021a370537032707320a175a06571526152705260525021))).map Grid.toRows)
private def box30597_10_gram10_run0 : Option (Grid 12) := box30597_10_gram10_run0Rows.map Grid.ofRows
private theorem box30597_10_gram10_run0_eq : (box30597_10_gram9_left.bind (run row30597Orientation.signs 32 0xa32132a03120321032ba31a881a58175a083b34242a1a4714371a0618061a451b321a3703170312031a885a781a7b1a6b276a675b4757354b7a2b1a25471a751a021a370537032707320a175a06571526152705260525021)) = box30597_10_gram10_run0 := by decide +kernel

private def box30597_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram10_run0.bind (run row30597Orientation.signs 12 0xa32132a03120321032ba31a881a58175a083b34242a1a471))).map Grid.toRows)
private def box30597_10_gram10_run32 : Option (Grid 12) := box30597_10_gram10_run32Rows.map Grid.ofRows
private theorem box30597_10_gram10_run32_eq : (box30597_10_gram10_run0.bind (run row30597Orientation.signs 12 0xa32132a03120321032ba31a881a58175a083b34242a1a471)) = box30597_10_gram10_run32 := by decide +kernel

private theorem box30597_10_gram10_run : box30597_10_gram9_left.bind (run row30597Orientation.signs 44 0xa32132a03120321032ba31a881a58175a083b34242a1a4714371a0618061a451b321a3703170312031a885a781a7b1a6b276a675b4757354b7a2b1a25471a751a021a370537032707320a175a06571526152705260525021) = box30597_10_gram10_run32 :=
  run_from_eq row30597Orientation.signs 32 12 0xa32132a03120321032ba31a881a58175a083b34242a1a4714371a0618061a451b321a3703170312031a885a781a7b1a6b276a675b4757354b7a2b1a25471a751a021a370537032707320a175a06571526152705260525021 box30597_10_gram10_run0_eq (box30597_10_gram10_run32_eq)

def box30597_10_gram10 : Tree 12 := .close 44 0xa32132a03120321032ba31a881a58175a083b34242a1a4714371a0618061a451b321a3703170312031a885a781a7b1a6b276a675b4757354b7a2b1a25471a751a021a370537032707320a175a06571526152705260525021
private theorem box30597_10_gram10_checked : box30597_10_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram10_run (by decide +kernel)

private def box30597_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram9_right.bind (run row30597Orientation.signs 30 0xa23132a0a3703120321032ba31a77354a083b34254714371a0618061a751a3705370317081756175a065715270526052734242a1a021502131203210))).map Grid.toRows)
private def box30597_10_gram11_run0 : Option (Grid 12) := box30597_10_gram11_run0Rows.map Grid.ofRows
private theorem box30597_10_gram11_run0_eq : (box30597_10_gram9_right.bind (run row30597Orientation.signs 30 0xa23132a0a3703120321032ba31a77354a083b34254714371a0618061a751a3705370317081756175a065715270526052734242a1a021502131203210)) = box30597_10_gram11_run0 := by decide +kernel

private theorem box30597_10_gram11_run : box30597_10_gram9_right.bind (run row30597Orientation.signs 30 0xa23132a0a3703120321032ba31a77354a083b34254714371a0618061a751a3705370317081756175a065715270526052734242a1a021502131203210) = box30597_10_gram11_run0 :=
  box30597_10_gram11_run0_eq

def box30597_10_gram11 : Tree 12 := .close 30 0xa23132a0a3703120321032ba31a77354a083b34254714371a0618061a751a3705370317081756175a065715270526052734242a1a021502131203210
private theorem box30597_10_gram11_checked : box30597_10_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram11_run (by decide +kernel)

def box30597_10_gram9 : Tree 12 := .split 10 0xb765b5a281a5a26585a7b5a671a5a675a751a451 1 2 (160967775616911) box30597_10_gram10 box30597_10_gram11
private theorem box30597_10_gram9_checked : box30597_10_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram9_run box30597_10_gram9_left_eq box30597_10_gram9_right_eq box30597_10_gram10_checked box30597_10_gram11_checked

private theorem box30597_10_gram12_run : box30597_10_gram8_right.bind (run row30597Orientation.signs 0 0x0) = box30597_10_gram8_right :=
  run_from_zero row30597Orientation.signs 0 box30597_10_gram8_right

private def box30597_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram8_right 0 0 1 2 (160967775616911) false).map Grid.toRows)
private def box30597_10_gram12_left : Option (Grid 12) := box30597_10_gram12_leftRows.map Grid.ofRows
private theorem box30597_10_gram12_left_eq : splitChild? row30597Orientation.signs box30597_10_gram8_right 0 0 1 2 (160967775616911) false = box30597_10_gram12_left := by decide +kernel

private def box30597_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram8_right 0 0 1 2 (160967775616911) true).map Grid.toRows)
private def box30597_10_gram12_right : Option (Grid 12) := box30597_10_gram12_rightRows.map Grid.ofRows
private theorem box30597_10_gram12_right_eq : splitChild? row30597Orientation.signs box30597_10_gram8_right 0 0 1 2 (160967775616911) true = box30597_10_gram12_right := by decide +kernel

private def box30597_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram12_left.bind (run row30597Orientation.signs 32 0xa0b6b093a0838063904363a1b371312043b973a832a1b371a370316063ba32ba7354b3716371b761a370537031708075a2657354b4a2b1a242a1a471a061a4514051537085a7a67573545471a75153707320632071526152705260525021))).map Grid.toRows)
private def box30597_10_gram13_run0 : Option (Grid 12) := box30597_10_gram13_run0Rows.map Grid.ofRows
private theorem box30597_10_gram13_run0_eq : (box30597_10_gram12_left.bind (run row30597Orientation.signs 32 0xa0b6b093a0838063904363a1b371312043b973a832a1b371a370316063ba32ba7354b3716371b761a370537031708075a2657354b4a2b1a242a1a471a061a4514051537085a7a67573545471a75153707320632071526152705260525021)) = box30597_10_gram13_run0 := by decide +kernel

private def box30597_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram13_run0.bind (run row30597Orientation.signs 15 0xa0b6b093a0838063904363a1b371312043b973a832a1b371a370316063ba))).map Grid.toRows)
private def box30597_10_gram13_run32 : Option (Grid 12) := box30597_10_gram13_run32Rows.map Grid.ofRows
private theorem box30597_10_gram13_run32_eq : (box30597_10_gram13_run0.bind (run row30597Orientation.signs 15 0xa0b6b093a0838063904363a1b371312043b973a832a1b371a370316063ba)) = box30597_10_gram13_run32 := by decide +kernel

private theorem box30597_10_gram13_run : box30597_10_gram12_left.bind (run row30597Orientation.signs 47 0xa0b6b093a0838063904363a1b371312043b973a832a1b371a370316063ba32ba7354b3716371b761a370537031708075a2657354b4a2b1a242a1a471a061a4514051537085a7a67573545471a75153707320632071526152705260525021) = box30597_10_gram13_run32 :=
  run_from_eq row30597Orientation.signs 32 15 0xa0b6b093a0838063904363a1b371312043b973a832a1b371a370316063ba32ba7354b3716371b761a370537031708075a2657354b4a2b1a242a1a471a061a4514051537085a7a67573545471a75153707320632071526152705260525021 box30597_10_gram13_run0_eq (box30597_10_gram13_run32_eq)

def box30597_10_gram13 : Tree 12 := .close 47 0xa0b6b093a0838063904363a1b371312043b973a832a1b371a370316063ba32ba7354b3716371b761a370537031708075a2657354b4a2b1a242a1a471a061a4514051537085a7a67573545471a75153707320632071526152705260525021
private theorem box30597_10_gram13_checked : box30597_10_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram13_run (by decide +kernel)

private def box30597_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram12_right.bind (run row30597Orientation.signs 27 0xa2313120321032ba31a7b371a37073a8a265a061a370317073a8a675a061a751a3706175b1a271527052734242a1a321a02150213210))).map Grid.toRows)
private def box30597_10_gram14_run0 : Option (Grid 12) := box30597_10_gram14_run0Rows.map Grid.ofRows
private theorem box30597_10_gram14_run0_eq : (box30597_10_gram12_right.bind (run row30597Orientation.signs 27 0xa2313120321032ba31a7b371a37073a8a265a061a370317073a8a675a061a751a3706175b1a271527052734242a1a321a02150213210)) = box30597_10_gram14_run0 := by decide +kernel

private theorem box30597_10_gram14_run : box30597_10_gram12_right.bind (run row30597Orientation.signs 27 0xa2313120321032ba31a7b371a37073a8a265a061a370317073a8a675a061a751a3706175b1a271527052734242a1a321a02150213210) = box30597_10_gram14_run0 :=
  box30597_10_gram14_run0_eq

def box30597_10_gram14 : Tree 12 := .close 27 0xa2313120321032ba31a7b371a37073a8a265a061a370317073a8a675a061a751a3706175b1a271527052734242a1a321a02150213210
private theorem box30597_10_gram14_checked : box30597_10_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram14_run (by decide +kernel)

def box30597_10_gram12 : Tree 12 := .split 0 0x0 1 2 (160967775616911) box30597_10_gram13 box30597_10_gram14
private theorem box30597_10_gram12_checked : box30597_10_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram12_run box30597_10_gram12_left_eq box30597_10_gram12_right_eq box30597_10_gram13_checked box30597_10_gram14_checked

def box30597_10_gram8 : Tree 12 := .split 11 0xa265a4515310a6755471a7513210b062715250213120 1 10 (86047392479914) box30597_10_gram9 box30597_10_gram12
private theorem box30597_10_gram8_checked : box30597_10_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram8_run box30597_10_gram8_left_eq box30597_10_gram8_right_eq box30597_10_gram9_checked box30597_10_gram12_checked

def box30597_10_gram4 : Tree 12 := .split 3 0x217571a5a651 1 2 (149720018639353) box30597_10_gram5 box30597_10_gram8
private theorem box30597_10_gram4_checked : box30597_10_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram4_run box30597_10_gram4_left_eq box30597_10_gram4_right_eq box30597_10_gram5_checked box30597_10_gram8_checked

private theorem box30597_10_gram15_run : box30597_10_gram3_right.bind (run row30597Orientation.signs 0 0x0) = box30597_10_gram3_right :=
  run_from_zero row30597Orientation.signs 0 box30597_10_gram3_right

private def box30597_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram3_right 0 0 1 2 (144888682041024) false).map Grid.toRows)
private def box30597_10_gram15_left : Option (Grid 12) := box30597_10_gram15_leftRows.map Grid.ofRows
private theorem box30597_10_gram15_left_eq : splitChild? row30597Orientation.signs box30597_10_gram3_right 0 0 1 2 (144888682041024) false = box30597_10_gram15_left := by decide +kernel

private def box30597_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram3_right 0 0 1 2 (144888682041024) true).map Grid.toRows)
private def box30597_10_gram15_right : Option (Grid 12) := box30597_10_gram15_rightRows.map Grid.ofRows
private theorem box30597_10_gram15_right_eq : splitChild? row30597Orientation.signs box30597_10_gram3_right 0 0 1 2 (144888682041024) true = box30597_10_gram15_right := by decide +kernel

private def box30597_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram15_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021))).map Grid.toRows)
private def box30597_10_gram16_run0 : Option (Grid 12) := box30597_10_gram16_run0Rows.map Grid.ofRows
private theorem box30597_10_gram16_run0_eq : (box30597_10_gram15_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021)) = box30597_10_gram16_run0 := by decide +kernel

private theorem box30597_10_gram16_run : box30597_10_gram15_left.bind (run row30597Orientation.signs 6 0x64525471b062715260525021) = box30597_10_gram16_run0 :=
  box30597_10_gram16_run0_eq

private def box30597_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram16_run0 0 0 1 10 (120848616947016) false).map Grid.toRows)
private def box30597_10_gram16_left : Option (Grid 12) := box30597_10_gram16_leftRows.map Grid.ofRows
private theorem box30597_10_gram16_left_eq : splitChild? row30597Orientation.signs box30597_10_gram16_run0 0 0 1 10 (120848616947016) false = box30597_10_gram16_left := by decide +kernel

private def box30597_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram16_run0 0 0 1 10 (120848616947016) true).map Grid.toRows)
private def box30597_10_gram16_right : Option (Grid 12) := box30597_10_gram16_rightRows.map Grid.ofRows
private theorem box30597_10_gram16_right_eq : splitChild? row30597Orientation.signs box30597_10_gram16_run0 0 0 1 10 (120848616947016) true = box30597_10_gram16_right := by decide +kernel

private def box30597_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram16_left.bind (run row30597Orientation.signs 3 0xa265a451a621))).map Grid.toRows)
private def box30597_10_gram17_run0 : Option (Grid 12) := box30597_10_gram17_run0Rows.map Grid.ofRows
private theorem box30597_10_gram17_run0_eq : (box30597_10_gram16_left.bind (run row30597Orientation.signs 3 0xa265a451a621)) = box30597_10_gram17_run0 := by decide +kernel

private theorem box30597_10_gram17_run : box30597_10_gram16_left.bind (run row30597Orientation.signs 3 0xa265a451a621) = box30597_10_gram17_run0 :=
  box30597_10_gram17_run0_eq

private def box30597_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram17_run0 0 0 1 2 (131225256764301) false).map Grid.toRows)
private def box30597_10_gram17_left : Option (Grid 12) := box30597_10_gram17_leftRows.map Grid.ofRows
private theorem box30597_10_gram17_left_eq : splitChild? row30597Orientation.signs box30597_10_gram17_run0 0 0 1 2 (131225256764301) false = box30597_10_gram17_left := by decide +kernel

private def box30597_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram17_run0 0 0 1 2 (131225256764301) true).map Grid.toRows)
private def box30597_10_gram17_right : Option (Grid 12) := box30597_10_gram17_rightRows.map Grid.ofRows
private theorem box30597_10_gram17_right_eq : splitChild? row30597Orientation.signs box30597_10_gram17_run0 0 0 1 2 (131225256764301) true = box30597_10_gram17_right := by decide +kernel

private def box30597_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram17_left.bind (run row30597Orientation.signs 23 0x714040b9b094b061904191b74076647597b4b4a2b1a2a4715471b761a751a265b1a27152615270526052a6215021))).map Grid.toRows)
private def box30597_10_gram18_run0 : Option (Grid 12) := box30597_10_gram18_run0Rows.map Grid.ofRows
private theorem box30597_10_gram18_run0_eq : (box30597_10_gram17_left.bind (run row30597Orientation.signs 23 0x714040b9b094b061904191b74076647597b4b4a2b1a2a4715471b761a751a265b1a27152615270526052a6215021)) = box30597_10_gram18_run0 := by decide +kernel

private theorem box30597_10_gram18_run : box30597_10_gram17_left.bind (run row30597Orientation.signs 23 0x714040b9b094b061904191b74076647597b4b4a2b1a2a4715471b761a751a265b1a27152615270526052a6215021) = box30597_10_gram18_run0 :=
  box30597_10_gram18_run0_eq

def box30597_10_gram18 : Tree 12 := .close 23 0x714040b9b094b061904191b74076647597b4b4a2b1a2a4715471b761a751a265b1a27152615270526052a6215021
private theorem box30597_10_gram18_checked : box30597_10_gram18.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram18_run (by decide +kernel)

private def box30597_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram17_right.bind (run row30597Orientation.signs 32 0x10b661a5b093b1a2a6b1b261b0619041b370b760b16091b77354b0939041b3705370b76091b77354b093b342b761b0619041537043b991b77354b4a2b1a2b342537043b9a26597647354b4a2b761b321534031204076a675647543754275b1a2a47154714071a7515370327053104075a2657152615270526052a621502131203210))).map Grid.toRows)
private def box30597_10_gram19_run0 : Option (Grid 12) := box30597_10_gram19_run0Rows.map Grid.ofRows
private theorem box30597_10_gram19_run0_eq : (box30597_10_gram17_right.bind (run row30597Orientation.signs 32 0x10b661a5b093b1a2a6b1b261b0619041b370b760b16091b77354b0939041b3705370b76091b77354b093b342b761b0619041537043b991b77354b4a2b1a2b342537043b9a26597647354b4a2b761b321534031204076a675647543754275b1a2a47154714071a7515370327053104075a2657152615270526052a621502131203210)) = box30597_10_gram19_run0 := by decide +kernel

private def box30597_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram19_run0.bind (run row30597Orientation.signs 32 0x10b661a5b093b1a2a6b1b261b0619041b370b760b16091b77354b0939041b3705370b76091b77354b093b342b761b0619041537043b991b77354b4a2b1a2b3425370))).map Grid.toRows)
private def box30597_10_gram19_run32 : Option (Grid 12) := box30597_10_gram19_run32Rows.map Grid.ofRows
private theorem box30597_10_gram19_run32_eq : (box30597_10_gram19_run0.bind (run row30597Orientation.signs 32 0x10b661a5b093b1a2a6b1b261b0619041b370b760b16091b77354b0939041b3705370b76091b77354b093b342b761b0619041537043b991b77354b4a2b1a2b3425370)) = box30597_10_gram19_run32 := by decide +kernel

private def box30597_10_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram19_run32.bind (run row30597Orientation.signs 1 0x10b6))).map Grid.toRows)
private def box30597_10_gram19_run64 : Option (Grid 12) := box30597_10_gram19_run64Rows.map Grid.ofRows
private theorem box30597_10_gram19_run64_eq : (box30597_10_gram19_run32.bind (run row30597Orientation.signs 1 0x10b6)) = box30597_10_gram19_run64 := by decide +kernel

private theorem box30597_10_gram19_run : box30597_10_gram17_right.bind (run row30597Orientation.signs 65 0x10b661a5b093b1a2a6b1b261b0619041b370b760b16091b77354b0939041b3705370b76091b77354b093b342b761b0619041537043b991b77354b4a2b1a2b342537043b9a26597647354b4a2b761b321534031204076a675647543754275b1a2a47154714071a7515370327053104075a2657152615270526052a621502131203210) = box30597_10_gram19_run64 :=
  run_from_eq row30597Orientation.signs 32 33 0x10b661a5b093b1a2a6b1b261b0619041b370b760b16091b77354b0939041b3705370b76091b77354b093b342b761b0619041537043b991b77354b4a2b1a2b342537043b9a26597647354b4a2b761b321534031204076a675647543754275b1a2a47154714071a7515370327053104075a2657152615270526052a621502131203210 box30597_10_gram19_run0_eq (run_from_eq row30597Orientation.signs 32 1 0x10b661a5b093b1a2a6b1b261b0619041b370b760b16091b77354b0939041b3705370b76091b77354b093b342b761b0619041537043b991b77354b4a2b1a2b3425370 box30597_10_gram19_run32_eq (box30597_10_gram19_run64_eq))

def box30597_10_gram19 : Tree 12 := .close 65 0x10b661a5b093b1a2a6b1b261b0619041b370b760b16091b77354b0939041b3705370b76091b77354b093b342b761b0619041537043b991b77354b4a2b1a2b342537043b9a26597647354b4a2b761b321534031204076a675647543754275b1a2a47154714071a7515370327053104075a2657152615270526052a621502131203210
private theorem box30597_10_gram19_checked : box30597_10_gram19.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram19_run (by decide +kernel)

def box30597_10_gram17 : Tree 12 := .split 3 0xa265a451a621 1 2 (131225256764301) box30597_10_gram18 box30597_10_gram19
private theorem box30597_10_gram17_checked : box30597_10_gram17.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram17_run box30597_10_gram17_left_eq box30597_10_gram17_right_eq box30597_10_gram18_checked box30597_10_gram19_checked

private theorem box30597_10_gram20_run : box30597_10_gram16_right.bind (run row30597Orientation.signs 0 0x0) = box30597_10_gram16_right :=
  run_from_zero row30597Orientation.signs 0 box30597_10_gram16_right

private def box30597_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram16_right 0 0 1 2 (131225256764301) false).map Grid.toRows)
private def box30597_10_gram20_left : Option (Grid 12) := box30597_10_gram20_leftRows.map Grid.ofRows
private theorem box30597_10_gram20_left_eq : splitChild? row30597Orientation.signs box30597_10_gram16_right 0 0 1 2 (131225256764301) false = box30597_10_gram20_left := by decide +kernel

private def box30597_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram16_right 0 0 1 2 (131225256764301) true).map Grid.toRows)
private def box30597_10_gram20_right : Option (Grid 12) := box30597_10_gram20_rightRows.map Grid.ofRows
private theorem box30597_10_gram20_right_eq : splitChild? row30597Orientation.signs box30597_10_gram16_right 0 0 1 2 (131225256764301) true = box30597_10_gram20_right := by decide +kernel

private def box30597_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram20_left.bind (run row30597Orientation.signs 32 0xa0b6b094b4a2b2619041a421b160421040b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a051a6215021))).map Grid.toRows)
private def box30597_10_gram21_run0 : Option (Grid 12) := box30597_10_gram21_run0Rows.map Grid.ofRows
private theorem box30597_10_gram21_run0_eq : (box30597_10_gram20_left.bind (run row30597Orientation.signs 32 0xa0b6b094b4a2b2619041a421b160421040b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a051a6215021)) = box30597_10_gram21_run0 := by decide +kernel

private def box30597_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram21_run0.bind (run row30597Orientation.signs 2 0xa0b6b094))).map Grid.toRows)
private def box30597_10_gram21_run32 : Option (Grid 12) := box30597_10_gram21_run32Rows.map Grid.ofRows
private theorem box30597_10_gram21_run32_eq : (box30597_10_gram21_run0.bind (run row30597Orientation.signs 2 0xa0b6b094)) = box30597_10_gram21_run32 := by decide +kernel

private theorem box30597_10_gram21_run : box30597_10_gram20_left.bind (run row30597Orientation.signs 34 0xa0b6b094b4a2b2619041a421b160421040b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a051a6215021) = box30597_10_gram21_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0xa0b6b094b4a2b2619041a421b160421040b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a051a6215021 box30597_10_gram21_run0_eq (box30597_10_gram21_run32_eq)

def box30597_10_gram21 : Tree 12 := .close 34 0xa0b6b094b4a2b2619041a421b160421040b9b093904191b79764b761b061b321312040766475b4a2b1a2a47154713270a475a765a2657152615270526052a051a6215021
private theorem box30597_10_gram21_checked : box30597_10_gram21.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram21_run (by decide +kernel)

private def box30597_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram20_right.bind (run row30597Orientation.signs 32 0x60b1b0a1b160a0b6b093b1a2b361b26163703170b16073a8b09363716351b370a370537073a8b0939041a37073a891b79764b321a3703120a6756475735454714071b761b061a75153703270732053104075b1a27152615270526052a251a051a621502131203210))).map Grid.toRows)
private def box30597_10_gram22_run0 : Option (Grid 12) := box30597_10_gram22_run0Rows.map Grid.ofRows
private theorem box30597_10_gram22_run0_eq : (box30597_10_gram20_right.bind (run row30597Orientation.signs 32 0x60b1b0a1b160a0b6b093b1a2b361b26163703170b16073a8b09363716351b370a370537073a8b0939041a37073a891b79764b321a3703120a6756475735454714071b761b061a75153703270732053104075b1a27152615270526052a251a051a621502131203210)) = box30597_10_gram22_run0 := by decide +kernel

private def box30597_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram22_run0.bind (run row30597Orientation.signs 20 0x60b1b0a1b160a0b6b093b1a2b361b26163703170b16073a8b09363716351b370a370537073a8b093))).map Grid.toRows)
private def box30597_10_gram22_run32 : Option (Grid 12) := box30597_10_gram22_run32Rows.map Grid.ofRows
private theorem box30597_10_gram22_run32_eq : (box30597_10_gram22_run0.bind (run row30597Orientation.signs 20 0x60b1b0a1b160a0b6b093b1a2b361b26163703170b16073a8b09363716351b370a370537073a8b093)) = box30597_10_gram22_run32 := by decide +kernel

private theorem box30597_10_gram22_run : box30597_10_gram20_right.bind (run row30597Orientation.signs 52 0x60b1b0a1b160a0b6b093b1a2b361b26163703170b16073a8b09363716351b370a370537073a8b0939041a37073a891b79764b321a3703120a6756475735454714071b761b061a75153703270732053104075b1a27152615270526052a251a051a621502131203210) = box30597_10_gram22_run32 :=
  run_from_eq row30597Orientation.signs 32 20 0x60b1b0a1b160a0b6b093b1a2b361b26163703170b16073a8b09363716351b370a370537073a8b0939041a37073a891b79764b321a3703120a6756475735454714071b761b061a75153703270732053104075b1a27152615270526052a251a051a621502131203210 box30597_10_gram22_run0_eq (box30597_10_gram22_run32_eq)

def box30597_10_gram22 : Tree 12 := .close 52 0x60b1b0a1b160a0b6b093b1a2b361b26163703170b16073a8b09363716351b370a370537073a8b0939041a37073a891b79764b321a3703120a6756475735454714071b761b061a75153703270732053104075b1a27152615270526052a251a051a621502131203210
private theorem box30597_10_gram22_checked : box30597_10_gram22.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram22_run (by decide +kernel)

def box30597_10_gram20 : Tree 12 := .split 0 0x0 1 2 (131225256764301) box30597_10_gram21 box30597_10_gram22
private theorem box30597_10_gram20_checked : box30597_10_gram20.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram20_run box30597_10_gram20_left_eq box30597_10_gram20_right_eq box30597_10_gram21_checked box30597_10_gram22_checked

def box30597_10_gram16 : Tree 12 := .split 6 0x64525471b062715260525021 1 10 (120848616947016) box30597_10_gram17 box30597_10_gram20
private theorem box30597_10_gram16_checked : box30597_10_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram16_run box30597_10_gram16_left_eq box30597_10_gram16_right_eq box30597_10_gram17_checked box30597_10_gram20_checked

private def box30597_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram15_right.bind (run row30597Orientation.signs 5 0xb0626052502131203210))).map Grid.toRows)
private def box30597_10_gram23_run0 : Option (Grid 12) := box30597_10_gram23_run0Rows.map Grid.ofRows
private theorem box30597_10_gram23_run0_eq : (box30597_10_gram15_right.bind (run row30597Orientation.signs 5 0xb0626052502131203210)) = box30597_10_gram23_run0 := by decide +kernel

private theorem box30597_10_gram23_run : box30597_10_gram15_right.bind (run row30597Orientation.signs 5 0xb0626052502131203210) = box30597_10_gram23_run0 :=
  box30597_10_gram23_run0_eq

private def box30597_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram23_run0 0 0 1 10 (120848616947016) false).map Grid.toRows)
private def box30597_10_gram23_left : Option (Grid 12) := box30597_10_gram23_leftRows.map Grid.ofRows
private theorem box30597_10_gram23_left_eq : splitChild? row30597Orientation.signs box30597_10_gram23_run0 0 0 1 10 (120848616947016) false = box30597_10_gram23_left := by decide +kernel

private def box30597_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram23_run0 0 0 1 10 (120848616947016) true).map Grid.toRows)
private def box30597_10_gram23_right : Option (Grid 12) := box30597_10_gram23_rightRows.map Grid.ofRows
private theorem box30597_10_gram23_right_eq : splitChild? row30597Orientation.signs box30597_10_gram23_run0 0 0 1 10 (120848616947016) true = box30597_10_gram23_right := by decide +kernel

private theorem box30597_10_gram24_run : box30597_10_gram23_left.bind (run row30597Orientation.signs 0 0x0) = box30597_10_gram23_left :=
  run_from_zero row30597Orientation.signs 0 box30597_10_gram23_left

private def box30597_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram23_left 0 0 1 2 (158552107317746) false).map Grid.toRows)
private def box30597_10_gram24_left : Option (Grid 12) := box30597_10_gram24_leftRows.map Grid.ofRows
private theorem box30597_10_gram24_left_eq : splitChild? row30597Orientation.signs box30597_10_gram23_left 0 0 1 2 (158552107317746) false = box30597_10_gram24_left := by decide +kernel

private def box30597_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram23_left 0 0 1 2 (158552107317746) true).map Grid.toRows)
private def box30597_10_gram24_right : Option (Grid 12) := box30597_10_gram24_rightRows.map Grid.ofRows
private theorem box30597_10_gram24_right_eq : splitChild? row30597Orientation.signs box30597_10_gram23_left 0 0 1 2 (158552107317746) true = box30597_10_gram24_right := by decide +kernel

private def box30597_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram24_left.bind (run row30597Orientation.signs 32 0xa0b6b0939043b371b761b16043b9b0939043b371b76043b973a8b0939043b371a370317043b973a8b371a370317073a8b761b061a37073a8b4a2b1a2a37073a8a265a471a061a4514051a370a675427573545471a061a751a6515370732053107152615270526052a0515021))).map Grid.toRows)
private def box30597_10_gram25_run0 : Option (Grid 12) := box30597_10_gram25_run0Rows.map Grid.ofRows
private theorem box30597_10_gram25_run0_eq : (box30597_10_gram24_left.bind (run row30597Orientation.signs 32 0xa0b6b0939043b371b761b16043b9b0939043b371b76043b973a8b0939043b371a370317043b973a8b371a370317073a8b761b061a37073a8b4a2b1a2a37073a8a265a471a061a4514051a370a675427573545471a061a751a6515370732053107152615270526052a0515021)) = box30597_10_gram25_run0 := by decide +kernel

private def box30597_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram25_run0.bind (run row30597Orientation.signs 22 0xa0b6b0939043b371b761b16043b9b0939043b371b76043b973a8b0939043b371a370317043b973a8b371a370))).map Grid.toRows)
private def box30597_10_gram25_run32 : Option (Grid 12) := box30597_10_gram25_run32Rows.map Grid.ofRows
private theorem box30597_10_gram25_run32_eq : (box30597_10_gram25_run0.bind (run row30597Orientation.signs 22 0xa0b6b0939043b371b761b16043b9b0939043b371b76043b973a8b0939043b371a370317043b973a8b371a370)) = box30597_10_gram25_run32 := by decide +kernel

private theorem box30597_10_gram25_run : box30597_10_gram24_left.bind (run row30597Orientation.signs 54 0xa0b6b0939043b371b761b16043b9b0939043b371b76043b973a8b0939043b371a370317043b973a8b371a370317073a8b761b061a37073a8b4a2b1a2a37073a8a265a471a061a4514051a370a675427573545471a061a751a6515370732053107152615270526052a0515021) = box30597_10_gram25_run32 :=
  run_from_eq row30597Orientation.signs 32 22 0xa0b6b0939043b371b761b16043b9b0939043b371b76043b973a8b0939043b371a370317043b973a8b371a370317073a8b761b061a37073a8b4a2b1a2a37073a8a265a471a061a4514051a370a675427573545471a061a751a6515370732053107152615270526052a0515021 box30597_10_gram25_run0_eq (box30597_10_gram25_run32_eq)

def box30597_10_gram25 : Tree 12 := .close 54 0xa0b6b0939043b371b761b16043b9b0939043b371b76043b973a8b0939043b371a370317043b973a8b371a370317073a8b761b061a37073a8b4a2b1a2a37073a8a265a471a061a4514051a370a675427573545471a061a751a6515370732053107152615270526052a0515021
private theorem box30597_10_gram25_checked : box30597_10_gram25.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram25_run (by decide +kernel)

private def box30597_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram24_right.bind (run row30597Orientation.signs 32 0x621060baa0b6b083b871b3718061317073a881a78175a051a37085a7a675735460525471b761b061a0615061a751a65153706175b1a271527052a251a05150215320))).map Grid.toRows)
private def box30597_10_gram26_run0 : Option (Grid 12) := box30597_10_gram26_run0Rows.map Grid.ofRows
private theorem box30597_10_gram26_run0_eq : (box30597_10_gram24_right.bind (run row30597Orientation.signs 32 0x621060baa0b6b083b871b3718061317073a881a78175a051a37085a7a675735460525471b761b061a0615061a751a65153706175b1a271527052a251a05150215320)) = box30597_10_gram26_run0 := by decide +kernel

private def box30597_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram26_run0.bind (run row30597Orientation.signs 1 0x6210))).map Grid.toRows)
private def box30597_10_gram26_run32 : Option (Grid 12) := box30597_10_gram26_run32Rows.map Grid.ofRows
private theorem box30597_10_gram26_run32_eq : (box30597_10_gram26_run0.bind (run row30597Orientation.signs 1 0x6210)) = box30597_10_gram26_run32 := by decide +kernel

private theorem box30597_10_gram26_run : box30597_10_gram24_right.bind (run row30597Orientation.signs 33 0x621060baa0b6b083b871b3718061317073a881a78175a051a37085a7a675735460525471b761b061a0615061a751a65153706175b1a271527052a251a05150215320) = box30597_10_gram26_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0x621060baa0b6b083b871b3718061317073a881a78175a051a37085a7a675735460525471b761b061a0615061a751a65153706175b1a271527052a251a05150215320 box30597_10_gram26_run0_eq (box30597_10_gram26_run32_eq)

def box30597_10_gram26 : Tree 12 := .close 33 0x621060baa0b6b083b871b3718061317073a881a78175a051a37085a7a675735460525471b761b061a0615061a751a65153706175b1a271527052a251a05150215320
private theorem box30597_10_gram26_checked : box30597_10_gram26.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram26_run (by decide +kernel)

def box30597_10_gram24 : Tree 12 := .split 0 0x0 1 2 (158552107317746) box30597_10_gram25 box30597_10_gram26
private theorem box30597_10_gram24_checked : box30597_10_gram24.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram24_run box30597_10_gram24_left_eq box30597_10_gram24_right_eq box30597_10_gram25_checked box30597_10_gram26_checked

private theorem box30597_10_gram27_run : box30597_10_gram23_right.bind (run row30597Orientation.signs 0 0x0) = box30597_10_gram23_right :=
  run_from_zero row30597Orientation.signs 0 box30597_10_gram23_right

private def box30597_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram23_right 0 0 1 2 (158552107317746) false).map Grid.toRows)
private def box30597_10_gram27_left : Option (Grid 12) := box30597_10_gram27_leftRows.map Grid.ofRows
private theorem box30597_10_gram27_left_eq : splitChild? row30597Orientation.signs box30597_10_gram23_right 0 0 1 2 (158552107317746) false = box30597_10_gram27_left := by decide +kernel

private def box30597_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram23_right 0 0 1 2 (158552107317746) true).map Grid.toRows)
private def box30597_10_gram27_right : Option (Grid 12) := box30597_10_gram27_rightRows.map Grid.ofRows
private theorem box30597_10_gram27_right_eq : splitChild? row30597Orientation.signs box30597_10_gram23_right 0 0 1 2 (158552107317746) true = box30597_10_gram27_right := by decide +kernel

private def box30597_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram27_left.bind (run row30597Orientation.signs 32 0xb173b16363707360316073a863b1b3716371a370317073a873b1a370317073a8a37073545471b761a7515370732063205310b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_10_gram28_run0 : Option (Grid 12) := box30597_10_gram28_run0Rows.map Grid.ofRows
private theorem box30597_10_gram28_run0_eq : (box30597_10_gram27_left.bind (run row30597Orientation.signs 32 0xb173b16363707360316073a863b1b3716371a370317073a873b1a370317073a8a37073545471b761a7515370732063205310b1a27152615270526052a251a0515021)) = box30597_10_gram28_run0 := by decide +kernel

private def box30597_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram28_run0.bind (run row30597Orientation.signs 1 0xb173))).map Grid.toRows)
private def box30597_10_gram28_run32 : Option (Grid 12) := box30597_10_gram28_run32Rows.map Grid.ofRows
private theorem box30597_10_gram28_run32_eq : (box30597_10_gram28_run0.bind (run row30597Orientation.signs 1 0xb173)) = box30597_10_gram28_run32 := by decide +kernel

private theorem box30597_10_gram28_run : box30597_10_gram27_left.bind (run row30597Orientation.signs 33 0xb173b16363707360316073a863b1b3716371a370317073a873b1a370317073a8a37073545471b761a7515370732063205310b1a27152615270526052a251a0515021) = box30597_10_gram28_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0xb173b16363707360316073a863b1b3716371a370317073a873b1a370317073a8a37073545471b761a7515370732063205310b1a27152615270526052a251a0515021 box30597_10_gram28_run0_eq (box30597_10_gram28_run32_eq)

def box30597_10_gram28 : Tree 12 := .close 33 0xb173b16363707360316073a863b1b3716371a370317073a873b1a370317073a8a37073545471b761a7515370732063205310b1a27152615270526052a251a0515021
private theorem box30597_10_gram28_checked : box30597_10_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box30597_10_gram28_run (by decide +kernel)

private def box30597_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram27_right.bind (run row30597Orientation.signs 27 0xa0b6b083b871b3718061317073a881a78175a37085a773545471b761a061a751a65153705320b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_10_gram29_run0 : Option (Grid 12) := box30597_10_gram29_run0Rows.map Grid.ofRows
private theorem box30597_10_gram29_run0_eq : (box30597_10_gram27_right.bind (run row30597Orientation.signs 27 0xa0b6b083b871b3718061317073a881a78175a37085a773545471b761a061a751a65153705320b1a27152615270526052a251a0515021)) = box30597_10_gram29_run0 := by decide +kernel

private theorem box30597_10_gram29_run : box30597_10_gram27_right.bind (run row30597Orientation.signs 27 0xa0b6b083b871b3718061317073a881a78175a37085a773545471b761a061a751a65153705320b1a27152615270526052a251a0515021) = box30597_10_gram29_run0 :=
  box30597_10_gram29_run0_eq

def box30597_10_gram29 : Tree 12 := .close 27 0xa0b6b083b871b3718061317073a881a78175a37085a773545471b761a061a751a65153705320b1a27152615270526052a251a0515021
private theorem box30597_10_gram29_checked : box30597_10_gram29.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box30597_10_gram29_run (by decide +kernel)

def box30597_10_gram27 : Tree 12 := .split 0 0x0 1 2 (158552107317746) box30597_10_gram28 box30597_10_gram29
private theorem box30597_10_gram27_checked : box30597_10_gram27.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram27_run box30597_10_gram27_left_eq box30597_10_gram27_right_eq box30597_10_gram28_checked box30597_10_gram29_checked

def box30597_10_gram23 : Tree 12 := .split 5 0xb0626052502131203210 1 10 (120848616947016) box30597_10_gram24 box30597_10_gram27
private theorem box30597_10_gram23_checked : box30597_10_gram23.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram23_run box30597_10_gram23_left_eq box30597_10_gram23_right_eq box30597_10_gram24_checked box30597_10_gram27_checked

def box30597_10_gram15 : Tree 12 := .split 0 0x0 1 2 (144888682041024) box30597_10_gram16 box30597_10_gram23
private theorem box30597_10_gram15_checked : box30597_10_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram15_run box30597_10_gram15_left_eq box30597_10_gram15_right_eq box30597_10_gram16_checked box30597_10_gram23_checked

def box30597_10_gram3 : Tree 12 := .split 1 0x3210 1 10 (103448004713465) box30597_10_gram4 box30597_10_gram15
private theorem box30597_10_gram3_checked : box30597_10_gram3.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30597_10_gram3_run box30597_10_gram3_left_eq box30597_10_gram3_right_eq box30597_10_gram4_checked box30597_10_gram15_checked

def box30597_10_gram1 : Tree 12 := .split 4 0xb1a571a521a5a051 1 2 (117561831487579) box30597_10_gram2 box30597_10_gram3
theorem box30597_10_gram1_checked : box30597_10_gram1.checkToFrom row30597Orientation.signs (fun _ => false) box30597_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30597_10_gram1_run box30597_10_gram1_left_eq box30597_10_gram1_right_eq box30597_10_gram2_checked box30597_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

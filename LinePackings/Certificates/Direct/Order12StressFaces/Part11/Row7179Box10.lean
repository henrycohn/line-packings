module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7179 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7179_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7179Pattern row7179Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box7179_10_start : Option (Grid 12) := box7179_10_startRows.map Grid.ofRows
private theorem box7179_10_start_eq : (some (angleStart row7179Pattern row7179Cuts (207482242207841, 207851678114774))) = box7179_10_start := by decide +kernel

private def box7179_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_10_start.bind (run row7179Orientation.signs 28 0x8265518642a5a285867340317621217065b8b865b26582655163706376212130321095b865b853a8b86551a4a183b0623261217065b7b286))).map Grid.toRows)
private def box7179_10_gram0_run0 : Option (Grid 12) := box7179_10_gram0_run0Rows.map Grid.ofRows
private theorem box7179_10_gram0_run0_eq : (box7179_10_start.bind (run row7179Orientation.signs 28 0x8265518642a5a285867340317621217065b8b865b26582655163706376212130321095b865b853a8b86551a4a183b0623261217065b7b286)) = box7179_10_gram0_run0 := by decide +kernel

private theorem box7179_10_gram0_run : box7179_10_start.bind (run row7179Orientation.signs 28 0x8265518642a5a285867340317621217065b8b865b26582655163706376212130321095b865b853a8b86551a4a183b0623261217065b7b286) = box7179_10_gram0_run0 :=
  box7179_10_gram0_run0_eq

private def box7179_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_10_gram0_run0 0 0 3 5 (-111142297790502) false).map Grid.toRows)
private def box7179_10_gram0_left : Option (Grid 12) := box7179_10_gram0_leftRows.map Grid.ofRows
private theorem box7179_10_gram0_left_eq : splitChild? row7179Orientation.signs box7179_10_gram0_run0 0 0 3 5 (-111142297790502) false = box7179_10_gram0_left := by decide +kernel

private def box7179_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_10_gram0_run0 0 0 3 5 (-111142297790502) true).map Grid.toRows)
private def box7179_10_gram0_right : Option (Grid 12) := box7179_10_gram0_rightRows.map Grid.ofRows
private theorem box7179_10_gram0_right_eq : splitChild? row7179Orientation.signs box7179_10_gram0_run0 0 0 3 5 (-111142297790502) true = box7179_10_gram0_right := by decide +kernel

private def box7179_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_10_gram0_left.bind (run row7179Orientation.signs 8 0x51635381817571835183516387535361))).map Grid.toRows)
private def box7179_10_gram1_run0 : Option (Grid 12) := box7179_10_gram1_run0Rows.map Grid.ofRows
private theorem box7179_10_gram1_run0_eq : (box7179_10_gram0_left.bind (run row7179Orientation.signs 8 0x51635381817571835183516387535361)) = box7179_10_gram1_run0 := by decide +kernel

private theorem box7179_10_gram1_run : box7179_10_gram0_left.bind (run row7179Orientation.signs 8 0x51635381817571835183516387535361) = box7179_10_gram1_run0 :=
  box7179_10_gram1_run0_eq

def box7179_10_gram1 : Tree 12 := .close 8 0x51635381817571835183516387535361
private theorem box7179_10_gram1_checked : box7179_10_gram1.checkToFrom row7179Orientation.signs (fun _ => false) box7179_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box7179_10_gram1_run (by decide +kernel)

private def box7179_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_10_gram0_right.bind (run row7179Orientation.signs 5 0xb286b385875382703210))).map Grid.toRows)
private def box7179_10_gram2_run0 : Option (Grid 12) := box7179_10_gram2_run0Rows.map Grid.ofRows
private theorem box7179_10_gram2_run0_eq : (box7179_10_gram0_right.bind (run row7179Orientation.signs 5 0xb286b385875382703210)) = box7179_10_gram2_run0 := by decide +kernel

private theorem box7179_10_gram2_run : box7179_10_gram0_right.bind (run row7179Orientation.signs 5 0xb286b385875382703210) = box7179_10_gram2_run0 :=
  box7179_10_gram2_run0_eq

private def box7179_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_10_gram2_run0 0 0 2 3 (84245398920805) false).map Grid.toRows)
private def box7179_10_gram2_left : Option (Grid 12) := box7179_10_gram2_leftRows.map Grid.ofRows
private theorem box7179_10_gram2_left_eq : splitChild? row7179Orientation.signs box7179_10_gram2_run0 0 0 2 3 (84245398920805) false = box7179_10_gram2_left := by decide +kernel

private def box7179_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_10_gram2_run0 0 0 2 3 (84245398920805) true).map Grid.toRows)
private def box7179_10_gram2_right : Option (Grid 12) := box7179_10_gram2_rightRows.map Grid.ofRows
private theorem box7179_10_gram2_right_eq : splitChild? row7179Orientation.signs box7179_10_gram2_run0 0 0 2 3 (84245398920805) true = box7179_10_gram2_right := by decide +kernel

private def box7179_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_10_gram2_left.bind (run row7179Orientation.signs 32 0xb186b194816386b1b861b45151b4b19454a38673816376214321b480421053a887b6b5865486b1865186b086a875a3758465916584a3718386738163875340317621432164302130421053a887b642a5a285a875a375718386733261643140317621432161302130421096b853a887b642a5a285a875718386736032437187b671838673326176216130213087b6b16571838673603232617621b160613087b65186b086867321636032326176212130))).map Grid.toRows)
private def box7179_10_gram3_run0 : Option (Grid 12) := box7179_10_gram3_run0Rows.map Grid.ofRows
private theorem box7179_10_gram3_run0_eq : (box7179_10_gram2_left.bind (run row7179Orientation.signs 32 0xb186b194816386b1b861b45151b4b19454a38673816376214321b480421053a887b6b5865486b1865186b086a875a3758465916584a3718386738163875340317621432164302130421053a887b642a5a285a875a375718386733261643140317621432161302130421096b853a887b642a5a285a875718386736032437187b671838673326176216130213087b6b16571838673603232617621b160613087b65186b086867321636032326176212130)) = box7179_10_gram3_run0 := by decide +kernel

private def box7179_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_10_gram3_run0.bind (run row7179Orientation.signs 32 0xb186b194816386b1b861b45151b4b19454a38673816376214321b480421053a887b6b5865486b1865186b086a875a3758465916584a3718386738163875340317621432164302130421053a887b642a5a285a875a375718386733261643140317621432161302130421096b853a887b6))).map Grid.toRows)
private def box7179_10_gram3_run32 : Option (Grid 12) := box7179_10_gram3_run32Rows.map Grid.ofRows
private theorem box7179_10_gram3_run32_eq : (box7179_10_gram3_run0.bind (run row7179Orientation.signs 32 0xb186b194816386b1b861b45151b4b19454a38673816376214321b480421053a887b6b5865486b1865186b086a875a3758465916584a3718386738163875340317621432164302130421053a887b642a5a285a875a375718386733261643140317621432161302130421096b853a887b6)) = box7179_10_gram3_run32 := by decide +kernel

private def box7179_10_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_10_gram3_run32.bind (run row7179Orientation.signs 24 0xb186b194816386b1b861b45151b4b19454a38673816376214321b480421053a887b6b5865486b1865186b086a875a375))).map Grid.toRows)
private def box7179_10_gram3_run64 : Option (Grid 12) := box7179_10_gram3_run64Rows.map Grid.ofRows
private theorem box7179_10_gram3_run64_eq : (box7179_10_gram3_run32.bind (run row7179Orientation.signs 24 0xb186b194816386b1b861b45151b4b19454a38673816376214321b480421053a887b6b5865486b1865186b086a875a375)) = box7179_10_gram3_run64 := by decide +kernel

private theorem box7179_10_gram3_run : box7179_10_gram2_left.bind (run row7179Orientation.signs 88 0xb186b194816386b1b861b45151b4b19454a38673816376214321b480421053a887b6b5865486b1865186b086a875a3758465916584a3718386738163875340317621432164302130421053a887b642a5a285a875a375718386733261643140317621432161302130421096b853a887b642a5a285a875718386736032437187b671838673326176216130213087b6b16571838673603232617621b160613087b65186b086867321636032326176212130) = box7179_10_gram3_run64 :=
  run_from_eq row7179Orientation.signs 32 56 0xb186b194816386b1b861b45151b4b19454a38673816376214321b480421053a887b6b5865486b1865186b086a875a3758465916584a3718386738163875340317621432164302130421053a887b642a5a285a875a375718386733261643140317621432161302130421096b853a887b642a5a285a875718386736032437187b671838673326176216130213087b6b16571838673603232617621b160613087b65186b086867321636032326176212130 box7179_10_gram3_run0_eq (run_from_eq row7179Orientation.signs 32 24 0xb186b194816386b1b861b45151b4b19454a38673816376214321b480421053a887b6b5865486b1865186b086a875a3758465916584a3718386738163875340317621432164302130421053a887b642a5a285a875a375718386733261643140317621432161302130421096b853a887b6 box7179_10_gram3_run32_eq (box7179_10_gram3_run64_eq))

def box7179_10_gram3 : Tree 12 := .close 88 0xb186b194816386b1b861b45151b4b19454a38673816376214321b480421053a887b6b5865486b1865186b086a875a3758465916584a3718386738163875340317621432164302130421053a887b642a5a285a875a375718386733261643140317621432161302130421096b853a887b642a5a285a875718386736032437187b671838673326176216130213087b6b16571838673603232617621b160613087b65186b086867321636032326176212130
private theorem box7179_10_gram3_checked : box7179_10_gram3.checkToFrom row7179Orientation.signs (fun _ => false) box7179_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box7179_10_gram3_run (by decide +kernel)

private def box7179_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_10_gram2_right.bind (run row7179Orientation.signs 32 0xb372b362b241b421b480b2704230213042103210b186b08642a5a285a875b86582658673817380737063b172713272314031762165214321402121304210321087b6518642a5a285a875718360838673b13271325132603243717231762165217421213042103210b18787b6b28686738173b3727132513276212130))).map Grid.toRows)
private def box7179_10_gram4_run0 : Option (Grid 12) := box7179_10_gram4_run0Rows.map Grid.ofRows
private theorem box7179_10_gram4_run0_eq : (box7179_10_gram2_right.bind (run row7179Orientation.signs 32 0xb372b362b241b421b480b2704230213042103210b186b08642a5a285a875b86582658673817380737063b172713272314031762165214321402121304210321087b6518642a5a285a875718360838673b13271325132603243717231762165217421213042103210b18787b6b28686738173b3727132513276212130)) = box7179_10_gram4_run0 := by decide +kernel

private def box7179_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_10_gram4_run0.bind (run row7179Orientation.signs 30 0xb372b362b241b421b480b2704230213042103210b186b08642a5a285a875b86582658673817380737063b17271327231403176216521432140212130))).map Grid.toRows)
private def box7179_10_gram4_run32 : Option (Grid 12) := box7179_10_gram4_run32Rows.map Grid.ofRows
private theorem box7179_10_gram4_run32_eq : (box7179_10_gram4_run0.bind (run row7179Orientation.signs 30 0xb372b362b241b421b480b2704230213042103210b186b08642a5a285a875b86582658673817380737063b17271327231403176216521432140212130)) = box7179_10_gram4_run32 := by decide +kernel

private theorem box7179_10_gram4_run : box7179_10_gram2_right.bind (run row7179Orientation.signs 62 0xb372b362b241b421b480b2704230213042103210b186b08642a5a285a875b86582658673817380737063b172713272314031762165214321402121304210321087b6518642a5a285a875718360838673b13271325132603243717231762165217421213042103210b18787b6b28686738173b3727132513276212130) = box7179_10_gram4_run32 :=
  run_from_eq row7179Orientation.signs 32 30 0xb372b362b241b421b480b2704230213042103210b186b08642a5a285a875b86582658673817380737063b172713272314031762165214321402121304210321087b6518642a5a285a875718360838673b13271325132603243717231762165217421213042103210b18787b6b28686738173b3727132513276212130 box7179_10_gram4_run0_eq (box7179_10_gram4_run32_eq)

def box7179_10_gram4 : Tree 12 := .close 62 0xb372b362b241b421b480b2704230213042103210b186b08642a5a285a875b86582658673817380737063b172713272314031762165214321402121304210321087b6518642a5a285a875718360838673b13271325132603243717231762165217421213042103210b18787b6b28686738173b3727132513276212130
private theorem box7179_10_gram4_checked : box7179_10_gram4.checkToFrom row7179Orientation.signs (fun _ => false) box7179_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box7179_10_gram4_run (by decide +kernel)

def box7179_10_gram2 : Tree 12 := .split 5 0xb286b385875382703210 2 3 (84245398920805) box7179_10_gram3 box7179_10_gram4
private theorem box7179_10_gram2_checked : box7179_10_gram2.checkToFrom row7179Orientation.signs (fun _ => false) box7179_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box7179_10_gram2_run box7179_10_gram2_left_eq box7179_10_gram2_right_eq box7179_10_gram3_checked box7179_10_gram4_checked

def box7179_10_gram0 : Tree 12 := .split 28 0x8265518642a5a285867340317621217065b8b865b26582655163706376212130321095b865b853a8b86551a4a183b0623261217065b7b286 3 5 (-111142297790502) box7179_10_gram1 box7179_10_gram2
private theorem box7179_10_gram0_checked : box7179_10_gram0.checkToFrom row7179Orientation.signs (fun _ => false) box7179_10_start = true :=
  Tree.checkToFrom_split_eq box7179_10_gram0_run box7179_10_gram0_left_eq box7179_10_gram0_right_eq box7179_10_gram1_checked box7179_10_gram2_checked

def box7179_10 : CoherenceTree 12 := .box box7179_10_gram0

theorem box7179_10_checked : box7179_10.withAngles row7179Pattern row7179Orientation.signs row7179Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7179Pattern) (s := row7179Orientation.signs) (cuts := row7179Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box7179_10_gram0)
    box7179_10_start_eq box7179_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7179 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7179_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7179Pattern row7179Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box7179_11_start : Option (Grid 12) := box7179_11_startRows.map Grid.ofRows
private theorem box7179_11_start_eq : (some (angleStart row7179Pattern row7179Cuts (207851678114774, 208221114021707))) = box7179_11_start := by decide +kernel

private def box7179_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_11_start.bind (run row7179Orientation.signs 32 0x51868265718386738163516370637621217065b853a887b5a875b86571838673706376212130321065b8b58687b5b86571838673326176212130321065b8b58687b596b5b86551a4a18371838673b062326176212170b586b28687b5))).map Grid.toRows)
private def box7179_11_gram0_run0 : Option (Grid 12) := box7179_11_gram0_run0Rows.map Grid.ofRows
private theorem box7179_11_gram0_run0_eq : (box7179_11_start.bind (run row7179Orientation.signs 32 0x51868265718386738163516370637621217065b853a887b5a875b86571838673706376212130321065b8b58687b5b86571838673326176212130321065b8b58687b596b5b86551a4a18371838673b062326176212170b586b28687b5)) = box7179_11_gram0_run0 := by decide +kernel

private def box7179_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_11_gram0_run0.bind (run row7179Orientation.signs 14 0x51868265718386738163516370637621217065b853a887b5a875b865))).map Grid.toRows)
private def box7179_11_gram0_run32 : Option (Grid 12) := box7179_11_gram0_run32Rows.map Grid.ofRows
private theorem box7179_11_gram0_run32_eq : (box7179_11_gram0_run0.bind (run row7179Orientation.signs 14 0x51868265718386738163516370637621217065b853a887b5a875b865)) = box7179_11_gram0_run32 := by decide +kernel

private theorem box7179_11_gram0_run : box7179_11_start.bind (run row7179Orientation.signs 46 0x51868265718386738163516370637621217065b853a887b5a875b86571838673706376212130321065b8b58687b5b86571838673326176212130321065b8b58687b596b5b86551a4a18371838673b062326176212170b586b28687b5) = box7179_11_gram0_run32 :=
  run_from_eq row7179Orientation.signs 32 14 0x51868265718386738163516370637621217065b853a887b5a875b86571838673706376212130321065b8b58687b5b86571838673326176212130321065b8b58687b596b5b86551a4a18371838673b062326176212170b586b28687b5 box7179_11_gram0_run0_eq (box7179_11_gram0_run32_eq)

private def box7179_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_11_gram0_run32 0 0 3 5 (-110974242043359) false).map Grid.toRows)
private def box7179_11_gram0_left : Option (Grid 12) := box7179_11_gram0_leftRows.map Grid.ofRows
private theorem box7179_11_gram0_left_eq : splitChild? row7179Orientation.signs box7179_11_gram0_run32 0 0 3 5 (-110974242043359) false = box7179_11_gram0_left := by decide +kernel

private def box7179_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_11_gram0_run32 0 0 3 5 (-110974242043359) true).map Grid.toRows)
private def box7179_11_gram0_right : Option (Grid 12) := box7179_11_gram0_rightRows.map Grid.ofRows
private theorem box7179_11_gram0_right_eq : splitChild? row7179Orientation.signs box7179_11_gram0_run32 0 0 3 5 (-110974242043359) true = box7179_11_gram0_right := by decide +kernel

private def box7179_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_11_gram0_left.bind (run row7179Orientation.signs 13 0x5381536161858175718351838673516387536153536176212170))).map Grid.toRows)
private def box7179_11_gram1_run0 : Option (Grid 12) := box7179_11_gram1_run0Rows.map Grid.ofRows
private theorem box7179_11_gram1_run0_eq : (box7179_11_gram0_left.bind (run row7179Orientation.signs 13 0x5381536161858175718351838673516387536153536176212170)) = box7179_11_gram1_run0 := by decide +kernel

private theorem box7179_11_gram1_run : box7179_11_gram0_left.bind (run row7179Orientation.signs 13 0x5381536161858175718351838673516387536153536176212170) = box7179_11_gram1_run0 :=
  box7179_11_gram1_run0_eq

def box7179_11_gram1 : Tree 12 := .close 13 0x5381536161858175718351838673516387536153536176212170
private theorem box7179_11_gram1_checked : box7179_11_gram1.checkToFrom row7179Orientation.signs (fun _ => false) box7179_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box7179_11_gram1_run (by decide +kernel)

private def box7179_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_11_gram0_right.bind (run row7179Orientation.signs 8 0x403142a5a285a875b165b18787534371))).map Grid.toRows)
private def box7179_11_gram2_run0 : Option (Grid 12) := box7179_11_gram2_run0Rows.map Grid.ofRows
private theorem box7179_11_gram2_run0_eq : (box7179_11_gram0_right.bind (run row7179Orientation.signs 8 0x403142a5a285a875b165b18787534371)) = box7179_11_gram2_run0 := by decide +kernel

private theorem box7179_11_gram2_run : box7179_11_gram0_right.bind (run row7179Orientation.signs 8 0x403142a5a285a875b165b18787534371) = box7179_11_gram2_run0 :=
  box7179_11_gram2_run0_eq

private def box7179_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_11_gram2_run0 0 0 2 3 (84768255089014) false).map Grid.toRows)
private def box7179_11_gram2_left : Option (Grid 12) := box7179_11_gram2_leftRows.map Grid.ofRows
private theorem box7179_11_gram2_left_eq : splitChild? row7179Orientation.signs box7179_11_gram2_run0 0 0 2 3 (84768255089014) false = box7179_11_gram2_left := by decide +kernel

private def box7179_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_11_gram2_run0 0 0 2 3 (84768255089014) true).map Grid.toRows)
private def box7179_11_gram2_right : Option (Grid 12) := box7179_11_gram2_rightRows.map Grid.ofRows
private theorem box7179_11_gram2_right_eq : splitChild? row7179Orientation.signs box7179_11_gram2_run0 0 0 2 3 (84768255089014) true = box7179_11_gram2_right := by decide +kernel

private def box7179_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_11_gram2_left.bind (run row7179Orientation.signs 32 0x864184b0b480b08664b540b58465b05454a38673506260326481326140317621432184b0b4802130421064b996b853a887b6b5865486b086508642a5a285a875a375846584a37183867381633261403176214321b48064306130421053a887b6b08642a5a285a87560326431403176214321421087b68673216376212130))).map Grid.toRows)
private def box7179_11_gram3_run0 : Option (Grid 12) := box7179_11_gram3_run0Rows.map Grid.ofRows
private theorem box7179_11_gram3_run0_eq : (box7179_11_gram2_left.bind (run row7179Orientation.signs 32 0x864184b0b480b08664b540b58465b05454a38673506260326481326140317621432184b0b4802130421064b996b853a887b6b5865486b086508642a5a285a875a375846584a37183867381633261403176214321b48064306130421053a887b6b08642a5a285a87560326431403176214321421087b68673216376212130)) = box7179_11_gram3_run0 := by decide +kernel

private def box7179_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_11_gram3_run0.bind (run row7179Orientation.signs 31 0x864184b0b480b08664b540b58465b05454a38673506260326481326140317621432184b0b4802130421064b996b853a887b6b5865486b086508642a5a285))).map Grid.toRows)
private def box7179_11_gram3_run32 : Option (Grid 12) := box7179_11_gram3_run32Rows.map Grid.ofRows
private theorem box7179_11_gram3_run32_eq : (box7179_11_gram3_run0.bind (run row7179Orientation.signs 31 0x864184b0b480b08664b540b58465b05454a38673506260326481326140317621432184b0b4802130421064b996b853a887b6b5865486b086508642a5a285)) = box7179_11_gram3_run32 := by decide +kernel

private theorem box7179_11_gram3_run : box7179_11_gram2_left.bind (run row7179Orientation.signs 63 0x864184b0b480b08664b540b58465b05454a38673506260326481326140317621432184b0b4802130421064b996b853a887b6b5865486b086508642a5a285a875a375846584a37183867381633261403176214321b48064306130421053a887b6b08642a5a285a87560326431403176214321421087b68673216376212130) = box7179_11_gram3_run32 :=
  run_from_eq row7179Orientation.signs 32 31 0x864184b0b480b08664b540b58465b05454a38673506260326481326140317621432184b0b4802130421064b996b853a887b6b5865486b086508642a5a285a875a375846584a37183867381633261403176214321b48064306130421053a887b6b08642a5a285a87560326431403176214321421087b68673216376212130 box7179_11_gram3_run0_eq (box7179_11_gram3_run32_eq)

def box7179_11_gram3 : Tree 12 := .close 63 0x864184b0b480b08664b540b58465b05454a38673506260326481326140317621432184b0b4802130421064b996b853a887b6b5865486b086508642a5a285a875a375846584a37183867381633261403176214321b48064306130421053a887b6b08642a5a285a87560326431403176214321421087b68673216376212130
private theorem box7179_11_gram3_checked : box7179_11_gram3.checkToFrom row7179Orientation.signs (fun _ => false) box7179_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box7179_11_gram3_run (by decide +kernel)

private def box7179_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_11_gram2_right.bind (run row7179Orientation.signs 32 0xb372b362b241b421b480b2704230213042103210b186b08642a5a285a875b865867381737063b1727132603272314031762165214321402121304210321087b6b28651868673513276212130))).map Grid.toRows)
private def box7179_11_gram4_run0 : Option (Grid 12) := box7179_11_gram4_run0Rows.map Grid.ofRows
private theorem box7179_11_gram4_run0_eq : (box7179_11_gram2_right.bind (run row7179Orientation.signs 32 0xb372b362b241b421b480b2704230213042103210b186b08642a5a285a875b865867381737063b1727132603272314031762165214321402121304210321087b6b28651868673513276212130)) = box7179_11_gram4_run0 := by decide +kernel

private def box7179_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_11_gram4_run0.bind (run row7179Orientation.signs 6 0xb372b362b241b421b480b270))).map Grid.toRows)
private def box7179_11_gram4_run32 : Option (Grid 12) := box7179_11_gram4_run32Rows.map Grid.ofRows
private theorem box7179_11_gram4_run32_eq : (box7179_11_gram4_run0.bind (run row7179Orientation.signs 6 0xb372b362b241b421b480b270)) = box7179_11_gram4_run32 := by decide +kernel

private theorem box7179_11_gram4_run : box7179_11_gram2_right.bind (run row7179Orientation.signs 38 0xb372b362b241b421b480b2704230213042103210b186b08642a5a285a875b865867381737063b1727132603272314031762165214321402121304210321087b6b28651868673513276212130) = box7179_11_gram4_run32 :=
  run_from_eq row7179Orientation.signs 32 6 0xb372b362b241b421b480b2704230213042103210b186b08642a5a285a875b865867381737063b1727132603272314031762165214321402121304210321087b6b28651868673513276212130 box7179_11_gram4_run0_eq (box7179_11_gram4_run32_eq)

def box7179_11_gram4 : Tree 12 := .close 38 0xb372b362b241b421b480b2704230213042103210b186b08642a5a285a875b865867381737063b1727132603272314031762165214321402121304210321087b6b28651868673513276212130
private theorem box7179_11_gram4_checked : box7179_11_gram4.checkToFrom row7179Orientation.signs (fun _ => false) box7179_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box7179_11_gram4_run (by decide +kernel)

def box7179_11_gram2 : Tree 12 := .split 8 0x403142a5a285a875b165b18787534371 2 3 (84768255089014) box7179_11_gram3 box7179_11_gram4
private theorem box7179_11_gram2_checked : box7179_11_gram2.checkToFrom row7179Orientation.signs (fun _ => false) box7179_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box7179_11_gram2_run box7179_11_gram2_left_eq box7179_11_gram2_right_eq box7179_11_gram3_checked box7179_11_gram4_checked

def box7179_11_gram0 : Tree 12 := .split 46 0x51868265718386738163516370637621217065b853a887b5a875b86571838673706376212130321065b8b58687b5b86571838673326176212130321065b8b58687b596b5b86551a4a18371838673b062326176212170b586b28687b5 3 5 (-110974242043359) box7179_11_gram1 box7179_11_gram2
private theorem box7179_11_gram0_checked : box7179_11_gram0.checkToFrom row7179Orientation.signs (fun _ => false) box7179_11_start = true :=
  Tree.checkToFrom_split_eq box7179_11_gram0_run box7179_11_gram0_left_eq box7179_11_gram0_right_eq box7179_11_gram1_checked box7179_11_gram2_checked

def box7179_11 : CoherenceTree 12 := .box box7179_11_gram0

theorem box7179_11_checked : box7179_11.withAngles row7179Pattern row7179Orientation.signs row7179Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7179Pattern) (s := row7179Orientation.signs) (cuts := row7179Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box7179_11_gram0)
    box7179_11_start_eq box7179_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

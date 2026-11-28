module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box9409_3_start : Option (Grid 12) := box9409_3_startRows.map Grid.ofRows
private theorem box9409_3_start_eq : (some (angleStart row9409Pattern row9409Cuts (204896190859312, 205265626766245))) = box9409_3_start := by decide +kernel

private def box9409_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_3_start.bind (run row9409Orientation.signs 1 0x3270))).map Grid.toRows)
private def box9409_3_gram0_run0 : Option (Grid 12) := box9409_3_gram0_run0Rows.map Grid.ofRows
private theorem box9409_3_gram0_run0_eq : (box9409_3_start.bind (run row9409Orientation.signs 1 0x3270)) = box9409_3_gram0_run0 := by decide +kernel

private theorem box9409_3_gram0_run : box9409_3_start.bind (run row9409Orientation.signs 1 0x3270) = box9409_3_gram0_run0 :=
  box9409_3_gram0_run0_eq

private def box9409_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_3_gram0_run0 0 0 5 6 (111046945961443) false).map Grid.toRows)
private def box9409_3_gram0_left : Option (Grid 12) := box9409_3_gram0_leftRows.map Grid.ofRows
private theorem box9409_3_gram0_left_eq : splitChild? row9409Orientation.signs box9409_3_gram0_run0 0 0 5 6 (111046945961443) false = box9409_3_gram0_left := by decide +kernel

private def box9409_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_3_gram0_run0 0 0 5 6 (111046945961443) true).map Grid.toRows)
private def box9409_3_gram0_right : Option (Grid 12) := box9409_3_gram0_rightRows.map Grid.ofRows
private theorem box9409_3_gram0_right_eq : splitChild? row9409Orientation.signs box9409_3_gram0_run0 0 0 5 6 (111046945961443) true = box9409_3_gram0_right := by decide +kernel

private def box9409_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_3_gram0_left.bind (run row9409Orientation.signs 32 0x81438241213043104031324043108143403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380))).map Grid.toRows)
private def box9409_3_gram1_run0 : Option (Grid 12) := box9409_3_gram1_run0Rows.map Grid.ofRows
private theorem box9409_3_gram1_run0_eq : (box9409_3_gram0_left.bind (run row9409Orientation.signs 32 0x81438241213043104031324043108143403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380)) = box9409_3_gram1_run0 := by decide +kernel

private def box9409_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_3_gram1_run0.bind (run row9409Orientation.signs 3 0x814382412130))).map Grid.toRows)
private def box9409_3_gram1_run32 : Option (Grid 12) := box9409_3_gram1_run32Rows.map Grid.ofRows
private theorem box9409_3_gram1_run32_eq : (box9409_3_gram1_run0.bind (run row9409Orientation.signs 3 0x814382412130)) = box9409_3_gram1_run32 := by decide +kernel

private theorem box9409_3_gram1_run : box9409_3_gram0_left.bind (run row9409Orientation.signs 35 0x81438241213043104031324043108143403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380) = box9409_3_gram1_run32 :=
  run_from_eq row9409Orientation.signs 32 3 0x81438241213043104031324043108143403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380 box9409_3_gram1_run0_eq (box9409_3_gram1_run32_eq)

private def box9409_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_3_gram1_run32 0 0 6 9 (-113378073571005) false).map Grid.toRows)
private def box9409_3_gram1_left : Option (Grid 12) := box9409_3_gram1_leftRows.map Grid.ofRows
private theorem box9409_3_gram1_left_eq : splitChild? row9409Orientation.signs box9409_3_gram1_run32 0 0 6 9 (-113378073571005) false = box9409_3_gram1_left := by decide +kernel

private def box9409_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_3_gram1_run32 0 0 6 9 (-113378073571005) true).map Grid.toRows)
private def box9409_3_gram1_right : Option (Grid 12) := box9409_3_gram1_rightRows.map Grid.ofRows
private theorem box9409_3_gram1_right_eq : splitChild? row9409Orientation.signs box9409_3_gram1_run32 0 0 6 9 (-113378073571005) true = box9409_3_gram1_right := by decide +kernel

private def box9409_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_3_gram1_left.bind (run row9409Orientation.signs 32 0x906292a8a29882a68240864240314321438082402130321021848143403143212130321021842130321082a62184864282a686428240824121303210218482a686a99264))).map Grid.toRows)
private def box9409_3_gram2_run0 : Option (Grid 12) := box9409_3_gram2_run0Rows.map Grid.ofRows
private theorem box9409_3_gram2_run0_eq : (box9409_3_gram1_left.bind (run row9409Orientation.signs 32 0x906292a8a29882a68240864240314321438082402130321021848143403143212130321021842130321082a62184864282a686428240824121303210218482a686a99264)) = box9409_3_gram2_run0 := by decide +kernel

private def box9409_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_3_gram2_run0.bind (run row9409Orientation.signs 2 0x906292a8))).map Grid.toRows)
private def box9409_3_gram2_run32 : Option (Grid 12) := box9409_3_gram2_run32Rows.map Grid.ofRows
private theorem box9409_3_gram2_run32_eq : (box9409_3_gram2_run0.bind (run row9409Orientation.signs 2 0x906292a8)) = box9409_3_gram2_run32 := by decide +kernel

private theorem box9409_3_gram2_run : box9409_3_gram1_left.bind (run row9409Orientation.signs 34 0x906292a8a29882a68240864240314321438082402130321021848143403143212130321021842130321082a62184864282a686428240824121303210218482a686a99264) = box9409_3_gram2_run32 :=
  run_from_eq row9409Orientation.signs 32 2 0x906292a8a29882a68240864240314321438082402130321021848143403143212130321021842130321082a62184864282a686428240824121303210218482a686a99264 box9409_3_gram2_run0_eq (box9409_3_gram2_run32_eq)

def box9409_3_gram2 : Tree 12 := .close 34 0x906292a8a29882a68240864240314321438082402130321021848143403143212130321021842130321082a62184864282a686428240824121303210218482a686a99264
private theorem box9409_3_gram2_checked : box9409_3_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box9409_3_gram2_run (by decide +kernel)

private def box9409_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_3_gram1_right.bind (run row9409Orientation.signs 32 0x982082ba80a9a2b892b890a8b298a09882a6a0849084b8734082b372a0628642b3429042804260428732403143214380428082402130321092a8b29882a64295a28421846084864240314321438082402130321092a84295a28440314321438082402130321092a8a284403143214380824021303210403143214380213032102184817287324031432143808240213032102184814382414031432121303210b8a92184b864a4b982a6b4968694))).map Grid.toRows)
private def box9409_3_gram3_run0 : Option (Grid 12) := box9409_3_gram3_run0Rows.map Grid.ofRows
private theorem box9409_3_gram3_run0_eq : (box9409_3_gram1_right.bind (run row9409Orientation.signs 32 0x982082ba80a9a2b892b890a8b298a09882a6a0849084b8734082b372a0628642b3429042804260428732403143214380428082402130321092a8b29882a64295a28421846084864240314321438082402130321092a84295a28440314321438082402130321092a8a284403143214380824021303210403143214380213032102184817287324031432143808240213032102184814382414031432121303210b8a92184b864a4b982a6b4968694)) = box9409_3_gram3_run0 := by decide +kernel

private def box9409_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_3_gram3_run0.bind (run row9409Orientation.signs 32 0x982082ba80a9a2b892b890a8b298a09882a6a0849084b8734082b372a0628642b3429042804260428732403143214380428082402130321092a8b29882a64295a28421846084864240314321438082402130321092a84295a28440314321438082402130321092a8a28440314321))).map Grid.toRows)
private def box9409_3_gram3_run32 : Option (Grid 12) := box9409_3_gram3_run32Rows.map Grid.ofRows
private theorem box9409_3_gram3_run32_eq : (box9409_3_gram3_run0.bind (run row9409Orientation.signs 32 0x982082ba80a9a2b892b890a8b298a09882a6a0849084b8734082b372a0628642b3429042804260428732403143214380428082402130321092a8b29882a64295a28421846084864240314321438082402130321092a84295a28440314321438082402130321092a8a28440314321)) = box9409_3_gram3_run32 := by decide +kernel

private def box9409_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_3_gram3_run32.bind (run row9409Orientation.signs 23 0x982082ba80a9a2b892b890a8b298a09882a6a0849084b8734082b372a0628642b342904280426042873240314321))).map Grid.toRows)
private def box9409_3_gram3_run64 : Option (Grid 12) := box9409_3_gram3_run64Rows.map Grid.ofRows
private theorem box9409_3_gram3_run64_eq : (box9409_3_gram3_run32.bind (run row9409Orientation.signs 23 0x982082ba80a9a2b892b890a8b298a09882a6a0849084b8734082b372a0628642b342904280426042873240314321)) = box9409_3_gram3_run64 := by decide +kernel

private theorem box9409_3_gram3_run : box9409_3_gram1_right.bind (run row9409Orientation.signs 87 0x982082ba80a9a2b892b890a8b298a09882a6a0849084b8734082b372a0628642b3429042804260428732403143214380428082402130321092a8b29882a64295a28421846084864240314321438082402130321092a84295a28440314321438082402130321092a8a284403143214380824021303210403143214380213032102184817287324031432143808240213032102184814382414031432121303210b8a92184b864a4b982a6b4968694) = box9409_3_gram3_run64 :=
  run_from_eq row9409Orientation.signs 32 55 0x982082ba80a9a2b892b890a8b298a09882a6a0849084b8734082b372a0628642b3429042804260428732403143214380428082402130321092a8b29882a64295a28421846084864240314321438082402130321092a84295a28440314321438082402130321092a8a284403143214380824021303210403143214380213032102184817287324031432143808240213032102184814382414031432121303210b8a92184b864a4b982a6b4968694 box9409_3_gram3_run0_eq (run_from_eq row9409Orientation.signs 32 23 0x982082ba80a9a2b892b890a8b298a09882a6a0849084b8734082b372a0628642b3429042804260428732403143214380428082402130321092a8b29882a64295a28421846084864240314321438082402130321092a84295a28440314321438082402130321092a8a28440314321 box9409_3_gram3_run32_eq (box9409_3_gram3_run64_eq))

def box9409_3_gram3 : Tree 12 := .close 87 0x982082ba80a9a2b892b890a8b298a09882a6a0849084b8734082b372a0628642b3429042804260428732403143214380428082402130321092a8b29882a64295a28421846084864240314321438082402130321092a84295a28440314321438082402130321092a8a284403143214380824021303210403143214380213032102184817287324031432143808240213032102184814382414031432121303210b8a92184b864a4b982a6b4968694
private theorem box9409_3_gram3_checked : box9409_3_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box9409_3_gram3_run (by decide +kernel)

def box9409_3_gram1 : Tree 12 := .split 35 0x81438241213043104031324043108143403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310a26540314380 6 9 (-113378073571005) box9409_3_gram2 box9409_3_gram3
private theorem box9409_3_gram1_checked : box9409_3_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box9409_3_gram1_run box9409_3_gram1_left_eq box9409_3_gram1_right_eq box9409_3_gram2_checked box9409_3_gram3_checked

private def box9409_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_3_gram0_right.bind (run row9409Orientation.signs 32 0x81437032213032404310403143804310403143804310403143804310403143804310403143804310403143806571403143804310a2b6b276b46551649652765240314380))).map Grid.toRows)
private def box9409_3_gram4_run0 : Option (Grid 12) := box9409_3_gram4_run0Rows.map Grid.ofRows
private theorem box9409_3_gram4_run0_eq : (box9409_3_gram0_right.bind (run row9409Orientation.signs 32 0x81437032213032404310403143804310403143804310403143804310403143804310403143804310403143806571403143804310a2b6b276b46551649652765240314380)) = box9409_3_gram4_run0 := by decide +kernel

private def box9409_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_3_gram4_run0.bind (run row9409Orientation.signs 2 0x81437032))).map Grid.toRows)
private def box9409_3_gram4_run32 : Option (Grid 12) := box9409_3_gram4_run32Rows.map Grid.ofRows
private theorem box9409_3_gram4_run32_eq : (box9409_3_gram4_run0.bind (run row9409Orientation.signs 2 0x81437032)) = box9409_3_gram4_run32 := by decide +kernel

private theorem box9409_3_gram4_run : box9409_3_gram0_right.bind (run row9409Orientation.signs 34 0x81437032213032404310403143804310403143804310403143804310403143804310403143804310403143806571403143804310a2b6b276b46551649652765240314380) = box9409_3_gram4_run32 :=
  run_from_eq row9409Orientation.signs 32 2 0x81437032213032404310403143804310403143804310403143804310403143804310403143804310403143806571403143804310a2b6b276b46551649652765240314380 box9409_3_gram4_run0_eq (box9409_3_gram4_run32_eq)

private def box9409_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_3_gram4_run32 0 0 6 9 (-84226834691251) false).map Grid.toRows)
private def box9409_3_gram4_left : Option (Grid 12) := box9409_3_gram4_leftRows.map Grid.ofRows
private theorem box9409_3_gram4_left_eq : splitChild? row9409Orientation.signs box9409_3_gram4_run32 0 0 6 9 (-84226834691251) false = box9409_3_gram4_left := by decide +kernel

private def box9409_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_3_gram4_run32 0 0 6 9 (-84226834691251) true).map Grid.toRows)
private def box9409_3_gram4_right : Option (Grid 12) := box9409_3_gram4_rightRows.map Grid.ofRows
private theorem box9409_3_gram4_right_eq : splitChild? row9409Orientation.signs box9409_3_gram4_run32 0 0 6 9 (-84226834691251) true = box9409_3_gram4_right := by decide +kernel

private def box9409_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_3_gram4_left.bind (run row9409Orientation.signs 19 0x824082a9a29882a6a2659265657486548241854021303210547621745062607176b974b99765))).map Grid.toRows)
private def box9409_3_gram5_run0 : Option (Grid 12) := box9409_3_gram5_run0Rows.map Grid.ofRows
private theorem box9409_3_gram5_run0_eq : (box9409_3_gram4_left.bind (run row9409Orientation.signs 19 0x824082a9a29882a6a2659265657486548241854021303210547621745062607176b974b99765)) = box9409_3_gram5_run0 := by decide +kernel

private theorem box9409_3_gram5_run : box9409_3_gram4_left.bind (run row9409Orientation.signs 19 0x824082a9a29882a6a2659265657486548241854021303210547621745062607176b974b99765) = box9409_3_gram5_run0 :=
  box9409_3_gram5_run0_eq

def box9409_3_gram5 : Tree 12 := .close 19 0x824082a9a29882a6a2659265657486548241854021303210547621745062607176b974b99765
private theorem box9409_3_gram5_checked : box9409_3_gram5.checkToFrom row9409Orientation.signs (fun _ => false) box9409_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box9409_3_gram5_run (by decide +kernel)

private def box9409_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_3_gram4_right.bind (run row9409Orientation.signs 13 0xa28686a582a5a265658485648562824186a982a6819686949164))).map Grid.toRows)
private def box9409_3_gram6_run0 : Option (Grid 12) := box9409_3_gram6_run0Rows.map Grid.ofRows
private theorem box9409_3_gram6_run0_eq : (box9409_3_gram4_right.bind (run row9409Orientation.signs 13 0xa28686a582a5a265658485648562824186a982a6819686949164)) = box9409_3_gram6_run0 := by decide +kernel

private theorem box9409_3_gram6_run : box9409_3_gram4_right.bind (run row9409Orientation.signs 13 0xa28686a582a5a265658485648562824186a982a6819686949164) = box9409_3_gram6_run0 :=
  box9409_3_gram6_run0_eq

def box9409_3_gram6 : Tree 12 := .close 13 0xa28686a582a5a265658485648562824186a982a6819686949164
private theorem box9409_3_gram6_checked : box9409_3_gram6.checkToFrom row9409Orientation.signs (fun _ => false) box9409_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box9409_3_gram6_run (by decide +kernel)

def box9409_3_gram4 : Tree 12 := .split 34 0x81437032213032404310403143804310403143804310403143804310403143804310403143804310403143806571403143804310a2b6b276b46551649652765240314380 6 9 (-84226834691251) box9409_3_gram5 box9409_3_gram6
private theorem box9409_3_gram4_checked : box9409_3_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_3_gram4_run box9409_3_gram4_left_eq box9409_3_gram4_right_eq box9409_3_gram5_checked box9409_3_gram6_checked

def box9409_3_gram0 : Tree 12 := .split 1 0x3270 5 6 (111046945961443) box9409_3_gram1 box9409_3_gram4
private theorem box9409_3_gram0_checked : box9409_3_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_3_start = true :=
  Tree.checkToFrom_split_eq box9409_3_gram0_run box9409_3_gram0_left_eq box9409_3_gram0_right_eq box9409_3_gram1_checked box9409_3_gram4_checked

def box9409_3 : CoherenceTree 12 := .box box9409_3_gram0

theorem box9409_3_checked : box9409_3.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box9409_3_gram0)
    box9409_3_start_eq box9409_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

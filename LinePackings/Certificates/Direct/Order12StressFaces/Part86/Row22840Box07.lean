module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22840 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22840_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22840Pattern row22840Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box22840_7_start : Option (Grid 12) := box22840_7_startRows.map Grid.ofRows
private theorem box22840_7_start_eq : (some (angleStart row22840Pattern row22840Cuts (209329421742506, 209698857649439))) = box22840_7_start := by decide +kernel

private def box22840_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_7_start.bind (run row22840Orientation.signs 8 0x215321303210a694a184a0732153a581))).map Grid.toRows)
private def box22840_7_gram0_run0 : Option (Grid 12) := box22840_7_gram0_run0Rows.map Grid.ofRows
private theorem box22840_7_gram0_run0_eq : (box22840_7_start.bind (run row22840Orientation.signs 8 0x215321303210a694a184a0732153a581)) = box22840_7_gram0_run0 := by decide +kernel

private theorem box22840_7_gram0_run : box22840_7_start.bind (run row22840Orientation.signs 8 0x215321303210a694a184a0732153a581) = box22840_7_gram0_run0 :=
  box22840_7_gram0_run0_eq

private def box22840_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_7_gram0_run0 0 0 1 9 (138207053596677) false).map Grid.toRows)
private def box22840_7_gram0_left : Option (Grid 12) := box22840_7_gram0_leftRows.map Grid.ofRows
private theorem box22840_7_gram0_left_eq : splitChild? row22840Orientation.signs box22840_7_gram0_run0 0 0 1 9 (138207053596677) false = box22840_7_gram0_left := by decide +kernel

private def box22840_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_7_gram0_run0 0 0 1 9 (138207053596677) true).map Grid.toRows)
private def box22840_7_gram0_right : Option (Grid 12) := box22840_7_gram0_rightRows.map Grid.ofRows
private theorem box22840_7_gram0_right_eq : splitChild? row22840Orientation.signs box22840_7_gram0_run0 0 0 1 9 (138207053596677) true = box22840_7_gram0_right := by decide +kernel

private def box22840_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_7_gram0_left.bind (run row22840Orientation.signs 22 0x732121303210719491a32173a3712130321073a9719491a32173a3712130321071a4a194a193215321303210))).map Grid.toRows)
private def box22840_7_gram1_run0 : Option (Grid 12) := box22840_7_gram1_run0Rows.map Grid.ofRows
private theorem box22840_7_gram1_run0_eq : (box22840_7_gram0_left.bind (run row22840Orientation.signs 22 0x732121303210719491a32173a3712130321073a9719491a32173a3712130321071a4a194a193215321303210)) = box22840_7_gram1_run0 := by decide +kernel

private theorem box22840_7_gram1_run : box22840_7_gram0_left.bind (run row22840Orientation.signs 22 0x732121303210719491a32173a3712130321073a9719491a32173a3712130321071a4a194a193215321303210) = box22840_7_gram1_run0 :=
  box22840_7_gram1_run0_eq

def box22840_7_gram1 : Tree 12 := .close 22 0x732121303210719491a32173a3712130321073a9719491a32173a3712130321071a4a194a193215321303210
private theorem box22840_7_gram1_checked : box22840_7_gram1.checkToFrom row22840Orientation.signs (fun _ => false) box22840_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box22840_7_gram1_run (by decide +kernel)

private def box22840_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_7_gram0_right.bind (run row22840Orientation.signs 12 0x213032102153213032102153213032102153321021303210))).map Grid.toRows)
private def box22840_7_gram2_run0 : Option (Grid 12) := box22840_7_gram2_run0Rows.map Grid.ofRows
private theorem box22840_7_gram2_run0_eq : (box22840_7_gram0_right.bind (run row22840Orientation.signs 12 0x213032102153213032102153213032102153321021303210)) = box22840_7_gram2_run0 := by decide +kernel

private theorem box22840_7_gram2_run : box22840_7_gram0_right.bind (run row22840Orientation.signs 12 0x213032102153213032102153213032102153321021303210) = box22840_7_gram2_run0 :=
  box22840_7_gram2_run0_eq

private def box22840_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_7_gram2_run0 0 0 1 9 (173952955623058) false).map Grid.toRows)
private def box22840_7_gram2_left : Option (Grid 12) := box22840_7_gram2_leftRows.map Grid.ofRows
private theorem box22840_7_gram2_left_eq : splitChild? row22840Orientation.signs box22840_7_gram2_run0 0 0 1 9 (173952955623058) false = box22840_7_gram2_left := by decide +kernel

private def box22840_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_7_gram2_run0 0 0 1 9 (173952955623058) true).map Grid.toRows)
private def box22840_7_gram2_right : Option (Grid 12) := box22840_7_gram2_rightRows.map Grid.ofRows
private theorem box22840_7_gram2_right_eq : splitChild? row22840Orientation.signs box22840_7_gram2_run0 0 0 1 9 (173952955623058) true = box22840_7_gram2_right := by decide +kernel

private def box22840_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_7_gram2_left.bind (run row22840Orientation.signs 7 0x7321213073203210217370317194))).map Grid.toRows)
private def box22840_7_gram3_run0 : Option (Grid 12) := box22840_7_gram3_run0Rows.map Grid.ofRows
private theorem box22840_7_gram3_run0_eq : (box22840_7_gram2_left.bind (run row22840Orientation.signs 7 0x7321213073203210217370317194)) = box22840_7_gram3_run0 := by decide +kernel

private theorem box22840_7_gram3_run : box22840_7_gram2_left.bind (run row22840Orientation.signs 7 0x7321213073203210217370317194) = box22840_7_gram3_run0 :=
  box22840_7_gram3_run0_eq

def box22840_7_gram3 : Tree 12 := .close 7 0x7321213073203210217370317194
private theorem box22840_7_gram3_checked : box22840_7_gram3.checkToFrom row22840Orientation.signs (fun _ => false) box22840_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box22840_7_gram3_run (by decide +kernel)

private def box22840_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_7_gram2_right.bind (run row22840Orientation.signs 3 0x7031a1947194))).map Grid.toRows)
private def box22840_7_gram4_run0 : Option (Grid 12) := box22840_7_gram4_run0Rows.map Grid.ofRows
private theorem box22840_7_gram4_run0_eq : (box22840_7_gram2_right.bind (run row22840Orientation.signs 3 0x7031a1947194)) = box22840_7_gram4_run0 := by decide +kernel

private theorem box22840_7_gram4_run : box22840_7_gram2_right.bind (run row22840Orientation.signs 3 0x7031a1947194) = box22840_7_gram4_run0 :=
  box22840_7_gram4_run0_eq

private def box22840_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_7_gram4_run0 0 0 1 9 (191825906636248) false).map Grid.toRows)
private def box22840_7_gram4_left : Option (Grid 12) := box22840_7_gram4_leftRows.map Grid.ofRows
private theorem box22840_7_gram4_left_eq : splitChild? row22840Orientation.signs box22840_7_gram4_run0 0 0 1 9 (191825906636248) false = box22840_7_gram4_left := by decide +kernel

private def box22840_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_7_gram4_run0 0 0 1 9 (191825906636248) true).map Grid.toRows)
private def box22840_7_gram4_right : Option (Grid 12) := box22840_7_gram4_rightRows.map Grid.ofRows
private theorem box22840_7_gram4_right_eq : splitChild? row22840Orientation.signs box22840_7_gram4_run0 0 0 1 9 (191825906636248) true = box22840_7_gram4_right := by decide +kernel

private def box22840_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_7_gram4_left.bind (run row22840Orientation.signs 16 0x73212130321021733271732121303210217373912130321021a77194a273a391))).map Grid.toRows)
private def box22840_7_gram5_run0 : Option (Grid 12) := box22840_7_gram5_run0Rows.map Grid.ofRows
private theorem box22840_7_gram5_run0_eq : (box22840_7_gram4_left.bind (run row22840Orientation.signs 16 0x73212130321021733271732121303210217373912130321021a77194a273a391)) = box22840_7_gram5_run0 := by decide +kernel

private theorem box22840_7_gram5_run : box22840_7_gram4_left.bind (run row22840Orientation.signs 16 0x73212130321021733271732121303210217373912130321021a77194a273a391) = box22840_7_gram5_run0 :=
  box22840_7_gram5_run0_eq

def box22840_7_gram5 : Tree 12 := .close 16 0x73212130321021733271732121303210217373912130321021a77194a273a391
private theorem box22840_7_gram5_checked : box22840_7_gram5.checkToFrom row22840Orientation.signs (fun _ => false) box22840_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box22840_7_gram5_run (by decide +kernel)

private def box22840_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_7_gram4_right.bind (run row22840Orientation.signs 27 0x4297817387a1817387a1a690924032407320a09470948173403192a7a6977394a27387a1a39143717690a1947194925395a143919031))).map Grid.toRows)
private def box22840_7_gram6_run0 : Option (Grid 12) := box22840_7_gram6_run0Rows.map Grid.ofRows
private theorem box22840_7_gram6_run0_eq : (box22840_7_gram4_right.bind (run row22840Orientation.signs 27 0x4297817387a1817387a1a690924032407320a09470948173403192a7a6977394a27387a1a39143717690a1947194925395a143919031)) = box22840_7_gram6_run0 := by decide +kernel

private theorem box22840_7_gram6_run : box22840_7_gram4_right.bind (run row22840Orientation.signs 27 0x4297817387a1817387a1a690924032407320a09470948173403192a7a6977394a27387a1a39143717690a1947194925395a143919031) = box22840_7_gram6_run0 :=
  box22840_7_gram6_run0_eq

private def box22840_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_7_gram6_run0 0 0 1 9 (200762382142843) false).map Grid.toRows)
private def box22840_7_gram6_left : Option (Grid 12) := box22840_7_gram6_leftRows.map Grid.ofRows
private theorem box22840_7_gram6_left_eq : splitChild? row22840Orientation.signs box22840_7_gram6_run0 0 0 1 9 (200762382142843) false = box22840_7_gram6_left := by decide +kernel

private def box22840_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_7_gram6_run0 0 0 1 9 (200762382142843) true).map Grid.toRows)
private def box22840_7_gram6_right : Option (Grid 12) := box22840_7_gram6_rightRows.map Grid.ofRows
private theorem box22840_7_gram6_right_eq : splitChild? row22840Orientation.signs box22840_7_gram6_run0 0 0 1 9 (200762382142843) true = box22840_7_gram6_right := by decide +kernel

private def box22840_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_7_gram6_left.bind (run row22840Orientation.signs 32 0x86b5869385736352753298a187a165a1a681537173212130321061a965b886b5857381732173753287a186a165a17391a5718571a6902130321061a921a7a1947194a094a2738173a3917391409190312130))).map Grid.toRows)
private def box22840_7_gram7_run0 : Option (Grid 12) := box22840_7_gram7_run0Rows.map Grid.ofRows
private theorem box22840_7_gram7_run0_eq : (box22840_7_gram6_left.bind (run row22840Orientation.signs 32 0x86b5869385736352753298a187a165a1a681537173212130321061a965b886b5857381732173753287a186a165a17391a5718571a6902130321061a921a7a1947194a094a2738173a3917391409190312130)) = box22840_7_gram7_run0 := by decide +kernel

private def box22840_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_7_gram7_run0.bind (run row22840Orientation.signs 9 0x86b5869385736352753298a187a165a1a681))).map Grid.toRows)
private def box22840_7_gram7_run32 : Option (Grid 12) := box22840_7_gram7_run32Rows.map Grid.ofRows
private theorem box22840_7_gram7_run32_eq : (box22840_7_gram7_run0.bind (run row22840Orientation.signs 9 0x86b5869385736352753298a187a165a1a681)) = box22840_7_gram7_run32 := by decide +kernel

private theorem box22840_7_gram7_run : box22840_7_gram6_left.bind (run row22840Orientation.signs 41 0x86b5869385736352753298a187a165a1a681537173212130321061a965b886b5857381732173753287a186a165a17391a5718571a6902130321061a921a7a1947194a094a2738173a3917391409190312130) = box22840_7_gram7_run32 :=
  run_from_eq row22840Orientation.signs 32 9 0x86b5869385736352753298a187a165a1a681537173212130321061a965b886b5857381732173753287a186a165a17391a5718571a6902130321061a921a7a1947194a094a2738173a3917391409190312130 box22840_7_gram7_run0_eq (box22840_7_gram7_run32_eq)

def box22840_7_gram7 : Tree 12 := .close 41 0x86b5869385736352753298a187a165a1a681537173212130321061a965b886b5857381732173753287a186a165a17391a5718571a6902130321061a921a7a1947194a094a2738173a3917391409190312130
private theorem box22840_7_gram7_checked : box22840_7_gram7.checkToFrom row22840Orientation.signs (fun _ => false) box22840_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box22840_7_gram7_run (by decide +kernel)

private def box22840_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_7_gram6_right.bind (run row22840Orientation.signs 32 0x65416490546061a965b8508785b686b58593809360527532703298a187a186a195a165a1a6818671a57154715371703140315021321076a961a965b886b5859381732173753298a187a186a195a165a17391a571857153714371a6903240213061a942a7a2977394a1947194a094a273817387a1a3917391439190319240))).map Grid.toRows)
private def box22840_7_gram8_run0 : Option (Grid 12) := box22840_7_gram8_run0Rows.map Grid.ofRows
private theorem box22840_7_gram8_run0_eq : (box22840_7_gram6_right.bind (run row22840Orientation.signs 32 0x65416490546061a965b8508785b686b58593809360527532703298a187a186a195a165a1a6818671a57154715371703140315021321076a961a965b886b5859381732173753298a187a186a195a165a17391a571857153714371a6903240213061a942a7a2977394a1947194a094a273817387a1a3917391439190319240)) = box22840_7_gram8_run0 := by decide +kernel

private def box22840_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_7_gram8_run0.bind (run row22840Orientation.signs 31 0x65416490546061a965b8508785b686b58593809360527532703298a187a186a195a165a1a6818671a57154715371703140315021321076a961a965b886b5))).map Grid.toRows)
private def box22840_7_gram8_run32 : Option (Grid 12) := box22840_7_gram8_run32Rows.map Grid.ofRows
private theorem box22840_7_gram8_run32_eq : (box22840_7_gram8_run0.bind (run row22840Orientation.signs 31 0x65416490546061a965b8508785b686b58593809360527532703298a187a186a195a165a1a6818671a57154715371703140315021321076a961a965b886b5)) = box22840_7_gram8_run32 := by decide +kernel

private theorem box22840_7_gram8_run : box22840_7_gram6_right.bind (run row22840Orientation.signs 63 0x65416490546061a965b8508785b686b58593809360527532703298a187a186a195a165a1a6818671a57154715371703140315021321076a961a965b886b5859381732173753298a187a186a195a165a17391a571857153714371a6903240213061a942a7a2977394a1947194a094a273817387a1a3917391439190319240) = box22840_7_gram8_run32 :=
  run_from_eq row22840Orientation.signs 32 31 0x65416490546061a965b8508785b686b58593809360527532703298a187a186a195a165a1a6818671a57154715371703140315021321076a961a965b886b5859381732173753298a187a186a195a165a17391a571857153714371a6903240213061a942a7a2977394a1947194a094a273817387a1a3917391439190319240 box22840_7_gram8_run0_eq (box22840_7_gram8_run32_eq)

def box22840_7_gram8 : Tree 12 := .close 63 0x65416490546061a965b8508785b686b58593809360527532703298a187a186a195a165a1a6818671a57154715371703140315021321076a961a965b886b5859381732173753298a187a186a195a165a17391a571857153714371a6903240213061a942a7a2977394a1947194a094a273817387a1a3917391439190319240
private theorem box22840_7_gram8_checked : box22840_7_gram8.checkToFrom row22840Orientation.signs (fun _ => false) box22840_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box22840_7_gram8_run (by decide +kernel)

def box22840_7_gram6 : Tree 12 := .split 27 0x4297817387a1817387a1a690924032407320a09470948173403192a7a6977394a27387a1a39143717690a1947194925395a143919031 1 9 (200762382142843) box22840_7_gram7 box22840_7_gram8
private theorem box22840_7_gram6_checked : box22840_7_gram6.checkToFrom row22840Orientation.signs (fun _ => false) box22840_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box22840_7_gram6_run box22840_7_gram6_left_eq box22840_7_gram6_right_eq box22840_7_gram7_checked box22840_7_gram8_checked

def box22840_7_gram4 : Tree 12 := .split 3 0x7031a1947194 1 9 (191825906636248) box22840_7_gram5 box22840_7_gram6
private theorem box22840_7_gram4_checked : box22840_7_gram4.checkToFrom row22840Orientation.signs (fun _ => false) box22840_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box22840_7_gram4_run box22840_7_gram4_left_eq box22840_7_gram4_right_eq box22840_7_gram5_checked box22840_7_gram6_checked

def box22840_7_gram2 : Tree 12 := .split 12 0x213032102153213032102153213032102153321021303210 1 9 (173952955623058) box22840_7_gram3 box22840_7_gram4
private theorem box22840_7_gram2_checked : box22840_7_gram2.checkToFrom row22840Orientation.signs (fun _ => false) box22840_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box22840_7_gram2_run box22840_7_gram2_left_eq box22840_7_gram2_right_eq box22840_7_gram3_checked box22840_7_gram4_checked

def box22840_7_gram0 : Tree 12 := .split 8 0x215321303210a694a184a0732153a581 1 9 (138207053596677) box22840_7_gram1 box22840_7_gram2
private theorem box22840_7_gram0_checked : box22840_7_gram0.checkToFrom row22840Orientation.signs (fun _ => false) box22840_7_start = true :=
  Tree.checkToFrom_split_eq box22840_7_gram0_run box22840_7_gram0_left_eq box22840_7_gram0_right_eq box22840_7_gram1_checked box22840_7_gram2_checked

def box22840_7 : CoherenceTree 12 := .box box22840_7_gram0

theorem box22840_7_checked : box22840_7.withAngles row22840Pattern row22840Orientation.signs row22840Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22840Pattern) (s := row22840Orientation.signs) (cuts := row22840Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box22840_7_gram0)
    box22840_7_start_eq box22840_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

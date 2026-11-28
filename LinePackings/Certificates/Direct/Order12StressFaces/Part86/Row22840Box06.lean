module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22840 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22840_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22840Pattern row22840Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box22840_6_start : Option (Grid 12) := box22840_6_startRows.map Grid.ofRows
private theorem box22840_6_start_eq : (some (angleStart row22840Pattern row22840Cuts (208959985835573, 209329421742506))) = box22840_6_start := by decide +kernel

private def box22840_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_6_start.bind (run row22840Orientation.signs 16 0x215332102153213032102153213032102153213032102153a694a173a073a581))).map Grid.toRows)
private def box22840_6_gram0_run0 : Option (Grid 12) := box22840_6_gram0_run0Rows.map Grid.ofRows
private theorem box22840_6_gram0_run0_eq : (box22840_6_start.bind (run row22840Orientation.signs 16 0x215332102153213032102153213032102153213032102153a694a173a073a581)) = box22840_6_gram0_run0 := by decide +kernel

private theorem box22840_6_gram0_run : box22840_6_start.bind (run row22840Orientation.signs 16 0x215332102153213032102153213032102153213032102153a694a173a073a581) = box22840_6_gram0_run0 :=
  box22840_6_gram0_run0_eq

private def box22840_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_6_gram0_run0 0 0 1 9 (137325449498890) false).map Grid.toRows)
private def box22840_6_gram0_left : Option (Grid 12) := box22840_6_gram0_leftRows.map Grid.ofRows
private theorem box22840_6_gram0_left_eq : splitChild? row22840Orientation.signs box22840_6_gram0_run0 0 0 1 9 (137325449498890) false = box22840_6_gram0_left := by decide +kernel

private def box22840_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_6_gram0_run0 0 0 1 9 (137325449498890) true).map Grid.toRows)
private def box22840_6_gram0_right : Option (Grid 12) := box22840_6_gram0_rightRows.map Grid.ofRows
private theorem box22840_6_gram0_right_eq : splitChild? row22840Orientation.signs box22840_6_gram0_run0 0 0 1 9 (137325449498890) true = box22840_6_gram0_right := by decide +kernel

private def box22840_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_6_gram0_left.bind (run row22840Orientation.signs 18 0x9174713232712130321073a9719491a32173a3712130321071a4a194a193215321303210))).map Grid.toRows)
private def box22840_6_gram1_run0 : Option (Grid 12) := box22840_6_gram1_run0Rows.map Grid.ofRows
private theorem box22840_6_gram1_run0_eq : (box22840_6_gram0_left.bind (run row22840Orientation.signs 18 0x9174713232712130321073a9719491a32173a3712130321071a4a194a193215321303210)) = box22840_6_gram1_run0 := by decide +kernel

private theorem box22840_6_gram1_run : box22840_6_gram0_left.bind (run row22840Orientation.signs 18 0x9174713232712130321073a9719491a32173a3712130321071a4a194a193215321303210) = box22840_6_gram1_run0 :=
  box22840_6_gram1_run0_eq

def box22840_6_gram1 : Tree 12 := .close 18 0x9174713232712130321073a9719491a32173a3712130321071a4a194a193215321303210
private theorem box22840_6_gram1_checked : box22840_6_gram1.checkToFrom row22840Orientation.signs (fun _ => false) box22840_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box22840_6_gram1_run (by decide +kernel)

private theorem box22840_6_gram2_run : box22840_6_gram0_right.bind (run row22840Orientation.signs 0 0x0) = box22840_6_gram0_right :=
  run_from_zero row22840Orientation.signs 0 box22840_6_gram0_right

private def box22840_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_6_gram0_right 0 0 1 9 (173327435620698) false).map Grid.toRows)
private def box22840_6_gram2_left : Option (Grid 12) := box22840_6_gram2_leftRows.map Grid.ofRows
private theorem box22840_6_gram2_left_eq : splitChild? row22840Orientation.signs box22840_6_gram0_right 0 0 1 9 (173327435620698) false = box22840_6_gram2_left := by decide +kernel

private def box22840_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_6_gram0_right 0 0 1 9 (173327435620698) true).map Grid.toRows)
private def box22840_6_gram2_right : Option (Grid 12) := box22840_6_gram2_rightRows.map Grid.ofRows
private theorem box22840_6_gram2_right_eq : splitChild? row22840Orientation.signs box22840_6_gram0_right 0 0 1 9 (173327435620698) true = box22840_6_gram2_right := by decide +kernel

private def box22840_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_6_gram2_left.bind (run row22840Orientation.signs 7 0x7321213073203210217370317194))).map Grid.toRows)
private def box22840_6_gram3_run0 : Option (Grid 12) := box22840_6_gram3_run0Rows.map Grid.ofRows
private theorem box22840_6_gram3_run0_eq : (box22840_6_gram2_left.bind (run row22840Orientation.signs 7 0x7321213073203210217370317194)) = box22840_6_gram3_run0 := by decide +kernel

private theorem box22840_6_gram3_run : box22840_6_gram2_left.bind (run row22840Orientation.signs 7 0x7321213073203210217370317194) = box22840_6_gram3_run0 :=
  box22840_6_gram3_run0_eq

def box22840_6_gram3 : Tree 12 := .close 7 0x7321213073203210217370317194
private theorem box22840_6_gram3_checked : box22840_6_gram3.checkToFrom row22840Orientation.signs (fun _ => false) box22840_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box22840_6_gram3_run (by decide +kernel)

private def box22840_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_6_gram2_right.bind (run row22840Orientation.signs 1 0xa194))).map Grid.toRows)
private def box22840_6_gram4_run0 : Option (Grid 12) := box22840_6_gram4_run0Rows.map Grid.ofRows
private theorem box22840_6_gram4_run0_eq : (box22840_6_gram2_right.bind (run row22840Orientation.signs 1 0xa194)) = box22840_6_gram4_run0 := by decide +kernel

private theorem box22840_6_gram4_run : box22840_6_gram2_right.bind (run row22840Orientation.signs 1 0xa194) = box22840_6_gram4_run0 :=
  box22840_6_gram4_run0_eq

private def box22840_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_6_gram4_run0 0 0 1 9 (191328428681602) false).map Grid.toRows)
private def box22840_6_gram4_left : Option (Grid 12) := box22840_6_gram4_leftRows.map Grid.ofRows
private theorem box22840_6_gram4_left_eq : splitChild? row22840Orientation.signs box22840_6_gram4_run0 0 0 1 9 (191328428681602) false = box22840_6_gram4_left := by decide +kernel

private def box22840_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_6_gram4_run0 0 0 1 9 (191328428681602) true).map Grid.toRows)
private def box22840_6_gram4_right : Option (Grid 12) := box22840_6_gram4_rightRows.map Grid.ofRows
private theorem box22840_6_gram4_right_eq : splitChild? row22840Orientation.signs box22840_6_gram4_run0 0 0 1 9 (191328428681602) true = box22840_6_gram4_right := by decide +kernel

private def box22840_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_6_gram4_left.bind (run row22840Orientation.signs 19 0x2170213032102173703232717031732121303210217373912130321021a7a1947194a273a391))).map Grid.toRows)
private def box22840_6_gram5_run0 : Option (Grid 12) := box22840_6_gram5_run0Rows.map Grid.ofRows
private theorem box22840_6_gram5_run0_eq : (box22840_6_gram4_left.bind (run row22840Orientation.signs 19 0x2170213032102173703232717031732121303210217373912130321021a7a1947194a273a391)) = box22840_6_gram5_run0 := by decide +kernel

private theorem box22840_6_gram5_run : box22840_6_gram4_left.bind (run row22840Orientation.signs 19 0x2170213032102173703232717031732121303210217373912130321021a7a1947194a273a391) = box22840_6_gram5_run0 :=
  box22840_6_gram5_run0_eq

def box22840_6_gram5 : Tree 12 := .close 19 0x2170213032102173703232717031732121303210217373912130321021a7a1947194a273a391
private theorem box22840_6_gram5_checked : box22840_6_gram5.checkToFrom row22840Orientation.signs (fun _ => false) box22840_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box22840_6_gram5_run (by decide +kernel)

private def box22840_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_6_gram4_right.bind (run row22840Orientation.signs 32 0x61a98173217387a186a1a6812130321061a98173217387a186a1a68121303210817321732130321021303210217387a186a12130321061a9217321303210a2978173217387a19240213032102173213032108173217387a1a6903240213073203210a0947094403185714371a194719443919031))).map Grid.toRows)
private def box22840_6_gram6_run0 : Option (Grid 12) := box22840_6_gram6_run0Rows.map Grid.ofRows
private theorem box22840_6_gram6_run0_eq : (box22840_6_gram4_right.bind (run row22840Orientation.signs 32 0x61a98173217387a186a1a6812130321061a98173217387a186a1a68121303210817321732130321021303210217387a186a12130321061a9217321303210a2978173217387a19240213032102173213032108173217387a1a6903240213073203210a0947094403185714371a194719443919031)) = box22840_6_gram6_run0 := by decide +kernel

private def box22840_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_6_gram6_run0.bind (run row22840Orientation.signs 26 0x61a98173217387a186a1a6812130321061a98173217387a186a1a68121303210817321732130321021303210217387a186a12130))).map Grid.toRows)
private def box22840_6_gram6_run32 : Option (Grid 12) := box22840_6_gram6_run32Rows.map Grid.ofRows
private theorem box22840_6_gram6_run32_eq : (box22840_6_gram6_run0.bind (run row22840Orientation.signs 26 0x61a98173217387a186a1a6812130321061a98173217387a186a1a68121303210817321732130321021303210217387a186a12130)) = box22840_6_gram6_run32 := by decide +kernel

private theorem box22840_6_gram6_run : box22840_6_gram4_right.bind (run row22840Orientation.signs 58 0x61a98173217387a186a1a6812130321061a98173217387a186a1a68121303210817321732130321021303210217387a186a12130321061a9217321303210a2978173217387a19240213032102173213032108173217387a1a6903240213073203210a0947094403185714371a194719443919031) = box22840_6_gram6_run32 :=
  run_from_eq row22840Orientation.signs 32 26 0x61a98173217387a186a1a6812130321061a98173217387a186a1a68121303210817321732130321021303210217387a186a12130321061a9217321303210a2978173217387a19240213032102173213032108173217387a1a6903240213073203210a0947094403185714371a194719443919031 box22840_6_gram6_run0_eq (box22840_6_gram6_run32_eq)

private def box22840_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_6_gram6_run32 0 0 1 9 (200328925212054) false).map Grid.toRows)
private def box22840_6_gram6_left : Option (Grid 12) := box22840_6_gram6_leftRows.map Grid.ofRows
private theorem box22840_6_gram6_left_eq : splitChild? row22840Orientation.signs box22840_6_gram6_run32 0 0 1 9 (200328925212054) false = box22840_6_gram6_left := by decide +kernel

private def box22840_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_6_gram6_run32 0 0 1 9 (200328925212054) true).map Grid.toRows)
private def box22840_6_gram6_right : Option (Grid 12) := box22840_6_gram6_rightRows.map Grid.ofRows
private theorem box22840_6_gram6_right_eq : splitChild? row22840Orientation.signs box22840_6_gram6_run32 0 0 1 9 (200328925212054) true = box22840_6_gram6_right := by decide +kernel

private def box22840_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_6_gram6_left.bind (run row22840Orientation.signs 30 0x65b885b686b58573753287a186a165a1a681a57185715371327173212130321061a965b8a1947194857381732173753287a186a17391a68121303210))).map Grid.toRows)
private def box22840_6_gram7_run0 : Option (Grid 12) := box22840_6_gram7_run0Rows.map Grid.ofRows
private theorem box22840_6_gram7_run0_eq : (box22840_6_gram6_left.bind (run row22840Orientation.signs 30 0x65b885b686b58573753287a186a165a1a681a57185715371327173212130321061a965b8a1947194857381732173753287a186a17391a68121303210)) = box22840_6_gram7_run0 := by decide +kernel

private theorem box22840_6_gram7_run : box22840_6_gram6_left.bind (run row22840Orientation.signs 30 0x65b885b686b58573753287a186a165a1a681a57185715371327173212130321061a965b8a1947194857381732173753287a186a17391a68121303210) = box22840_6_gram7_run0 :=
  box22840_6_gram7_run0_eq

def box22840_6_gram7 : Tree 12 := .close 30 0x65b885b686b58573753287a186a165a1a681a57185715371327173212130321061a965b8a1947194857381732173753287a186a17391a68121303210
private theorem box22840_6_gram7_checked : box22840_6_gram7.checkToFrom row22840Orientation.signs (fun _ => false) box22840_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box22840_6_gram7_run (by decide +kernel)

private def box22840_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_6_gram6_right.bind (run row22840Orientation.signs 32 0x86b5869385737562635298a187a176a165a1a68153716390321061a965b886b58573817321736042753287a186a165a17391a571857153714031a6902130321061a942a77394a1947194a094a273817321737532a39173914391a681a271903121303210))).map Grid.toRows)
private def box22840_6_gram8_run0 : Option (Grid 12) := box22840_6_gram8_run0Rows.map Grid.ofRows
private theorem box22840_6_gram8_run0_eq : (box22840_6_gram6_right.bind (run row22840Orientation.signs 32 0x86b5869385737562635298a187a176a165a1a68153716390321061a965b886b58573817321736042753287a186a165a17391a571857153714031a6902130321061a942a77394a1947194a094a273817321737532a39173914391a681a271903121303210)) = box22840_6_gram8_run0 := by decide +kernel

private def box22840_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_6_gram8_run0.bind (run row22840Orientation.signs 18 0x86b5869385737562635298a187a176a165a1a68153716390321061a965b886b585738173))).map Grid.toRows)
private def box22840_6_gram8_run32 : Option (Grid 12) := box22840_6_gram8_run32Rows.map Grid.ofRows
private theorem box22840_6_gram8_run32_eq : (box22840_6_gram8_run0.bind (run row22840Orientation.signs 18 0x86b5869385737562635298a187a176a165a1a68153716390321061a965b886b585738173)) = box22840_6_gram8_run32 := by decide +kernel

private theorem box22840_6_gram8_run : box22840_6_gram6_right.bind (run row22840Orientation.signs 50 0x86b5869385737562635298a187a176a165a1a68153716390321061a965b886b58573817321736042753287a186a165a17391a571857153714031a6902130321061a942a77394a1947194a094a273817321737532a39173914391a681a271903121303210) = box22840_6_gram8_run32 :=
  run_from_eq row22840Orientation.signs 32 18 0x86b5869385737562635298a187a176a165a1a68153716390321061a965b886b58573817321736042753287a186a165a17391a571857153714031a6902130321061a942a77394a1947194a094a273817321737532a39173914391a681a271903121303210 box22840_6_gram8_run0_eq (box22840_6_gram8_run32_eq)

def box22840_6_gram8 : Tree 12 := .close 50 0x86b5869385737562635298a187a176a165a1a68153716390321061a965b886b58573817321736042753287a186a165a17391a571857153714031a6902130321061a942a77394a1947194a094a273817321737532a39173914391a681a271903121303210
private theorem box22840_6_gram8_checked : box22840_6_gram8.checkToFrom row22840Orientation.signs (fun _ => false) box22840_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box22840_6_gram8_run (by decide +kernel)

def box22840_6_gram6 : Tree 12 := .split 58 0x61a98173217387a186a1a6812130321061a98173217387a186a1a68121303210817321732130321021303210217387a186a12130321061a9217321303210a2978173217387a19240213032102173213032108173217387a1a6903240213073203210a0947094403185714371a194719443919031 1 9 (200328925212054) box22840_6_gram7 box22840_6_gram8
private theorem box22840_6_gram6_checked : box22840_6_gram6.checkToFrom row22840Orientation.signs (fun _ => false) box22840_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box22840_6_gram6_run box22840_6_gram6_left_eq box22840_6_gram6_right_eq box22840_6_gram7_checked box22840_6_gram8_checked

def box22840_6_gram4 : Tree 12 := .split 1 0xa194 1 9 (191328428681602) box22840_6_gram5 box22840_6_gram6
private theorem box22840_6_gram4_checked : box22840_6_gram4.checkToFrom row22840Orientation.signs (fun _ => false) box22840_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box22840_6_gram4_run box22840_6_gram4_left_eq box22840_6_gram4_right_eq box22840_6_gram5_checked box22840_6_gram6_checked

def box22840_6_gram2 : Tree 12 := .split 0 0x0 1 9 (173327435620698) box22840_6_gram3 box22840_6_gram4
private theorem box22840_6_gram2_checked : box22840_6_gram2.checkToFrom row22840Orientation.signs (fun _ => false) box22840_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box22840_6_gram2_run box22840_6_gram2_left_eq box22840_6_gram2_right_eq box22840_6_gram3_checked box22840_6_gram4_checked

def box22840_6_gram0 : Tree 12 := .split 16 0x215332102153213032102153213032102153213032102153a694a173a073a581 1 9 (137325449498890) box22840_6_gram1 box22840_6_gram2
private theorem box22840_6_gram0_checked : box22840_6_gram0.checkToFrom row22840Orientation.signs (fun _ => false) box22840_6_start = true :=
  Tree.checkToFrom_split_eq box22840_6_gram0_run box22840_6_gram0_left_eq box22840_6_gram0_right_eq box22840_6_gram1_checked box22840_6_gram2_checked

def box22840_6 : CoherenceTree 12 := .box box22840_6_gram0

theorem box22840_6_checked : box22840_6.withAngles row22840Pattern row22840Orientation.signs row22840Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22840Pattern) (s := row22840Orientation.signs) (cuts := row22840Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22840_6_gram0)
    box22840_6_start_eq box22840_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

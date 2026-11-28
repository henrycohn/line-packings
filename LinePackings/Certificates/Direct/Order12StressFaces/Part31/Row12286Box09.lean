module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12286_9_start : Option (Grid 12) := box12286_9_startRows.map Grid.ofRows
private theorem box12286_9_start_eq : (some (angleStart row12286Pattern row12286Cuts (207112806300908, 207482242207841))) = box12286_9_start := by decide +kernel

private def box12286_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_start.bind (run row12286Orientation.signs 10 0x2130321021303210213032102130326065a26082))).map Grid.toRows)
private def box12286_9_gram0_run0 : Option (Grid 12) := box12286_9_gram0_run0Rows.map Grid.ofRows
private theorem box12286_9_gram0_run0_eq : (box12286_9_start.bind (run row12286Orientation.signs 10 0x2130321021303210213032102130326065a26082)) = box12286_9_gram0_run0 := by decide +kernel

private theorem box12286_9_gram0_run : box12286_9_start.bind (run row12286Orientation.signs 10 0x2130321021303210213032102130326065a26082) = box12286_9_gram0_run0 :=
  box12286_9_gram0_run0_eq

private def box12286_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram0_run0 0 0 6 11 (-113253311686639) false).map Grid.toRows)
private def box12286_9_gram0_left : Option (Grid 12) := box12286_9_gram0_leftRows.map Grid.ofRows
private theorem box12286_9_gram0_left_eq : splitChild? row12286Orientation.signs box12286_9_gram0_run0 0 0 6 11 (-113253311686639) false = box12286_9_gram0_left := by decide +kernel

private def box12286_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram0_run0 0 0 6 11 (-113253311686639) true).map Grid.toRows)
private def box12286_9_gram0_right : Option (Grid 12) := box12286_9_gram0_rightRows.map Grid.ofRows
private theorem box12286_9_gram0_right_eq : splitChild? row12286Orientation.signs box12286_9_gram0_run0 0 0 6 11 (-113253311686639) true = box12286_9_gram0_right := by decide +kernel

private def box12286_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram0_left.bind (run row12286Orientation.signs 1 0x64ba))).map Grid.toRows)
private def box12286_9_gram1_run0 : Option (Grid 12) := box12286_9_gram1_run0Rows.map Grid.ofRows
private theorem box12286_9_gram1_run0_eq : (box12286_9_gram0_left.bind (run row12286Orientation.signs 1 0x64ba)) = box12286_9_gram1_run0 := by decide +kernel

private theorem box12286_9_gram1_run : box12286_9_gram0_left.bind (run row12286Orientation.signs 1 0x64ba) = box12286_9_gram1_run0 :=
  box12286_9_gram1_run0_eq

private def box12286_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram1_run0 0 0 5 6 (93703332853522) false).map Grid.toRows)
private def box12286_9_gram1_left : Option (Grid 12) := box12286_9_gram1_leftRows.map Grid.ofRows
private theorem box12286_9_gram1_left_eq : splitChild? row12286Orientation.signs box12286_9_gram1_run0 0 0 5 6 (93703332853522) false = box12286_9_gram1_left := by decide +kernel

private def box12286_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram1_run0 0 0 5 6 (93703332853522) true).map Grid.toRows)
private def box12286_9_gram1_right : Option (Grid 12) := box12286_9_gram1_rightRows.map Grid.ofRows
private theorem box12286_9_gram1_right_eq : splitChild? row12286Orientation.signs box12286_9_gram1_run0 0 0 5 6 (93703332853522) true = box12286_9_gram1_right := by decide +kernel

private def box12286_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram1_left.bind (run row12286Orientation.signs 32 0x61855164615451426451425161302130632032104296645132606130213063205120321061a460825062a1425142425121305120321086955142326021306582608250623260429686956495829592656582608282959265))).map Grid.toRows)
private def box12286_9_gram2_run0 : Option (Grid 12) := box12286_9_gram2_run0Rows.map Grid.ofRows
private theorem box12286_9_gram2_run0_eq : (box12286_9_gram1_left.bind (run row12286Orientation.signs 32 0x61855164615451426451425161302130632032104296645132606130213063205120321061a460825062a1425142425121305120321086955142326021306582608250623260429686956495829592656582608282959265)) = box12286_9_gram2_run0 := by decide +kernel

private def box12286_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram2_run0.bind (run row12286Orientation.signs 12 0x618551646154514264514251613021306320321042966451))).map Grid.toRows)
private def box12286_9_gram2_run32 : Option (Grid 12) := box12286_9_gram2_run32Rows.map Grid.ofRows
private theorem box12286_9_gram2_run32_eq : (box12286_9_gram2_run0.bind (run row12286Orientation.signs 12 0x618551646154514264514251613021306320321042966451)) = box12286_9_gram2_run32 := by decide +kernel

private theorem box12286_9_gram2_run : box12286_9_gram1_left.bind (run row12286Orientation.signs 44 0x61855164615451426451425161302130632032104296645132606130213063205120321061a460825062a1425142425121305120321086955142326021306582608250623260429686956495829592656582608282959265) = box12286_9_gram2_run32 :=
  run_from_eq row12286Orientation.signs 32 12 0x61855164615451426451425161302130632032104296645132606130213063205120321061a460825062a1425142425121305120321086955142326021306582608250623260429686956495829592656582608282959265 box12286_9_gram2_run0_eq (box12286_9_gram2_run32_eq)

def box12286_9_gram2 : Tree 12 := .close 44 0x61855164615451426451425161302130632032104296645132606130213063205120321061a460825062a1425142425121305120321086955142326021306582608250623260429686956495829592656582608282959265
private theorem box12286_9_gram2_checked : box12286_9_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box12286_9_gram2_run (by decide +kernel)

private def box12286_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram1_right.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_9_gram3_run0 : Option (Grid 12) := box12286_9_gram3_run0Rows.map Grid.ofRows
private theorem box12286_9_gram3_run0_eq : (box12286_9_gram1_right.bind (run row12286Orientation.signs 1 0xb065)) = box12286_9_gram3_run0 := by decide +kernel

private theorem box12286_9_gram3_run : box12286_9_gram1_right.bind (run row12286Orientation.signs 1 0xb065) = box12286_9_gram3_run0 :=
  box12286_9_gram3_run0_eq

def box12286_9_gram3 : Tree 12 := .close 1 0xb065
private theorem box12286_9_gram3_checked : box12286_9_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_9_gram3_run (by decide +kernel)

def box12286_9_gram1 : Tree 12 := .split 1 0x64ba 5 6 (93703332853522) box12286_9_gram2 box12286_9_gram3
private theorem box12286_9_gram1_checked : box12286_9_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_9_gram1_run box12286_9_gram1_left_eq box12286_9_gram1_right_eq box12286_9_gram2_checked box12286_9_gram3_checked

private def box12286_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram0_right.bind (run row12286Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12286_9_gram4_run0 : Option (Grid 12) := box12286_9_gram4_run0Rows.map Grid.ofRows
private theorem box12286_9_gram4_run0_eq : (box12286_9_gram0_right.bind (run row12286Orientation.signs 1 0x3210)) = box12286_9_gram4_run0 := by decide +kernel

private theorem box12286_9_gram4_run : box12286_9_gram0_right.bind (run row12286Orientation.signs 1 0x3210) = box12286_9_gram4_run0 :=
  box12286_9_gram4_run0_eq

private def box12286_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram4_run0 0 0 5 6 (129475738619135) false).map Grid.toRows)
private def box12286_9_gram4_left : Option (Grid 12) := box12286_9_gram4_leftRows.map Grid.ofRows
private theorem box12286_9_gram4_left_eq : splitChild? row12286Orientation.signs box12286_9_gram4_run0 0 0 5 6 (129475738619135) false = box12286_9_gram4_left := by decide +kernel

private def box12286_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram4_run0 0 0 5 6 (129475738619135) true).map Grid.toRows)
private def box12286_9_gram4_right : Option (Grid 12) := box12286_9_gram4_rightRows.map Grid.ofRows
private theorem box12286_9_gram4_right_eq : splitChild? row12286Orientation.signs box12286_9_gram4_run0 0 0 5 6 (129475738619135) true = box12286_9_gram4_right := by decide +kernel

private theorem box12286_9_gram5_run : box12286_9_gram4_left.bind (run row12286Orientation.signs 0 0x0) = box12286_9_gram4_left :=
  run_from_zero row12286Orientation.signs 0 box12286_9_gram4_left

private def box12286_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram4_left 0 0 6 11 (-68285359274277) false).map Grid.toRows)
private def box12286_9_gram5_left : Option (Grid 12) := box12286_9_gram5_leftRows.map Grid.ofRows
private theorem box12286_9_gram5_left_eq : splitChild? row12286Orientation.signs box12286_9_gram4_left 0 0 6 11 (-68285359274277) false = box12286_9_gram5_left := by decide +kernel

private def box12286_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram4_left 0 0 6 11 (-68285359274277) true).map Grid.toRows)
private def box12286_9_gram5_right : Option (Grid 12) := box12286_9_gram5_rightRows.map Grid.ofRows
private theorem box12286_9_gram5_right_eq : splitChild? row12286Orientation.signs box12286_9_gram4_left 0 0 6 11 (-68285359274277) true = box12286_9_gram5_right := by decide +kernel

private theorem box12286_9_gram6_run : box12286_9_gram5_left.bind (run row12286Orientation.signs 0 0x0) = box12286_9_gram5_left :=
  run_from_zero row12286Orientation.signs 0 box12286_9_gram5_left

private def box12286_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram5_left 0 0 5 6 (90999953987706) false).map Grid.toRows)
private def box12286_9_gram6_left : Option (Grid 12) := box12286_9_gram6_leftRows.map Grid.ofRows
private theorem box12286_9_gram6_left_eq : splitChild? row12286Orientation.signs box12286_9_gram5_left 0 0 5 6 (90999953987706) false = box12286_9_gram6_left := by decide +kernel

private def box12286_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram5_left 0 0 5 6 (90999953987706) true).map Grid.toRows)
private def box12286_9_gram6_right : Option (Grid 12) := box12286_9_gram6_rightRows.map Grid.ofRows
private theorem box12286_9_gram6_right_eq : splitChild? row12286Orientation.signs box12286_9_gram5_left 0 0 5 6 (90999953987706) true = box12286_9_gram6_right := by decide +kernel

private def box12286_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram6_left.bind (run row12286Orientation.signs 22 0x2130512032104296508250623260213060823260869564958295926565826082536086958295926565825062))).map Grid.toRows)
private def box12286_9_gram7_run0 : Option (Grid 12) := box12286_9_gram7_run0Rows.map Grid.ofRows
private theorem box12286_9_gram7_run0_eq : (box12286_9_gram6_left.bind (run row12286Orientation.signs 22 0x2130512032104296508250623260213060823260869564958295926565826082536086958295926565825062)) = box12286_9_gram7_run0 := by decide +kernel

private theorem box12286_9_gram7_run : box12286_9_gram6_left.bind (run row12286Orientation.signs 22 0x2130512032104296508250623260213060823260869564958295926565826082536086958295926565825062) = box12286_9_gram7_run0 :=
  box12286_9_gram7_run0_eq

private def box12286_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram7_run0 0 0 6 11 (-90769335480458) false).map Grid.toRows)
private def box12286_9_gram7_left : Option (Grid 12) := box12286_9_gram7_leftRows.map Grid.ofRows
private theorem box12286_9_gram7_left_eq : splitChild? row12286Orientation.signs box12286_9_gram7_run0 0 0 6 11 (-90769335480458) false = box12286_9_gram7_left := by decide +kernel

private def box12286_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram7_run0 0 0 6 11 (-90769335480458) true).map Grid.toRows)
private def box12286_9_gram7_right : Option (Grid 12) := box12286_9_gram7_rightRows.map Grid.ofRows
private theorem box12286_9_gram7_right_eq : splitChild? row12286Orientation.signs box12286_9_gram7_run0 0 0 6 11 (-90769335480458) true = box12286_9_gram7_right := by decide +kernel

private def box12286_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram7_left.bind (run row12286Orientation.signs 9 0x40214251a7b672b6b1525142213063203210))).map Grid.toRows)
private def box12286_9_gram8_run0 : Option (Grid 12) := box12286_9_gram8_run0Rows.map Grid.ofRows
private theorem box12286_9_gram8_run0_eq : (box12286_9_gram7_left.bind (run row12286Orientation.signs 9 0x40214251a7b672b6b1525142213063203210)) = box12286_9_gram8_run0 := by decide +kernel

private theorem box12286_9_gram8_run : box12286_9_gram7_left.bind (run row12286Orientation.signs 9 0x40214251a7b672b6b1525142213063203210) = box12286_9_gram8_run0 :=
  box12286_9_gram8_run0_eq

private def box12286_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram8_run0 0 0 5 6 (73761641668684) false).map Grid.toRows)
private def box12286_9_gram8_left : Option (Grid 12) := box12286_9_gram8_leftRows.map Grid.ofRows
private theorem box12286_9_gram8_left_eq : splitChild? row12286Orientation.signs box12286_9_gram8_run0 0 0 5 6 (73761641668684) false = box12286_9_gram8_left := by decide +kernel

private def box12286_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram8_run0 0 0 5 6 (73761641668684) true).map Grid.toRows)
private def box12286_9_gram8_right : Option (Grid 12) := box12286_9_gram8_rightRows.map Grid.ofRows
private theorem box12286_9_gram8_right_eq : splitChild? row12286Orientation.signs box12286_9_gram8_run0 0 0 5 6 (73761641668684) true = box12286_9_gram8_right := by decide +kernel

private def box12286_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram8_left.bind (run row12286Orientation.signs 13 0xa17661546152a142514261302130512042963286649550628652))).map Grid.toRows)
private def box12286_9_gram9_run0 : Option (Grid 12) := box12286_9_gram9_run0Rows.map Grid.ofRows
private theorem box12286_9_gram9_run0_eq : (box12286_9_gram8_left.bind (run row12286Orientation.signs 13 0xa17661546152a142514261302130512042963286649550628652)) = box12286_9_gram9_run0 := by decide +kernel

private theorem box12286_9_gram9_run : box12286_9_gram8_left.bind (run row12286Orientation.signs 13 0xa17661546152a142514261302130512042963286649550628652) = box12286_9_gram9_run0 :=
  box12286_9_gram9_run0_eq

def box12286_9_gram9 : Tree 12 := .close 13 0xa17661546152a142514261302130512042963286649550628652
private theorem box12286_9_gram9_checked : box12286_9_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box12286_9_gram9_run (by decide +kernel)

private def box12286_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram8_right.bind (run row12286Orientation.signs 32 0x61ba61b7b1a6b176a17661546453a14251424271726174514251432161302130632051204310321074a65086426540656194645360829152514221305120431075b6429653863286508686956495829592654065))).map Grid.toRows)
private def box12286_9_gram10_run0 : Option (Grid 12) := box12286_9_gram10_run0Rows.map Grid.ofRows
private theorem box12286_9_gram10_run0_eq : (box12286_9_gram8_right.bind (run row12286Orientation.signs 32 0x61ba61b7b1a6b176a17661546453a14251424271726174514251432161302130632051204310321074a65086426540656194645360829152514221305120431075b6429653863286508686956495829592654065)) = box12286_9_gram10_run0 := by decide +kernel

private def box12286_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram10_run0.bind (run row12286Orientation.signs 10 0x61ba61b7b1a6b176a17661546453a14251424271))).map Grid.toRows)
private def box12286_9_gram10_run32 : Option (Grid 12) := box12286_9_gram10_run32Rows.map Grid.ofRows
private theorem box12286_9_gram10_run32_eq : (box12286_9_gram10_run0.bind (run row12286Orientation.signs 10 0x61ba61b7b1a6b176a17661546453a14251424271)) = box12286_9_gram10_run32 := by decide +kernel

private theorem box12286_9_gram10_run : box12286_9_gram8_right.bind (run row12286Orientation.signs 42 0x61ba61b7b1a6b176a17661546453a14251424271726174514251432161302130632051204310321074a65086426540656194645360829152514221305120431075b6429653863286508686956495829592654065) = box12286_9_gram10_run32 :=
  run_from_eq row12286Orientation.signs 32 10 0x61ba61b7b1a6b176a17661546453a14251424271726174514251432161302130632051204310321074a65086426540656194645360829152514221305120431075b6429653863286508686956495829592654065 box12286_9_gram10_run0_eq (box12286_9_gram10_run32_eq)

def box12286_9_gram10 : Tree 12 := .close 42 0x61ba61b7b1a6b176a17661546453a14251424271726174514251432161302130632051204310321074a65086426540656194645360829152514221305120431075b6429653863286508686956495829592654065
private theorem box12286_9_gram10_checked : box12286_9_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box12286_9_gram10_run (by decide +kernel)

def box12286_9_gram8 : Tree 12 := .split 9 0x40214251a7b672b6b1525142213063203210 5 6 (73761641668684) box12286_9_gram9 box12286_9_gram10
private theorem box12286_9_gram8_checked : box12286_9_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box12286_9_gram8_run box12286_9_gram8_left_eq box12286_9_gram8_right_eq box12286_9_gram9_checked box12286_9_gram10_checked

private def box12286_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram7_right.bind (run row12286Orientation.signs 3 0x538663203210))).map Grid.toRows)
private def box12286_9_gram11_run0 : Option (Grid 12) := box12286_9_gram11_run0Rows.map Grid.ofRows
private theorem box12286_9_gram11_run0_eq : (box12286_9_gram7_right.bind (run row12286Orientation.signs 3 0x538663203210)) = box12286_9_gram11_run0 := by decide +kernel

private theorem box12286_9_gram11_run : box12286_9_gram7_right.bind (run row12286Orientation.signs 3 0x538663203210) = box12286_9_gram11_run0 :=
  box12286_9_gram11_run0_eq

private def box12286_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram11_run0 0 0 5 6 (73761641668684) false).map Grid.toRows)
private def box12286_9_gram11_left : Option (Grid 12) := box12286_9_gram11_leftRows.map Grid.ofRows
private theorem box12286_9_gram11_left_eq : splitChild? row12286Orientation.signs box12286_9_gram11_run0 0 0 5 6 (73761641668684) false = box12286_9_gram11_left := by decide +kernel

private def box12286_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram11_run0 0 0 5 6 (73761641668684) true).map Grid.toRows)
private def box12286_9_gram11_right : Option (Grid 12) := box12286_9_gram11_rightRows.map Grid.ofRows
private theorem box12286_9_gram11_right_eq : splitChild? row12286Orientation.signs box12286_9_gram11_run0 0 0 5 6 (73761641668684) true = box12286_9_gram11_right := by decide +kernel

private def box12286_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram11_left.bind (run row12286Orientation.signs 4 0xb386b385b8658652))).map Grid.toRows)
private def box12286_9_gram12_run0 : Option (Grid 12) := box12286_9_gram12_run0Rows.map Grid.ofRows
private theorem box12286_9_gram12_run0_eq : (box12286_9_gram11_left.bind (run row12286Orientation.signs 4 0xb386b385b8658652)) = box12286_9_gram12_run0 := by decide +kernel

private theorem box12286_9_gram12_run : box12286_9_gram11_left.bind (run row12286Orientation.signs 4 0xb386b385b8658652) = box12286_9_gram12_run0 :=
  box12286_9_gram12_run0_eq

def box12286_9_gram12 : Tree 12 := .close 4 0xb386b385b8658652
private theorem box12286_9_gram12_checked : box12286_9_gram12.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box12286_9_gram12_run (by decide +kernel)

private def box12286_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram11_right.bind (run row12286Orientation.signs 6 0x63b7b386b385b86553868695))).map Grid.toRows)
private def box12286_9_gram13_run0 : Option (Grid 12) := box12286_9_gram13_run0Rows.map Grid.ofRows
private theorem box12286_9_gram13_run0_eq : (box12286_9_gram11_right.bind (run row12286Orientation.signs 6 0x63b7b386b385b86553868695)) = box12286_9_gram13_run0 := by decide +kernel

private theorem box12286_9_gram13_run : box12286_9_gram11_right.bind (run row12286Orientation.signs 6 0x63b7b386b385b86553868695) = box12286_9_gram13_run0 :=
  box12286_9_gram13_run0_eq

def box12286_9_gram13 : Tree 12 := .close 6 0x63b7b386b385b86553868695
private theorem box12286_9_gram13_checked : box12286_9_gram13.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box12286_9_gram13_run (by decide +kernel)

def box12286_9_gram11 : Tree 12 := .split 3 0x538663203210 5 6 (73761641668684) box12286_9_gram12 box12286_9_gram13
private theorem box12286_9_gram11_checked : box12286_9_gram11.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box12286_9_gram11_run box12286_9_gram11_left_eq box12286_9_gram11_right_eq box12286_9_gram12_checked box12286_9_gram13_checked

def box12286_9_gram7 : Tree 12 := .split 22 0x2130512032104296508250623260213060823260869564958295926565826082536086958295926565825062 6 11 (-90769335480458) box12286_9_gram8 box12286_9_gram11
private theorem box12286_9_gram7_checked : box12286_9_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box12286_9_gram7_run box12286_9_gram7_left_eq box12286_9_gram7_right_eq box12286_9_gram8_checked box12286_9_gram11_checked

private def box12286_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram6_right.bind (run row12286Orientation.signs 13 0x21303210514221303260608251204296508664a5869582959265))).map Grid.toRows)
private def box12286_9_gram14_run0 : Option (Grid 12) := box12286_9_gram14_run0Rows.map Grid.ofRows
private theorem box12286_9_gram14_run0_eq : (box12286_9_gram6_right.bind (run row12286Orientation.signs 13 0x21303210514221303260608251204296508664a5869582959265)) = box12286_9_gram14_run0 := by decide +kernel

private theorem box12286_9_gram14_run : box12286_9_gram6_right.bind (run row12286Orientation.signs 13 0x21303210514221303260608251204296508664a5869582959265) = box12286_9_gram14_run0 :=
  box12286_9_gram14_run0_eq

private def box12286_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram14_run0 0 0 6 11 (-90769335480458) false).map Grid.toRows)
private def box12286_9_gram14_left : Option (Grid 12) := box12286_9_gram14_leftRows.map Grid.ofRows
private theorem box12286_9_gram14_left_eq : splitChild? row12286Orientation.signs box12286_9_gram14_run0 0 0 6 11 (-90769335480458) false = box12286_9_gram14_left := by decide +kernel

private def box12286_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram14_run0 0 0 6 11 (-90769335480458) true).map Grid.toRows)
private def box12286_9_gram14_right : Option (Grid 12) := box12286_9_gram14_rightRows.map Grid.ofRows
private theorem box12286_9_gram14_right_eq : splitChild? row12286Orientation.signs box12286_9_gram14_run0 0 0 6 11 (-90769335480458) true = box12286_9_gram14_right := by decide +kernel

private def box12286_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram14_left.bind (run row12286Orientation.signs 4 0x5142425163203210))).map Grid.toRows)
private def box12286_9_gram15_run0 : Option (Grid 12) := box12286_9_gram15_run0Rows.map Grid.ofRows
private theorem box12286_9_gram15_run0_eq : (box12286_9_gram14_left.bind (run row12286Orientation.signs 4 0x5142425163203210)) = box12286_9_gram15_run0 := by decide +kernel

private theorem box12286_9_gram15_run : box12286_9_gram14_left.bind (run row12286Orientation.signs 4 0x5142425163203210) = box12286_9_gram15_run0 :=
  box12286_9_gram15_run0_eq

private def box12286_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram15_run0 0 0 5 6 (110237846303420) false).map Grid.toRows)
private def box12286_9_gram15_left : Option (Grid 12) := box12286_9_gram15_leftRows.map Grid.ofRows
private theorem box12286_9_gram15_left_eq : splitChild? row12286Orientation.signs box12286_9_gram15_run0 0 0 5 6 (110237846303420) false = box12286_9_gram15_left := by decide +kernel

private def box12286_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram15_run0 0 0 5 6 (110237846303420) true).map Grid.toRows)
private def box12286_9_gram15_right : Option (Grid 12) := box12286_9_gram15_rightRows.map Grid.ofRows
private theorem box12286_9_gram15_right_eq : splitChild? row12286Orientation.signs box12286_9_gram15_run0 0 0 5 6 (110237846303420) true = box12286_9_gram15_right := by decide +kernel

private def box12286_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram15_left.bind (run row12286Orientation.signs 20 0x65436382432121306320431032104296406560824251213051205386328650868695829592655360))).map Grid.toRows)
private def box12286_9_gram16_run0 : Option (Grid 12) := box12286_9_gram16_run0Rows.map Grid.ofRows
private theorem box12286_9_gram16_run0_eq : (box12286_9_gram15_left.bind (run row12286Orientation.signs 20 0x65436382432121306320431032104296406560824251213051205386328650868695829592655360)) = box12286_9_gram16_run0 := by decide +kernel

private theorem box12286_9_gram16_run : box12286_9_gram15_left.bind (run row12286Orientation.signs 20 0x65436382432121306320431032104296406560824251213051205386328650868695829592655360) = box12286_9_gram16_run0 :=
  box12286_9_gram16_run0_eq

def box12286_9_gram16 : Tree 12 := .close 20 0x65436382432121306320431032104296406560824251213051205386328650868695829592655360
private theorem box12286_9_gram16_checked : box12286_9_gram16.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box12286_9_gram16_run (by decide +kernel)

private def box12286_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram15_right.bind (run row12286Orientation.signs 16 0xa182a862a852a1428132425154212130512042963286508664a5869582959265))).map Grid.toRows)
private def box12286_9_gram17_run0 : Option (Grid 12) := box12286_9_gram17_run0Rows.map Grid.ofRows
private theorem box12286_9_gram17_run0_eq : (box12286_9_gram15_right.bind (run row12286Orientation.signs 16 0xa182a862a852a1428132425154212130512042963286508664a5869582959265)) = box12286_9_gram17_run0 := by decide +kernel

private theorem box12286_9_gram17_run : box12286_9_gram15_right.bind (run row12286Orientation.signs 16 0xa182a862a852a1428132425154212130512042963286508664a5869582959265) = box12286_9_gram17_run0 :=
  box12286_9_gram17_run0_eq

def box12286_9_gram17 : Tree 12 := .close 16 0xa182a862a852a1428132425154212130512042963286508664a5869582959265
private theorem box12286_9_gram17_checked : box12286_9_gram17.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box12286_9_gram17_run (by decide +kernel)

def box12286_9_gram15 : Tree 12 := .split 4 0x5142425163203210 5 6 (110237846303420) box12286_9_gram16 box12286_9_gram17
private theorem box12286_9_gram15_checked : box12286_9_gram15.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box12286_9_gram15_run box12286_9_gram15_left_eq box12286_9_gram15_right_eq box12286_9_gram16_checked box12286_9_gram17_checked

private def box12286_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram14_right.bind (run row12286Orientation.signs 4 0x5142425163203210))).map Grid.toRows)
private def box12286_9_gram18_run0 : Option (Grid 12) := box12286_9_gram18_run0Rows.map Grid.ofRows
private theorem box12286_9_gram18_run0_eq : (box12286_9_gram14_right.bind (run row12286Orientation.signs 4 0x5142425163203210)) = box12286_9_gram18_run0 := by decide +kernel

private theorem box12286_9_gram18_run : box12286_9_gram14_right.bind (run row12286Orientation.signs 4 0x5142425163203210) = box12286_9_gram18_run0 :=
  box12286_9_gram18_run0_eq

private def box12286_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram18_run0 0 0 5 6 (110237846303420) false).map Grid.toRows)
private def box12286_9_gram18_left : Option (Grid 12) := box12286_9_gram18_leftRows.map Grid.ofRows
private theorem box12286_9_gram18_left_eq : splitChild? row12286Orientation.signs box12286_9_gram18_run0 0 0 5 6 (110237846303420) false = box12286_9_gram18_left := by decide +kernel

private def box12286_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram18_run0 0 0 5 6 (110237846303420) true).map Grid.toRows)
private def box12286_9_gram18_right : Option (Grid 12) := box12286_9_gram18_rightRows.map Grid.ofRows
private theorem box12286_9_gram18_right_eq : splitChild? row12286Orientation.signs box12286_9_gram18_run0 0 0 5 6 (110237846303420) true = box12286_9_gram18_right := by decide +kernel

private def box12286_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram18_left.bind (run row12286Orientation.signs 20 0x65436382432121306320431032104296406560824251213051205386328650868695829592655360))).map Grid.toRows)
private def box12286_9_gram19_run0 : Option (Grid 12) := box12286_9_gram19_run0Rows.map Grid.ofRows
private theorem box12286_9_gram19_run0_eq : (box12286_9_gram18_left.bind (run row12286Orientation.signs 20 0x65436382432121306320431032104296406560824251213051205386328650868695829592655360)) = box12286_9_gram19_run0 := by decide +kernel

private theorem box12286_9_gram19_run : box12286_9_gram18_left.bind (run row12286Orientation.signs 20 0x65436382432121306320431032104296406560824251213051205386328650868695829592655360) = box12286_9_gram19_run0 :=
  box12286_9_gram19_run0_eq

def box12286_9_gram19 : Tree 12 := .close 20 0x65436382432121306320431032104296406560824251213051205386328650868695829592655360
private theorem box12286_9_gram19_checked : box12286_9_gram19.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box12286_9_gram19_run (by decide +kernel)

private def box12286_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram18_right.bind (run row12286Orientation.signs 16 0xa182a862a852a1428132425154212130512042963286508664a5869582959265))).map Grid.toRows)
private def box12286_9_gram20_run0 : Option (Grid 12) := box12286_9_gram20_run0Rows.map Grid.ofRows
private theorem box12286_9_gram20_run0_eq : (box12286_9_gram18_right.bind (run row12286Orientation.signs 16 0xa182a862a852a1428132425154212130512042963286508664a5869582959265)) = box12286_9_gram20_run0 := by decide +kernel

private theorem box12286_9_gram20_run : box12286_9_gram18_right.bind (run row12286Orientation.signs 16 0xa182a862a852a1428132425154212130512042963286508664a5869582959265) = box12286_9_gram20_run0 :=
  box12286_9_gram20_run0_eq

def box12286_9_gram20 : Tree 12 := .close 16 0xa182a862a852a1428132425154212130512042963286508664a5869582959265
private theorem box12286_9_gram20_checked : box12286_9_gram20.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box12286_9_gram20_run (by decide +kernel)

def box12286_9_gram18 : Tree 12 := .split 4 0x5142425163203210 5 6 (110237846303420) box12286_9_gram19 box12286_9_gram20
private theorem box12286_9_gram18_checked : box12286_9_gram18.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box12286_9_gram18_run box12286_9_gram18_left_eq box12286_9_gram18_right_eq box12286_9_gram19_checked box12286_9_gram20_checked

def box12286_9_gram14 : Tree 12 := .split 13 0x21303210514221303260608251204296508664a5869582959265 6 11 (-90769335480458) box12286_9_gram15 box12286_9_gram18
private theorem box12286_9_gram14_checked : box12286_9_gram14.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box12286_9_gram14_run box12286_9_gram14_left_eq box12286_9_gram14_right_eq box12286_9_gram15_checked box12286_9_gram18_checked

def box12286_9_gram6 : Tree 12 := .split 0 0x0 5 6 (90999953987706) box12286_9_gram7 box12286_9_gram14
private theorem box12286_9_gram6_checked : box12286_9_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box12286_9_gram6_run box12286_9_gram6_left_eq box12286_9_gram6_right_eq box12286_9_gram7_checked box12286_9_gram14_checked

private def box12286_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram5_right.bind (run row12286Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12286_9_gram21_run0 : Option (Grid 12) := box12286_9_gram21_run0Rows.map Grid.ofRows
private theorem box12286_9_gram21_run0_eq : (box12286_9_gram5_right.bind (run row12286Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6)) = box12286_9_gram21_run0 := by decide +kernel

private theorem box12286_9_gram21_run : box12286_9_gram5_right.bind (run row12286Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6) = box12286_9_gram21_run0 :=
  box12286_9_gram21_run0_eq

def box12286_9_gram21 : Tree 12 := .close 5 0xa7b6b6a7a7b6b6a7a7b6
private theorem box12286_9_gram21_checked : box12286_9_gram21.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box12286_9_gram21_run (by decide +kernel)

def box12286_9_gram5 : Tree 12 := .split 0 0x0 6 11 (-68285359274277) box12286_9_gram6 box12286_9_gram21
private theorem box12286_9_gram5_checked : box12286_9_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box12286_9_gram5_run box12286_9_gram5_left_eq box12286_9_gram5_right_eq box12286_9_gram6_checked box12286_9_gram21_checked

private def box12286_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram4_right.bind (run row12286Orientation.signs 2 0x64a5a765))).map Grid.toRows)
private def box12286_9_gram22_run0 : Option (Grid 12) := box12286_9_gram22_run0Rows.map Grid.ofRows
private theorem box12286_9_gram22_run0_eq : (box12286_9_gram4_right.bind (run row12286Orientation.signs 2 0x64a5a765)) = box12286_9_gram22_run0 := by decide +kernel

private theorem box12286_9_gram22_run : box12286_9_gram4_right.bind (run row12286Orientation.signs 2 0x64a5a765) = box12286_9_gram22_run0 :=
  box12286_9_gram22_run0_eq

private def box12286_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram22_run0 0 0 6 11 (-68285359274277) false).map Grid.toRows)
private def box12286_9_gram22_left : Option (Grid 12) := box12286_9_gram22_leftRows.map Grid.ofRows
private theorem box12286_9_gram22_left_eq : splitChild? row12286Orientation.signs box12286_9_gram22_run0 0 0 6 11 (-68285359274277) false = box12286_9_gram22_left := by decide +kernel

private def box12286_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_9_gram22_run0 0 0 6 11 (-68285359274277) true).map Grid.toRows)
private def box12286_9_gram22_right : Option (Grid 12) := box12286_9_gram22_rightRows.map Grid.ofRows
private theorem box12286_9_gram22_right_eq : splitChild? row12286Orientation.signs box12286_9_gram22_run0 0 0 6 11 (-68285359274277) true = box12286_9_gram22_right := by decide +kernel

private def box12286_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram22_left.bind (run row12286Orientation.signs 32 0x518353a251a2a382a862a562a1425142a861a241a3213260816061302130631032105398a3b763b74296a17692b5b3859385a865b265926561a45362a142a132a3213260613021306320321065b95398a3b7429692b542a5b985b3859385b865b265926560825362a142326021306320321065b95398a5b6429642a5b69586958295b9859385b86592656082536232602130632065b9a5b692b586958295b985b865b26592656082326065b992b586958295b985b865b2659265608265b992b58695b985b865b26565b9b985b865))).map Grid.toRows)
private def box12286_9_gram23_run0 : Option (Grid 12) := box12286_9_gram23_run0Rows.map Grid.ofRows
private theorem box12286_9_gram23_run0_eq : (box12286_9_gram22_left.bind (run row12286Orientation.signs 32 0x518353a251a2a382a862a562a1425142a861a241a3213260816061302130631032105398a3b763b74296a17692b5b3859385a865b265926561a45362a142a132a3213260613021306320321065b95398a3b7429692b542a5b985b3859385b865b265926560825362a142326021306320321065b95398a5b6429642a5b69586958295b9859385b86592656082536232602130632065b9a5b692b586958295b985b865b26592656082326065b992b586958295b985b865b2659265608265b992b58695b985b865b26565b9b985b865)) = box12286_9_gram23_run0 := by decide +kernel

private def box12286_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram23_run0.bind (run row12286Orientation.signs 32 0x518353a251a2a382a862a562a1425142a861a241a3213260816061302130631032105398a3b763b74296a17692b5b3859385a865b265926561a45362a142a132a3213260613021306320321065b95398a3b7429692b542a5b985b3859385b865b265926560825362a142326021306320321065b95398a5b6429642a5b69586958295b9859385b865926560825362))).map Grid.toRows)
private def box12286_9_gram23_run32 : Option (Grid 12) := box12286_9_gram23_run32Rows.map Grid.ofRows
private theorem box12286_9_gram23_run32_eq : (box12286_9_gram23_run0.bind (run row12286Orientation.signs 32 0x518353a251a2a382a862a562a1425142a861a241a3213260816061302130631032105398a3b763b74296a17692b5b3859385a865b265926561a45362a142a132a3213260613021306320321065b95398a3b7429692b542a5b985b3859385b865b265926560825362a142326021306320321065b95398a5b6429642a5b69586958295b9859385b865926560825362)) = box12286_9_gram23_run32 := by decide +kernel

private def box12286_9_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram23_run32.bind (run row12286Orientation.signs 32 0x518353a251a2a382a862a562a1425142a861a241a3213260816061302130631032105398a3b763b74296a17692b5b3859385a865b265926561a45362a142a132a3213260613021306320321065b9))).map Grid.toRows)
private def box12286_9_gram23_run64 : Option (Grid 12) := box12286_9_gram23_run64Rows.map Grid.ofRows
private theorem box12286_9_gram23_run64_eq : (box12286_9_gram23_run32.bind (run row12286Orientation.signs 32 0x518353a251a2a382a862a562a1425142a861a241a3213260816061302130631032105398a3b763b74296a17692b5b3859385a865b265926561a45362a142a132a3213260613021306320321065b9)) = box12286_9_gram23_run64 := by decide +kernel

private def box12286_9_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram23_run64.bind (run row12286Orientation.signs 7 0x518353a251a2a382a862a562a142))).map Grid.toRows)
private def box12286_9_gram23_run96 : Option (Grid 12) := box12286_9_gram23_run96Rows.map Grid.ofRows
private theorem box12286_9_gram23_run96_eq : (box12286_9_gram23_run64.bind (run row12286Orientation.signs 7 0x518353a251a2a382a862a562a142)) = box12286_9_gram23_run96 := by decide +kernel

private theorem box12286_9_gram23_run : box12286_9_gram22_left.bind (run row12286Orientation.signs 103 0x518353a251a2a382a862a562a1425142a861a241a3213260816061302130631032105398a3b763b74296a17692b5b3859385a865b265926561a45362a142a132a3213260613021306320321065b95398a3b7429692b542a5b985b3859385b865b265926560825362a142326021306320321065b95398a5b6429642a5b69586958295b9859385b86592656082536232602130632065b9a5b692b586958295b985b865b26592656082326065b992b586958295b985b865b2659265608265b992b58695b985b865b26565b9b985b865) = box12286_9_gram23_run96 :=
  run_from_eq row12286Orientation.signs 32 71 0x518353a251a2a382a862a562a1425142a861a241a3213260816061302130631032105398a3b763b74296a17692b5b3859385a865b265926561a45362a142a132a3213260613021306320321065b95398a3b7429692b542a5b985b3859385b865b265926560825362a142326021306320321065b95398a5b6429642a5b69586958295b9859385b86592656082536232602130632065b9a5b692b586958295b985b865b26592656082326065b992b586958295b985b865b2659265608265b992b58695b985b865b26565b9b985b865 box12286_9_gram23_run0_eq (run_from_eq row12286Orientation.signs 32 39 0x518353a251a2a382a862a562a1425142a861a241a3213260816061302130631032105398a3b763b74296a17692b5b3859385a865b265926561a45362a142a132a3213260613021306320321065b95398a3b7429692b542a5b985b3859385b865b265926560825362a142326021306320321065b95398a5b6429642a5b69586958295b9859385b865926560825362 box12286_9_gram23_run32_eq (run_from_eq row12286Orientation.signs 32 7 0x518353a251a2a382a862a562a1425142a861a241a3213260816061302130631032105398a3b763b74296a17692b5b3859385a865b265926561a45362a142a132a3213260613021306320321065b9 box12286_9_gram23_run64_eq (box12286_9_gram23_run96_eq)))

def box12286_9_gram23 : Tree 12 := .close 103 0x518353a251a2a382a862a562a1425142a861a241a3213260816061302130631032105398a3b763b74296a17692b5b3859385a865b265926561a45362a142a132a3213260613021306320321065b95398a3b7429692b542a5b985b3859385b865b265926560825362a142326021306320321065b95398a5b6429642a5b69586958295b9859385b86592656082536232602130632065b9a5b692b586958295b985b865b26592656082326065b992b586958295b985b865b2659265608265b992b58695b985b865b26565b9b985b865
private theorem box12286_9_gram23_checked : box12286_9_gram23.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box12286_9_gram23_run (by decide +kernel)

private def box12286_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_9_gram22_right.bind (run row12286Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12286_9_gram24_run0 : Option (Grid 12) := box12286_9_gram24_run0Rows.map Grid.ofRows
private theorem box12286_9_gram24_run0_eq : (box12286_9_gram22_right.bind (run row12286Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6)) = box12286_9_gram24_run0 := by decide +kernel

private theorem box12286_9_gram24_run : box12286_9_gram22_right.bind (run row12286Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6) = box12286_9_gram24_run0 :=
  box12286_9_gram24_run0_eq

def box12286_9_gram24 : Tree 12 := .close 5 0xa7b6b6a7a7b6b6a7a7b6
private theorem box12286_9_gram24_checked : box12286_9_gram24.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box12286_9_gram24_run (by decide +kernel)

def box12286_9_gram22 : Tree 12 := .split 2 0x64a5a765 6 11 (-68285359274277) box12286_9_gram23 box12286_9_gram24
private theorem box12286_9_gram22_checked : box12286_9_gram22.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box12286_9_gram22_run box12286_9_gram22_left_eq box12286_9_gram22_right_eq box12286_9_gram23_checked box12286_9_gram24_checked

def box12286_9_gram4 : Tree 12 := .split 1 0x3210 5 6 (129475738619135) box12286_9_gram5 box12286_9_gram22
private theorem box12286_9_gram4_checked : box12286_9_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_9_gram4_run box12286_9_gram4_left_eq box12286_9_gram4_right_eq box12286_9_gram5_checked box12286_9_gram22_checked

def box12286_9_gram0 : Tree 12 := .split 10 0x2130321021303210213032102130326065a26082 6 11 (-113253311686639) box12286_9_gram1 box12286_9_gram4
private theorem box12286_9_gram0_checked : box12286_9_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_9_start = true :=
  Tree.checkToFrom_split_eq box12286_9_gram0_run box12286_9_gram0_left_eq box12286_9_gram0_right_eq box12286_9_gram1_checked box12286_9_gram4_checked

def box12286_9 : CoherenceTree 12 := .box box12286_9_gram0

theorem box12286_9_checked : box12286_9.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12286_9_gram0)
    box12286_9_start_eq box12286_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

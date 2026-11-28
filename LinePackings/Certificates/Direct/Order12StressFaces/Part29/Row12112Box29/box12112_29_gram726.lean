module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram698_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_29_gram726_run0 : Option (Grid 12) := box12112_29_gram726_run0Rows.map Grid.ofRows
private theorem box12112_29_gram726_run0_eq : (box12112_29_gram698_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_29_gram726_run0 := by decide +kernel

private theorem box12112_29_gram726_run : box12112_29_gram698_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_29_gram726_run0 :=
  box12112_29_gram726_run0_eq

private def box12112_29_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram726_run0 0 0 2 3 (41425312911852) false).map Grid.toRows)
private def box12112_29_gram726_left : Option (Grid 12) := box12112_29_gram726_leftRows.map Grid.ofRows
private theorem box12112_29_gram726_left_eq : splitChild? row12112Orientation.signs box12112_29_gram726_run0 0 0 2 3 (41425312911852) false = box12112_29_gram726_left := by decide +kernel

private def box12112_29_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram726_run0 0 0 2 3 (41425312911852) true).map Grid.toRows)
private def box12112_29_gram726_right : Option (Grid 12) := box12112_29_gram726_rightRows.map Grid.ofRows
private theorem box12112_29_gram726_right_eq : splitChild? row12112Orientation.signs box12112_29_gram726_run0 0 0 2 3 (41425312911852) true = box12112_29_gram726_right := by decide +kernel

private def box12112_29_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram726_left.bind (run row12112Orientation.signs 32 0xb132a1325132a2b8a186a8b5a265b832a632b5326532a2b85386a8b5a3b5a365b873b563b263b372b8326532a3b65386b263b3728132b130b2638163b063b37286327283b26351638652653261322130))).map Grid.toRows)
private def box12112_29_gram727_run0 : Option (Grid 12) := box12112_29_gram727_run0Rows.map Grid.ofRows
private theorem box12112_29_gram727_run0_eq : (box12112_29_gram726_left.bind (run row12112Orientation.signs 32 0xb132a1325132a2b8a186a8b5a265b832a632b5326532a2b85386a8b5a3b5a365b873b563b263b372b8326532a3b65386b263b3728132b130b2638163b063b37286327283b26351638652653261322130)) = box12112_29_gram727_run0 := by decide +kernel

private def box12112_29_gram727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram727_run0.bind (run row12112Orientation.signs 8 0xb132a1325132a2b8a186a8b5a265b832))).map Grid.toRows)
private def box12112_29_gram727_run32 : Option (Grid 12) := box12112_29_gram727_run32Rows.map Grid.ofRows
private theorem box12112_29_gram727_run32_eq : (box12112_29_gram727_run0.bind (run row12112Orientation.signs 8 0xb132a1325132a2b8a186a8b5a265b832)) = box12112_29_gram727_run32 := by decide +kernel

private theorem box12112_29_gram727_run : box12112_29_gram726_left.bind (run row12112Orientation.signs 40 0xb132a1325132a2b8a186a8b5a265b832a632b5326532a2b85386a8b5a3b5a365b873b563b263b372b8326532a3b65386b263b3728132b130b2638163b063b37286327283b26351638652653261322130) = box12112_29_gram727_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb132a1325132a2b8a186a8b5a265b832a632b5326532a2b85386a8b5a3b5a365b873b563b263b372b8326532a3b65386b263b3728132b130b2638163b063b37286327283b26351638652653261322130 box12112_29_gram727_run0_eq (box12112_29_gram727_run32_eq)

private def box12112_29_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram727_run32 0 0 3 6 (33128308897353) false).map Grid.toRows)
private def box12112_29_gram727_left : Option (Grid 12) := box12112_29_gram727_leftRows.map Grid.ofRows
private theorem box12112_29_gram727_left_eq : splitChild? row12112Orientation.signs box12112_29_gram727_run32 0 0 3 6 (33128308897353) false = box12112_29_gram727_left := by decide +kernel

private def box12112_29_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram727_run32 0 0 3 6 (33128308897353) true).map Grid.toRows)
private def box12112_29_gram727_right : Option (Grid 12) := box12112_29_gram727_rightRows.map Grid.ofRows
private theorem box12112_29_gram727_right_eq : splitChild? row12112Orientation.signs box12112_29_gram727_run32 0 0 3 6 (33128308897353) true = box12112_29_gram727_right := by decide +kernel

private def box12112_29_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram727_left.bind (run row12112Orientation.signs 9 0x653151baa1b85386a8b5b1a5b56351636132))).map Grid.toRows)
private def box12112_29_gram728_run0 : Option (Grid 12) := box12112_29_gram728_run0Rows.map Grid.ofRows
private theorem box12112_29_gram728_run0_eq : (box12112_29_gram727_left.bind (run row12112Orientation.signs 9 0x653151baa1b85386a8b5b1a5b56351636132)) = box12112_29_gram728_run0 := by decide +kernel

private theorem box12112_29_gram728_run : box12112_29_gram727_left.bind (run row12112Orientation.signs 9 0x653151baa1b85386a8b5b1a5b56351636132) = box12112_29_gram728_run0 :=
  box12112_29_gram728_run0_eq

def box12112_29_gram728 : Tree 12 := .close 9 0x653151baa1b85386a8b5b1a5b56351636132
private theorem box12112_29_gram728_checked : box12112_29_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram727_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram728_run (by decide +kernel)

private def box12112_29_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram727_right.bind (run row12112Orientation.signs 9 0x51baa186a8b5b1a5b5635163a63286326532))).map Grid.toRows)
private def box12112_29_gram729_run0 : Option (Grid 12) := box12112_29_gram729_run0Rows.map Grid.ofRows
private theorem box12112_29_gram729_run0_eq : (box12112_29_gram727_right.bind (run row12112Orientation.signs 9 0x51baa186a8b5b1a5b5635163a63286326532)) = box12112_29_gram729_run0 := by decide +kernel

private theorem box12112_29_gram729_run : box12112_29_gram727_right.bind (run row12112Orientation.signs 9 0x51baa186a8b5b1a5b5635163a63286326532) = box12112_29_gram729_run0 :=
  box12112_29_gram729_run0_eq

def box12112_29_gram729 : Tree 12 := .close 9 0x51baa186a8b5b1a5b5635163a63286326532
private theorem box12112_29_gram729_checked : box12112_29_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram727_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram729_run (by decide +kernel)

def box12112_29_gram727 : Tree 12 := .split 40 0xb132a1325132a2b8a186a8b5a265b832a632b5326532a2b85386a8b5a3b5a365b873b563b263b372b8326532a3b65386b263b3728132b130b2638163b063b37286327283b26351638652653261322130 3 6 (33128308897353) box12112_29_gram728 box12112_29_gram729
private theorem box12112_29_gram727_checked : box12112_29_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram726_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram727_run box12112_29_gram727_left_eq box12112_29_gram727_right_eq box12112_29_gram728_checked box12112_29_gram729_checked

private def box12112_29_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram726_right.bind (run row12112Orientation.signs 4 0xb162865261322130))).map Grid.toRows)
private def box12112_29_gram730_run0 : Option (Grid 12) := box12112_29_gram730_run0Rows.map Grid.ofRows
private theorem box12112_29_gram730_run0_eq : (box12112_29_gram726_right.bind (run row12112Orientation.signs 4 0xb162865261322130)) = box12112_29_gram730_run0 := by decide +kernel

private theorem box12112_29_gram730_run : box12112_29_gram726_right.bind (run row12112Orientation.signs 4 0xb162865261322130) = box12112_29_gram730_run0 :=
  box12112_29_gram730_run0_eq

private def box12112_29_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram730_run0 0 0 3 6 (33128308897353) false).map Grid.toRows)
private def box12112_29_gram730_left : Option (Grid 12) := box12112_29_gram730_leftRows.map Grid.ofRows
private theorem box12112_29_gram730_left_eq : splitChild? row12112Orientation.signs box12112_29_gram730_run0 0 0 3 6 (33128308897353) false = box12112_29_gram730_left := by decide +kernel

private def box12112_29_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram730_run0 0 0 3 6 (33128308897353) true).map Grid.toRows)
private def box12112_29_gram730_right : Option (Grid 12) := box12112_29_gram730_rightRows.map Grid.ofRows
private theorem box12112_29_gram730_right_eq : splitChild? row12112Orientation.signs box12112_29_gram730_run0 0 0 3 6 (33128308897353) true = box12112_29_gram730_right := by decide +kernel

private def box12112_29_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram730_left.bind (run row12112Orientation.signs 7 0x72857563a3657683506365326032))).map Grid.toRows)
private def box12112_29_gram731_run0 : Option (Grid 12) := box12112_29_gram731_run0Rows.map Grid.ofRows
private theorem box12112_29_gram731_run0_eq : (box12112_29_gram730_left.bind (run row12112Orientation.signs 7 0x72857563a3657683506365326032)) = box12112_29_gram731_run0 := by decide +kernel

private theorem box12112_29_gram731_run : box12112_29_gram730_left.bind (run row12112Orientation.signs 7 0x72857563a3657683506365326032) = box12112_29_gram731_run0 :=
  box12112_29_gram731_run0_eq

private def box12112_29_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram731_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram731_left : Option (Grid 12) := box12112_29_gram731_leftRows.map Grid.ofRows
private theorem box12112_29_gram731_left_eq : splitChild? row12112Orientation.signs box12112_29_gram731_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram731_left := by decide +kernel

private def box12112_29_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram731_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram731_right : Option (Grid 12) := box12112_29_gram731_rightRows.map Grid.ofRows
private theorem box12112_29_gram731_right_eq : splitChild? row12112Orientation.signs box12112_29_gram731_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram731_right := by decide +kernel

private def box12112_29_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram731_left.bind (run row12112Orientation.signs 22 0xa285a8b5b873b563b263b372b263b372b263b372b263b372b2638163b063b3728673b2639172763271327283))).map Grid.toRows)
private def box12112_29_gram732_run0 : Option (Grid 12) := box12112_29_gram732_run0Rows.map Grid.ofRows
private theorem box12112_29_gram732_run0_eq : (box12112_29_gram731_left.bind (run row12112Orientation.signs 22 0xa285a8b5b873b563b263b372b263b372b263b372b263b372b2638163b063b3728673b2639172763271327283)) = box12112_29_gram732_run0 := by decide +kernel

private theorem box12112_29_gram732_run : box12112_29_gram731_left.bind (run row12112Orientation.signs 22 0xa285a8b5b873b563b263b372b263b372b263b372b263b372b2638163b063b3728673b2639172763271327283) = box12112_29_gram732_run0 :=
  box12112_29_gram732_run0_eq

private def box12112_29_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram732_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram732_left : Option (Grid 12) := box12112_29_gram732_leftRows.map Grid.ofRows
private theorem box12112_29_gram732_left_eq : splitChild? row12112Orientation.signs box12112_29_gram732_run0 0 0 2 3 (47474407035858) false = box12112_29_gram732_left := by decide +kernel

private def box12112_29_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram732_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram732_right : Option (Grid 12) := box12112_29_gram732_rightRows.map Grid.ofRows
private theorem box12112_29_gram732_right_eq : splitChild? row12112Orientation.signs box12112_29_gram732_run0 0 0 2 3 (47474407035858) true = box12112_29_gram732_right := by decide +kernel

private def box12112_29_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram732_left.bind (run row12112Orientation.signs 32 0xa0525032a2b1a0515321a15051baa0b8a186a8b5b1a5a1949183b873b563b263806353825182b3729362a152a052b832a63286326532b132813261325132b0326032503292712130))).map Grid.toRows)
private def box12112_29_gram733_run0 : Option (Grid 12) := box12112_29_gram733_run0Rows.map Grid.ofRows
private theorem box12112_29_gram733_run0_eq : (box12112_29_gram732_left.bind (run row12112Orientation.signs 32 0xa0525032a2b1a0515321a15051baa0b8a186a8b5b1a5a1949183b873b563b263806353825182b3729362a152a052b832a63286326532b132813261325132b0326032503292712130)) = box12112_29_gram733_run0 := by decide +kernel

private def box12112_29_gram733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram733_run0.bind (run row12112Orientation.signs 4 0xa0525032a2b1a051))).map Grid.toRows)
private def box12112_29_gram733_run32 : Option (Grid 12) := box12112_29_gram733_run32Rows.map Grid.ofRows
private theorem box12112_29_gram733_run32_eq : (box12112_29_gram733_run0.bind (run row12112Orientation.signs 4 0xa0525032a2b1a051)) = box12112_29_gram733_run32 := by decide +kernel

private theorem box12112_29_gram733_run : box12112_29_gram732_left.bind (run row12112Orientation.signs 36 0xa0525032a2b1a0515321a15051baa0b8a186a8b5b1a5a1949183b873b563b263806353825182b3729362a152a052b832a63286326532b132813261325132b0326032503292712130) = box12112_29_gram733_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xa0525032a2b1a0515321a15051baa0b8a186a8b5b1a5a1949183b873b563b263806353825182b3729362a152a052b832a63286326532b132813261325132b0326032503292712130 box12112_29_gram733_run0_eq (box12112_29_gram733_run32_eq)

def box12112_29_gram733 : Tree 12 := .close 36 0xa0525032a2b1a0515321a15051baa0b8a186a8b5b1a5a1949183b873b563b263806353825182b3729362a152a052b832a63286326532b132813261325132b0326032503292712130
private theorem box12112_29_gram733_checked : box12112_29_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram732_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram733_run (by decide +kernel)

private def box12112_29_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram732_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram734_run0 : Option (Grid 12) := box12112_29_gram734_run0Rows.map Grid.ofRows
private theorem box12112_29_gram734_run0_eq : (box12112_29_gram732_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_29_gram734_run0 := by decide +kernel

private theorem box12112_29_gram734_run : box12112_29_gram732_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_29_gram734_run0 :=
  box12112_29_gram734_run0_eq

def box12112_29_gram734 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_29_gram734_checked : box12112_29_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram732_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram734_run (by decide +kernel)

def box12112_29_gram732 : Tree 12 := .split 22 0xa285a8b5b873b563b263b372b263b372b263b372b263b372b2638163b063b3728673b2639172763271327283 2 3 (47474407035858) box12112_29_gram733 box12112_29_gram734
private theorem box12112_29_gram732_checked : box12112_29_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram731_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram732_run box12112_29_gram732_left_eq box12112_29_gram732_right_eq box12112_29_gram733_checked box12112_29_gram734_checked

private def box12112_29_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram731_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372b1725132a150a0b85386a8b5b873b863b563b263b063b372a05265327132513250325386b2767683728380638632))).map Grid.toRows)
private def box12112_29_gram735_run0 : Option (Grid 12) := box12112_29_gram735_run0Rows.map Grid.ofRows
private theorem box12112_29_gram735_run0_eq : (box12112_29_gram731_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372b1725132a150a0b85386a8b5b873b863b563b263b063b372a05265327132513250325386b2767683728380638632)) = box12112_29_gram735_run0 := by decide +kernel

private theorem box12112_29_gram735_run : box12112_29_gram731_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372b1725132a150a0b85386a8b5b873b863b563b263b063b372a05265327132513250325386b2767683728380638632) = box12112_29_gram735_run0 :=
  box12112_29_gram735_run0_eq

def box12112_29_gram735 : Tree 12 := .close 27 0x51bab1a5b563b372b1725132a150a0b85386a8b5b873b863b563b263b063b372a05265327132513250325386b2767683728380638632
private theorem box12112_29_gram735_checked : box12112_29_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram731_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram735_run (by decide +kernel)

def box12112_29_gram731 : Tree 12 := .split 7 0x72857563a3657683506365326032 2 8 (-130578416770590) box12112_29_gram732 box12112_29_gram735
private theorem box12112_29_gram731_checked : box12112_29_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram730_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram731_run box12112_29_gram731_left_eq box12112_29_gram731_right_eq box12112_29_gram732_checked box12112_29_gram735_checked

private def box12112_29_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram730_right.bind (run row12112Orientation.signs 15 0xb2638163b3728673b263b3727632a3b7728372857563b263768365326132))).map Grid.toRows)
private def box12112_29_gram736_run0 : Option (Grid 12) := box12112_29_gram736_run0Rows.map Grid.ofRows
private theorem box12112_29_gram736_run0_eq : (box12112_29_gram730_right.bind (run row12112Orientation.signs 15 0xb2638163b3728673b263b3727632a3b7728372857563b263768365326132)) = box12112_29_gram736_run0 := by decide +kernel

private theorem box12112_29_gram736_run : box12112_29_gram730_right.bind (run row12112Orientation.signs 15 0xb2638163b3728673b263b3727632a3b7728372857563b263768365326132) = box12112_29_gram736_run0 :=
  box12112_29_gram736_run0_eq

private def box12112_29_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram736_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram736_left : Option (Grid 12) := box12112_29_gram736_leftRows.map Grid.ofRows
private theorem box12112_29_gram736_left_eq : splitChild? row12112Orientation.signs box12112_29_gram736_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram736_left := by decide +kernel

private def box12112_29_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram736_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram736_right : Option (Grid 12) := box12112_29_gram736_rightRows.map Grid.ofRows
private theorem box12112_29_gram736_right_eq : splitChild? row12112Orientation.signs box12112_29_gram736_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram736_right := by decide +kernel

private def box12112_29_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram736_left.bind (run row12112Orientation.signs 15 0xa3b6a285a8b5b873b563b372b263b3729172713292867283b263b3728632))).map Grid.toRows)
private def box12112_29_gram737_run0 : Option (Grid 12) := box12112_29_gram737_run0Rows.map Grid.ofRows
private theorem box12112_29_gram737_run0_eq : (box12112_29_gram736_left.bind (run row12112Orientation.signs 15 0xa3b6a285a8b5b873b563b372b263b3729172713292867283b263b3728632)) = box12112_29_gram737_run0 := by decide +kernel

private theorem box12112_29_gram737_run : box12112_29_gram736_left.bind (run row12112Orientation.signs 15 0xa3b6a285a8b5b873b563b372b263b3729172713292867283b263b3728632) = box12112_29_gram737_run0 :=
  box12112_29_gram737_run0_eq

private def box12112_29_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram737_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram737_left : Option (Grid 12) := box12112_29_gram737_leftRows.map Grid.ofRows
private theorem box12112_29_gram737_left_eq : splitChild? row12112Orientation.signs box12112_29_gram737_run0 0 0 2 3 (47474407035858) false = box12112_29_gram737_left := by decide +kernel

private def box12112_29_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram737_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram737_right : Option (Grid 12) := box12112_29_gram737_rightRows.map Grid.ofRows
private theorem box12112_29_gram737_right_eq : splitChild? row12112Orientation.signs box12112_29_gram737_run0 0 0 2 3 (47474407035858) true = box12112_29_gram737_right := by decide +kernel

private def box12112_29_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram737_left.bind (run row12112Orientation.signs 22 0x325151baa186a8b5b1a5a194b873b56353825182b3729162a152b832a63286326532b1328132613251322130))).map Grid.toRows)
private def box12112_29_gram738_run0 : Option (Grid 12) := box12112_29_gram738_run0Rows.map Grid.ofRows
private theorem box12112_29_gram738_run0_eq : (box12112_29_gram737_left.bind (run row12112Orientation.signs 22 0x325151baa186a8b5b1a5a194b873b56353825182b3729162a152b832a63286326532b1328132613251322130)) = box12112_29_gram738_run0 := by decide +kernel

private theorem box12112_29_gram738_run : box12112_29_gram737_left.bind (run row12112Orientation.signs 22 0x325151baa186a8b5b1a5a194b873b56353825182b3729162a152b832a63286326532b1328132613251322130) = box12112_29_gram738_run0 :=
  box12112_29_gram738_run0_eq

def box12112_29_gram738 : Tree 12 := .close 22 0x325151baa186a8b5b1a5a194b873b56353825182b3729162a152b832a63286326532b1328132613251322130
private theorem box12112_29_gram738_checked : box12112_29_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram737_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram738_run (by decide +kernel)

private def box12112_29_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram737_right.bind (run row12112Orientation.signs 31 0xb1a551a4a1949183b563b3729362a1526532b1325132a2b192715461a251b321b1a5a19472839183b563b263538293626532b13281326132513292712130))).map Grid.toRows)
private def box12112_29_gram739_run0 : Option (Grid 12) := box12112_29_gram739_run0Rows.map Grid.ofRows
private theorem box12112_29_gram739_run0_eq : (box12112_29_gram737_right.bind (run row12112Orientation.signs 31 0xb1a551a4a1949183b563b3729362a1526532b1325132a2b192715461a251b321b1a5a19472839183b563b263538293626532b13281326132513292712130)) = box12112_29_gram739_run0 := by decide +kernel

private theorem box12112_29_gram739_run : box12112_29_gram737_right.bind (run row12112Orientation.signs 31 0xb1a551a4a1949183b563b3729362a1526532b1325132a2b192715461a251b321b1a5a19472839183b563b263538293626532b13281326132513292712130) = box12112_29_gram739_run0 :=
  box12112_29_gram739_run0_eq

def box12112_29_gram739 : Tree 12 := .close 31 0xb1a551a4a1949183b563b3729362a1526532b1325132a2b192715461a251b321b1a5a19472839183b563b263538293626532b13281326132513292712130
private theorem box12112_29_gram739_checked : box12112_29_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram737_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram739_run (by decide +kernel)

def box12112_29_gram737 : Tree 12 := .split 15 0xa3b6a285a8b5b873b563b372b263b3729172713292867283b263b3728632 2 3 (47474407035858) box12112_29_gram738 box12112_29_gram739
private theorem box12112_29_gram737_checked : box12112_29_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram736_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram737_run box12112_29_gram737_left_eq box12112_29_gram737_right_eq box12112_29_gram738_checked box12112_29_gram739_checked

private def box12112_29_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram736_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b3726532713251325386a186a8b57283b873b5635382b372b832a63286328132))).map Grid.toRows)
private def box12112_29_gram740_run0 : Option (Grid 12) := box12112_29_gram740_run0Rows.map Grid.ofRows
private theorem box12112_29_gram740_run0_eq : (box12112_29_gram736_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b3726532713251325386a186a8b57283b873b5635382b372b832a63286328132)) = box12112_29_gram740_run0 := by decide +kernel

private theorem box12112_29_gram740_run : box12112_29_gram736_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b3726532713251325386a186a8b57283b873b5635382b372b832a63286328132) = box12112_29_gram740_run0 :=
  box12112_29_gram740_run0_eq

def box12112_29_gram740 : Tree 12 := .close 20 0x21b7b1a5b563b263b3726532713251325386a186a8b57283b873b5635382b372b832a63286328132
private theorem box12112_29_gram740_checked : box12112_29_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram736_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram740_run (by decide +kernel)

def box12112_29_gram736 : Tree 12 := .split 15 0xb2638163b3728673b263b3727632a3b7728372857563b263768365326132 2 8 (-130578416770590) box12112_29_gram737 box12112_29_gram740
private theorem box12112_29_gram736_checked : box12112_29_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram730_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram736_run box12112_29_gram736_left_eq box12112_29_gram736_right_eq box12112_29_gram737_checked box12112_29_gram740_checked

def box12112_29_gram730 : Tree 12 := .split 4 0xb162865261322130 3 6 (33128308897353) box12112_29_gram731 box12112_29_gram736
private theorem box12112_29_gram730_checked : box12112_29_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram726_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram730_run box12112_29_gram730_left_eq box12112_29_gram730_right_eq box12112_29_gram731_checked box12112_29_gram736_checked

def box12112_29_gram726 : Tree 12 := .split 1 0x7285 2 3 (41425312911852) box12112_29_gram727 box12112_29_gram730
theorem box12112_29_gram726_checked : box12112_29_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram698_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram726_run box12112_29_gram726_left_eq box12112_29_gram726_right_eq box12112_29_gram727_checked box12112_29_gram730_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

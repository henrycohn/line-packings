module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08.Bounds

/-! # Gram checks for row 27768 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_8_gram42_run : box27768_8_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_8_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_8_gram0_right

private def box27768_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram0_right 0 0 1 2 (87516924846800) false).map Grid.toRows)
private def box27768_8_gram42_left : Option (Grid 12) := box27768_8_gram42_leftRows.map Grid.ofRows
private theorem box27768_8_gram42_left_eq : splitChild? row27768Orientation.signs box27768_8_gram0_right 0 0 1 2 (87516924846800) false = box27768_8_gram42_left := by decide +kernel

private def box27768_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram0_right 0 0 1 2 (87516924846800) true).map Grid.toRows)
private def box27768_8_gram42_right : Option (Grid 12) := box27768_8_gram42_rightRows.map Grid.ofRows
private theorem box27768_8_gram42_right_eq : splitChild? row27768Orientation.signs box27768_8_gram0_right 0 0 1 2 (87516924846800) true = box27768_8_gram42_right := by decide +kernel

private theorem box27768_8_gram43_run : box27768_8_gram42_left.bind (run row27768Orientation.signs 0 0x0) = box27768_8_gram42_left :=
  run_from_zero row27768Orientation.signs 0 box27768_8_gram42_left

private def box27768_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram42_left 0 0 0 5 (161973164625161) false).map Grid.toRows)
private def box27768_8_gram43_left : Option (Grid 12) := box27768_8_gram43_leftRows.map Grid.ofRows
private theorem box27768_8_gram43_left_eq : splitChild? row27768Orientation.signs box27768_8_gram42_left 0 0 0 5 (161973164625161) false = box27768_8_gram43_left := by decide +kernel

private def box27768_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram42_left 0 0 0 5 (161973164625161) true).map Grid.toRows)
private def box27768_8_gram43_right : Option (Grid 12) := box27768_8_gram43_rightRows.map Grid.ofRows
private theorem box27768_8_gram43_right_eq : splitChild? row27768Orientation.signs box27768_8_gram42_left 0 0 0 5 (161973164625161) true = box27768_8_gram43_right := by decide +kernel

private def box27768_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram43_left.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_8_gram44_run0 : Option (Grid 12) := box27768_8_gram44_run0Rows.map Grid.ofRows
private theorem box27768_8_gram44_run0_eq : (box27768_8_gram43_left.bind (run row27768Orientation.signs 1 0x4051)) = box27768_8_gram44_run0 := by decide +kernel

private theorem box27768_8_gram44_run : box27768_8_gram43_left.bind (run row27768Orientation.signs 1 0x4051) = box27768_8_gram44_run0 :=
  box27768_8_gram44_run0_eq

private def box27768_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram44_run0 0 0 1 2 (54873979622446) false).map Grid.toRows)
private def box27768_8_gram44_left : Option (Grid 12) := box27768_8_gram44_leftRows.map Grid.ofRows
private theorem box27768_8_gram44_left_eq : splitChild? row27768Orientation.signs box27768_8_gram44_run0 0 0 1 2 (54873979622446) false = box27768_8_gram44_left := by decide +kernel

private def box27768_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram44_run0 0 0 1 2 (54873979622446) true).map Grid.toRows)
private def box27768_8_gram44_right : Option (Grid 12) := box27768_8_gram44_rightRows.map Grid.ofRows
private theorem box27768_8_gram44_right_eq : splitChild? row27768Orientation.signs box27768_8_gram44_run0 0 0 1 2 (54873979622446) true = box27768_8_gram44_right := by decide +kernel

private def box27768_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram44_left.bind (run row27768Orientation.signs 3 0x82a182a7a271))).map Grid.toRows)
private def box27768_8_gram45_run0 : Option (Grid 12) := box27768_8_gram45_run0Rows.map Grid.ofRows
private theorem box27768_8_gram45_run0_eq : (box27768_8_gram44_left.bind (run row27768Orientation.signs 3 0x82a182a7a271)) = box27768_8_gram45_run0 := by decide +kernel

private theorem box27768_8_gram45_run : box27768_8_gram44_left.bind (run row27768Orientation.signs 3 0x82a182a7a271) = box27768_8_gram45_run0 :=
  box27768_8_gram45_run0_eq

private def box27768_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram45_run0 0 0 0 5 (139403343787288) false).map Grid.toRows)
private def box27768_8_gram45_left : Option (Grid 12) := box27768_8_gram45_leftRows.map Grid.ofRows
private theorem box27768_8_gram45_left_eq : splitChild? row27768Orientation.signs box27768_8_gram45_run0 0 0 0 5 (139403343787288) false = box27768_8_gram45_left := by decide +kernel

private def box27768_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram45_run0 0 0 0 5 (139403343787288) true).map Grid.toRows)
private def box27768_8_gram45_right : Option (Grid 12) := box27768_8_gram45_rightRows.map Grid.ofRows
private theorem box27768_8_gram45_right_eq : splitChild? row27768Orientation.signs box27768_8_gram45_run0 0 0 0 5 (139403343787288) true = box27768_8_gram45_right := by decide +kernel

private def box27768_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram45_left.bind (run row27768Orientation.signs 14 0x95404390905395408493a083905373a24051a3214350325053105210))).map Grid.toRows)
private def box27768_8_gram46_run0 : Option (Grid 12) := box27768_8_gram46_run0Rows.map Grid.ofRows
private theorem box27768_8_gram46_run0_eq : (box27768_8_gram45_left.bind (run row27768Orientation.signs 14 0x95404390905395408493a083905373a24051a3214350325053105210)) = box27768_8_gram46_run0 := by decide +kernel

private theorem box27768_8_gram46_run : box27768_8_gram45_left.bind (run row27768Orientation.signs 14 0x95404390905395408493a083905373a24051a3214350325053105210) = box27768_8_gram46_run0 :=
  box27768_8_gram46_run0_eq

private def box27768_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram46_run0 0 0 1 2 (38552507010269) false).map Grid.toRows)
private def box27768_8_gram46_left : Option (Grid 12) := box27768_8_gram46_leftRows.map Grid.ofRows
private theorem box27768_8_gram46_left_eq : splitChild? row27768Orientation.signs box27768_8_gram46_run0 0 0 1 2 (38552507010269) false = box27768_8_gram46_left := by decide +kernel

private def box27768_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram46_run0 0 0 1 2 (38552507010269) true).map Grid.toRows)
private def box27768_8_gram46_right : Option (Grid 12) := box27768_8_gram46_rightRows.map Grid.ofRows
private theorem box27768_8_gram46_right_eq : splitChild? row27768Orientation.signs box27768_8_gram46_run0 0 0 1 2 (38552507010269) true = box27768_8_gram46_right := by decide +kernel

private def box27768_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram46_left.bind (run row27768Orientation.signs 32 0xb084b06484b0b490b098985385a284726072b06287a1a2718021984082b6b2857184708485a281a2a1828472a28187218490864082b684a5b285b59385a298a08490a980a4808640b3a882b6a95287a1a0818621a321a02180218490b2648593a98392536472605298328432813282a1a2714251802192506120821052103210))).map Grid.toRows)
private def box27768_8_gram47_run0 : Option (Grid 12) := box27768_8_gram47_run0Rows.map Grid.ofRows
private theorem box27768_8_gram47_run0_eq : (box27768_8_gram46_left.bind (run row27768Orientation.signs 32 0xb084b06484b0b490b098985385a284726072b06287a1a2718021984082b6b2857184708485a281a2a1828472a28187218490864082b684a5b285b59385a298a08490a980a4808640b3a882b6a95287a1a0818621a321a02180218490b2648593a98392536472605298328432813282a1a2714251802192506120821052103210)) = box27768_8_gram47_run0 := by decide +kernel

private def box27768_8_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram47_run0.bind (run row27768Orientation.signs 32 0xb084b06484b0b490b098985385a284726072b06287a1a2718021984082b6b2857184708485a281a2a1828472a28187218490864082b684a5b285b59385a298a0))).map Grid.toRows)
private def box27768_8_gram47_run32 : Option (Grid 12) := box27768_8_gram47_run32Rows.map Grid.ofRows
private theorem box27768_8_gram47_run32_eq : (box27768_8_gram47_run0.bind (run row27768Orientation.signs 32 0xb084b06484b0b490b098985385a284726072b06287a1a2718021984082b6b2857184708485a281a2a1828472a28187218490864082b684a5b285b59385a298a0)) = box27768_8_gram47_run32 := by decide +kernel

private theorem box27768_8_gram47_run : box27768_8_gram46_left.bind (run row27768Orientation.signs 64 0xb084b06484b0b490b098985385a284726072b06287a1a2718021984082b6b2857184708485a281a2a1828472a28187218490864082b684a5b285b59385a298a08490a980a4808640b3a882b6a95287a1a0818621a321a02180218490b2648593a98392536472605298328432813282a1a2714251802192506120821052103210) = box27768_8_gram47_run32 :=
  run_from_eq row27768Orientation.signs 32 32 0xb084b06484b0b490b098985385a284726072b06287a1a2718021984082b6b2857184708485a281a2a1828472a28187218490864082b684a5b285b59385a298a08490a980a4808640b3a882b6a95287a1a0818621a321a02180218490b2648593a98392536472605298328432813282a1a2714251802192506120821052103210 box27768_8_gram47_run0_eq (box27768_8_gram47_run32_eq)

def box27768_8_gram47 : Tree 12 := .close 64 0xb084b06484b0b490b098985385a284726072b06287a1a2718021984082b6b2857184708485a281a2a1828472a28187218490864082b684a5b285b59385a298a08490a980a4808640b3a882b6a95287a1a0818621a321a02180218490b2648593a98392536472605298328432813282a1a2714251802192506120821052103210
private theorem box27768_8_gram47_checked : box27768_8_gram47.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram47_run (by decide +kernel)

private def box27768_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram46_right.bind (run row27768Orientation.signs 9 0xb26486726372764282a1a271425173213210))).map Grid.toRows)
private def box27768_8_gram48_run0 : Option (Grid 12) := box27768_8_gram48_run0Rows.map Grid.ofRows
private theorem box27768_8_gram48_run0_eq : (box27768_8_gram46_right.bind (run row27768Orientation.signs 9 0xb26486726372764282a1a271425173213210)) = box27768_8_gram48_run0 := by decide +kernel

private theorem box27768_8_gram48_run : box27768_8_gram46_right.bind (run row27768Orientation.signs 9 0xb26486726372764282a1a271425173213210) = box27768_8_gram48_run0 :=
  box27768_8_gram48_run0_eq

private def box27768_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram48_run0 0 0 0 5 (128118433368351) false).map Grid.toRows)
private def box27768_8_gram48_left : Option (Grid 12) := box27768_8_gram48_leftRows.map Grid.ofRows
private theorem box27768_8_gram48_left_eq : splitChild? row27768Orientation.signs box27768_8_gram48_run0 0 0 0 5 (128118433368351) false = box27768_8_gram48_left := by decide +kernel

private def box27768_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram48_run0 0 0 0 5 (128118433368351) true).map Grid.toRows)
private def box27768_8_gram48_right : Option (Grid 12) := box27768_8_gram48_rightRows.map Grid.ofRows
private theorem box27768_8_gram48_right_eq : splitChild? row27768Orientation.signs box27768_8_gram48_run0 0 0 0 5 (128118433368351) true = box27768_8_gram48_right := by decide +kernel

private def box27768_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram48_left.bind (run row27768Orientation.signs 5 0x9150b264425153105210))).map Grid.toRows)
private def box27768_8_gram49_run0 : Option (Grid 12) := box27768_8_gram49_run0Rows.map Grid.ofRows
private theorem box27768_8_gram49_run0_eq : (box27768_8_gram48_left.bind (run row27768Orientation.signs 5 0x9150b264425153105210)) = box27768_8_gram49_run0 := by decide +kernel

private theorem box27768_8_gram49_run : box27768_8_gram48_left.bind (run row27768Orientation.signs 5 0x9150b264425153105210) = box27768_8_gram49_run0 :=
  box27768_8_gram49_run0_eq

private def box27768_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram49_run0 0 0 1 2 (46713243316357) false).map Grid.toRows)
private def box27768_8_gram49_left : Option (Grid 12) := box27768_8_gram49_leftRows.map Grid.ofRows
private theorem box27768_8_gram49_left_eq : splitChild? row27768Orientation.signs box27768_8_gram49_run0 0 0 1 2 (46713243316357) false = box27768_8_gram49_left := by decide +kernel

private def box27768_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram49_run0 0 0 1 2 (46713243316357) true).map Grid.toRows)
private def box27768_8_gram49_right : Option (Grid 12) := box27768_8_gram49_rightRows.map Grid.ofRows
private theorem box27768_8_gram49_right_eq : splitChild? row27768Orientation.signs box27768_8_gram49_run0 0 0 1 2 (46713243316357) true = box27768_8_gram49_right := by decide +kernel

private def box27768_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram49_left.bind (run row27768Orientation.signs 32 0xb162b132b281b3a882b686a5ba65b5938593b193b362b162983282a1b281a2718271a621a3216321b3a87154b162635261527532a2717521a3219250821052103210))).map Grid.toRows)
private def box27768_8_gram50_run0 : Option (Grid 12) := box27768_8_gram50_run0Rows.map Grid.ofRows
private theorem box27768_8_gram50_run0_eq : (box27768_8_gram49_left.bind (run row27768Orientation.signs 32 0xb162b132b281b3a882b686a5ba65b5938593b193b362b162983282a1b281a2718271a621a3216321b3a87154b162635261527532a2717521a3219250821052103210)) = box27768_8_gram50_run0 := by decide +kernel

private def box27768_8_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram50_run0.bind (run row27768Orientation.signs 1 0xb162))).map Grid.toRows)
private def box27768_8_gram50_run32 : Option (Grid 12) := box27768_8_gram50_run32Rows.map Grid.ofRows
private theorem box27768_8_gram50_run32_eq : (box27768_8_gram50_run0.bind (run row27768Orientation.signs 1 0xb162)) = box27768_8_gram50_run32 := by decide +kernel

private theorem box27768_8_gram50_run : box27768_8_gram49_left.bind (run row27768Orientation.signs 33 0xb162b132b281b3a882b686a5ba65b5938593b193b362b162983282a1b281a2718271a621a3216321b3a87154b162635261527532a2717521a3219250821052103210) = box27768_8_gram50_run32 :=
  run_from_eq row27768Orientation.signs 32 1 0xb162b132b281b3a882b686a5ba65b5938593b193b362b162983282a1b281a2718271a621a3216321b3a87154b162635261527532a2717521a3219250821052103210 box27768_8_gram50_run0_eq (box27768_8_gram50_run32_eq)

def box27768_8_gram50 : Tree 12 := .close 33 0xb162b132b281b3a882b686a5ba65b5938593b193b362b162983282a1b281a2718271a621a3216321b3a87154b162635261527532a2717521a3219250821052103210
private theorem box27768_8_gram50_checked : box27768_8_gram50.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram50_run (by decide +kernel)

private def box27768_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram49_right.bind (run row27768Orientation.signs 21 0x63b996b8b39898b6983282a18671a2717621965096407154925390536352615260527532732152103210))).map Grid.toRows)
private def box27768_8_gram51_run0 : Option (Grid 12) := box27768_8_gram51_run0Rows.map Grid.ofRows
private theorem box27768_8_gram51_run0_eq : (box27768_8_gram49_right.bind (run row27768Orientation.signs 21 0x63b996b8b39898b6983282a18671a2717621965096407154925390536352615260527532732152103210)) = box27768_8_gram51_run0 := by decide +kernel

private theorem box27768_8_gram51_run : box27768_8_gram49_right.bind (run row27768Orientation.signs 21 0x63b996b8b39898b6983282a18671a2717621965096407154925390536352615260527532732152103210) = box27768_8_gram51_run0 :=
  box27768_8_gram51_run0_eq

def box27768_8_gram51 : Tree 12 := .close 21 0x63b996b8b39898b6983282a18671a2717621965096407154925390536352615260527532732152103210
private theorem box27768_8_gram51_checked : box27768_8_gram51.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram51_run (by decide +kernel)

def box27768_8_gram49 : Tree 12 := .split 5 0x9150b264425153105210 1 2 (46713243316357) box27768_8_gram50 box27768_8_gram51
private theorem box27768_8_gram49_checked : box27768_8_gram49.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram49_run box27768_8_gram49_left_eq box27768_8_gram49_right_eq box27768_8_gram50_checked box27768_8_gram51_checked

private def box27768_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram48_right.bind (run row27768Orientation.signs 26 0x98b6862196509640954082b6915490538621954082b690538621954082b690538621954090539143615260524051954053105210))).map Grid.toRows)
private def box27768_8_gram52_run0 : Option (Grid 12) := box27768_8_gram52_run0Rows.map Grid.ofRows
private theorem box27768_8_gram52_run0_eq : (box27768_8_gram48_right.bind (run row27768Orientation.signs 26 0x98b6862196509640954082b6915490538621954082b690538621954082b690538621954090539143615260524051954053105210)) = box27768_8_gram52_run0 := by decide +kernel

private theorem box27768_8_gram52_run : box27768_8_gram48_right.bind (run row27768Orientation.signs 26 0x98b6862196509640954082b6915490538621954082b690538621954082b690538621954090539143615260524051954053105210) = box27768_8_gram52_run0 :=
  box27768_8_gram52_run0_eq

private def box27768_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram52_run0 0 0 1 2 (46713243316357) false).map Grid.toRows)
private def box27768_8_gram52_left : Option (Grid 12) := box27768_8_gram52_leftRows.map Grid.ofRows
private theorem box27768_8_gram52_left_eq : splitChild? row27768Orientation.signs box27768_8_gram52_run0 0 0 1 2 (46713243316357) false = box27768_8_gram52_left := by decide +kernel

private def box27768_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram52_run0 0 0 1 2 (46713243316357) true).map Grid.toRows)
private def box27768_8_gram52_right : Option (Grid 12) := box27768_8_gram52_rightRows.map Grid.ofRows
private theorem box27768_8_gram52_right_eq : splitChild? row27768Orientation.signs box27768_8_gram52_run0 0 0 1 2 (46713243316357) true = box27768_8_gram52_right := by decide +kernel

private def box27768_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram52_left.bind (run row27768Orientation.signs 21 0xa281a271826186b996b898b686a571548593819361529832753282a1a2719231a6217521732152103210))).map Grid.toRows)
private def box27768_8_gram53_run0 : Option (Grid 12) := box27768_8_gram53_run0Rows.map Grid.ofRows
private theorem box27768_8_gram53_run0_eq : (box27768_8_gram52_left.bind (run row27768Orientation.signs 21 0xa281a271826186b996b898b686a571548593819361529832753282a1a2719231a6217521732152103210)) = box27768_8_gram53_run0 := by decide +kernel

private theorem box27768_8_gram53_run : box27768_8_gram52_left.bind (run row27768Orientation.signs 21 0xa281a271826186b996b898b686a571548593819361529832753282a1a2719231a6217521732152103210) = box27768_8_gram53_run0 :=
  box27768_8_gram53_run0_eq

def box27768_8_gram53 : Tree 12 := .close 21 0xa281a271826186b996b898b686a571548593819361529832753282a1a2719231a6217521732152103210
private theorem box27768_8_gram53_checked : box27768_8_gram53.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram53_run (by decide +kernel)

private def box27768_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram52_right.bind (run row27768Orientation.signs 15 0x862186b996b898b686a58593a65396526352615298329231a32152103210))).map Grid.toRows)
private def box27768_8_gram54_run0 : Option (Grid 12) := box27768_8_gram54_run0Rows.map Grid.ofRows
private theorem box27768_8_gram54_run0_eq : (box27768_8_gram52_right.bind (run row27768Orientation.signs 15 0x862186b996b898b686a58593a65396526352615298329231a32152103210)) = box27768_8_gram54_run0 := by decide +kernel

private theorem box27768_8_gram54_run : box27768_8_gram52_right.bind (run row27768Orientation.signs 15 0x862186b996b898b686a58593a65396526352615298329231a32152103210) = box27768_8_gram54_run0 :=
  box27768_8_gram54_run0_eq

def box27768_8_gram54 : Tree 12 := .close 15 0x862186b996b898b686a58593a65396526352615298329231a32152103210
private theorem box27768_8_gram54_checked : box27768_8_gram54.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram54_run (by decide +kernel)

def box27768_8_gram52 : Tree 12 := .split 26 0x98b6862196509640954082b6915490538621954082b690538621954082b690538621954090539143615260524051954053105210 1 2 (46713243316357) box27768_8_gram53 box27768_8_gram54
private theorem box27768_8_gram52_checked : box27768_8_gram52.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram52_run box27768_8_gram52_left_eq box27768_8_gram52_right_eq box27768_8_gram53_checked box27768_8_gram54_checked

def box27768_8_gram48 : Tree 12 := .split 9 0xb26486726372764282a1a271425173213210 0 5 (128118433368351) box27768_8_gram49 box27768_8_gram52
private theorem box27768_8_gram48_checked : box27768_8_gram48.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram48_run box27768_8_gram48_left_eq box27768_8_gram48_right_eq box27768_8_gram49_checked box27768_8_gram52_checked

def box27768_8_gram46 : Tree 12 := .split 14 0x95404390905395408493a083905373a24051a3214350325053105210 1 2 (38552507010269) box27768_8_gram47 box27768_8_gram48
private theorem box27768_8_gram46_checked : box27768_8_gram46.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram46_run box27768_8_gram46_left_eq box27768_8_gram46_right_eq box27768_8_gram47_checked box27768_8_gram48_checked

private def box27768_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram45_right.bind (run row27768Orientation.signs 32 0x5094905340515341403143909540431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109053534140314390954090434390431090534051435095405310))).map Grid.toRows)
private def box27768_8_gram55_run0 : Option (Grid 12) := box27768_8_gram55_run0Rows.map Grid.ofRows
private theorem box27768_8_gram55_run0_eq : (box27768_8_gram45_right.bind (run row27768Orientation.signs 32 0x5094905340515341403143909540431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109053534140314390954090434390431090534051435095405310)) = box27768_8_gram55_run0 := by decide +kernel

private def box27768_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram55_run0.bind (run row27768Orientation.signs 32 0x50949053405153414031439095404310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540431050949053))).map Grid.toRows)
private def box27768_8_gram55_run32 : Option (Grid 12) := box27768_8_gram55_run32Rows.map Grid.ofRows
private theorem box27768_8_gram55_run32_eq : (box27768_8_gram55_run0.bind (run row27768Orientation.signs 32 0x50949053405153414031439095404310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540431050949053)) = box27768_8_gram55_run32 := by decide +kernel

private def box27768_8_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram55_run32.bind (run row27768Orientation.signs 18 0x509490534051534140314390954043105094905340515341403143909540531043105094))).map Grid.toRows)
private def box27768_8_gram55_run64 : Option (Grid 12) := box27768_8_gram55_run64Rows.map Grid.ofRows
private theorem box27768_8_gram55_run64_eq : (box27768_8_gram55_run32.bind (run row27768Orientation.signs 18 0x509490534051534140314390954043105094905340515341403143909540531043105094)) = box27768_8_gram55_run64 := by decide +kernel

private theorem box27768_8_gram55_run : box27768_8_gram45_right.bind (run row27768Orientation.signs 82 0x5094905340515341403143909540431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109053534140314390954090434390431090534051435095405310) = box27768_8_gram55_run64 :=
  run_from_eq row27768Orientation.signs 32 50 0x5094905340515341403143909540431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109053534140314390954090434390431090534051435095405310 box27768_8_gram55_run0_eq (run_from_eq row27768Orientation.signs 32 18 0x50949053405153414031439095404310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540431050949053 box27768_8_gram55_run32_eq (box27768_8_gram55_run64_eq))

private def box27768_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram55_run64 0 0 1 2 (38552507010269) false).map Grid.toRows)
private def box27768_8_gram55_left : Option (Grid 12) := box27768_8_gram55_leftRows.map Grid.ofRows
private theorem box27768_8_gram55_left_eq : splitChild? row27768Orientation.signs box27768_8_gram55_run64 0 0 1 2 (38552507010269) false = box27768_8_gram55_left := by decide +kernel

private def box27768_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram55_run64 0 0 1 2 (38552507010269) true).map Grid.toRows)
private def box27768_8_gram55_right : Option (Grid 12) := box27768_8_gram55_rightRows.map Grid.ofRows
private theorem box27768_8_gram55_right_eq : splitChild? row27768Orientation.signs box27768_8_gram55_run64 0 0 1 2 (38552507010269) true = box27768_8_gram55_right := by decide +kernel

private def box27768_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram55_left.bind (run row27768Orientation.signs 13 0x5031539095404095509390539051405153415390439095404310))).map Grid.toRows)
private def box27768_8_gram56_run0 : Option (Grid 12) := box27768_8_gram56_run0Rows.map Grid.ofRows
private theorem box27768_8_gram56_run0_eq : (box27768_8_gram55_left.bind (run row27768Orientation.signs 13 0x5031539095404095509390539051405153415390439095404310)) = box27768_8_gram56_run0 := by decide +kernel

private theorem box27768_8_gram56_run : box27768_8_gram55_left.bind (run row27768Orientation.signs 13 0x5031539095404095509390539051405153415390439095404310) = box27768_8_gram56_run0 :=
  box27768_8_gram56_run0_eq

def box27768_8_gram56 : Tree 12 := .close 13 0x5031539095404095509390539051405153415390439095404310
private theorem box27768_8_gram56_checked : box27768_8_gram56.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram55_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram56_run (by decide +kernel)

private def box27768_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram55_right.bind (run row27768Orientation.signs 13 0x5031539095404095509390539051405153415390439095404310))).map Grid.toRows)
private def box27768_8_gram57_run0 : Option (Grid 12) := box27768_8_gram57_run0Rows.map Grid.ofRows
private theorem box27768_8_gram57_run0_eq : (box27768_8_gram55_right.bind (run row27768Orientation.signs 13 0x5031539095404095509390539051405153415390439095404310)) = box27768_8_gram57_run0 := by decide +kernel

private theorem box27768_8_gram57_run : box27768_8_gram55_right.bind (run row27768Orientation.signs 13 0x5031539095404095509390539051405153415390439095404310) = box27768_8_gram57_run0 :=
  box27768_8_gram57_run0_eq

def box27768_8_gram57 : Tree 12 := .close 13 0x5031539095404095509390539051405153415390439095404310
private theorem box27768_8_gram57_checked : box27768_8_gram57.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram55_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram57_run (by decide +kernel)

def box27768_8_gram55 : Tree 12 := .split 82 0x5094905340515341403143909540431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109053534140314390954090434390431090534051435095405310 1 2 (38552507010269) box27768_8_gram56 box27768_8_gram57
private theorem box27768_8_gram55_checked : box27768_8_gram55.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram55_run box27768_8_gram55_left_eq box27768_8_gram55_right_eq box27768_8_gram56_checked box27768_8_gram57_checked

def box27768_8_gram45 : Tree 12 := .split 3 0x82a182a7a271 0 5 (139403343787288) box27768_8_gram46 box27768_8_gram55
private theorem box27768_8_gram45_checked : box27768_8_gram45.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram45_run box27768_8_gram45_left_eq box27768_8_gram45_right_eq box27768_8_gram46_checked box27768_8_gram55_checked

private def box27768_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram44_right.bind (run row27768Orientation.signs 12 0xa4757532732173a2a32182a7764252a1a271a25152103210))).map Grid.toRows)
private def box27768_8_gram58_run0 : Option (Grid 12) := box27768_8_gram58_run0Rows.map Grid.ofRows
private theorem box27768_8_gram58_run0_eq : (box27768_8_gram44_right.bind (run row27768Orientation.signs 12 0xa4757532732173a2a32182a7764252a1a271a25152103210)) = box27768_8_gram58_run0 := by decide +kernel

private theorem box27768_8_gram58_run : box27768_8_gram44_right.bind (run row27768Orientation.signs 12 0xa4757532732173a2a32182a7764252a1a271a25152103210) = box27768_8_gram58_run0 :=
  box27768_8_gram58_run0_eq

private def box27768_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram58_run0 0 0 0 5 (139403343787288) false).map Grid.toRows)
private def box27768_8_gram58_left : Option (Grid 12) := box27768_8_gram58_leftRows.map Grid.ofRows
private theorem box27768_8_gram58_left_eq : splitChild? row27768Orientation.signs box27768_8_gram58_run0 0 0 0 5 (139403343787288) false = box27768_8_gram58_left := by decide +kernel

private def box27768_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram58_run0 0 0 0 5 (139403343787288) true).map Grid.toRows)
private def box27768_8_gram58_right : Option (Grid 12) := box27768_8_gram58_rightRows.map Grid.ofRows
private theorem box27768_8_gram58_right_eq : splitChild? row27768Orientation.signs box27768_8_gram58_run0 0 0 0 5 (139403343787288) true = box27768_8_gram58_right := by decide +kernel

private def box27768_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram58_left.bind (run row27768Orientation.signs 6 0x905395409053405191505310))).map Grid.toRows)
private def box27768_8_gram59_run0 : Option (Grid 12) := box27768_8_gram59_run0Rows.map Grid.ofRows
private theorem box27768_8_gram59_run0_eq : (box27768_8_gram58_left.bind (run row27768Orientation.signs 6 0x905395409053405191505310)) = box27768_8_gram59_run0 := by decide +kernel

private theorem box27768_8_gram59_run : box27768_8_gram58_left.bind (run row27768Orientation.signs 6 0x905395409053405191505310) = box27768_8_gram59_run0 :=
  box27768_8_gram59_run0_eq

private def box27768_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram59_run0 0 0 1 2 (71195452234623) false).map Grid.toRows)
private def box27768_8_gram59_left : Option (Grid 12) := box27768_8_gram59_leftRows.map Grid.ofRows
private theorem box27768_8_gram59_left_eq : splitChild? row27768Orientation.signs box27768_8_gram59_run0 0 0 1 2 (71195452234623) false = box27768_8_gram59_left := by decide +kernel

private def box27768_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram59_run0 0 0 1 2 (71195452234623) true).map Grid.toRows)
private def box27768_8_gram59_right : Option (Grid 12) := box27768_8_gram59_rightRows.map Grid.ofRows
private theorem box27768_8_gram59_right_eq : splitChild? row27768Orientation.signs box27768_8_gram59_run0 0 0 1 2 (71195452234623) true = box27768_8_gram59_right := by decide +kernel

private def box27768_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram59_left.bind (run row27768Orientation.signs 5 0x605282a1a27152103210))).map Grid.toRows)
private def box27768_8_gram60_run0 : Option (Grid 12) := box27768_8_gram60_run0Rows.map Grid.ofRows
private theorem box27768_8_gram60_run0_eq : (box27768_8_gram59_left.bind (run row27768Orientation.signs 5 0x605282a1a27152103210)) = box27768_8_gram60_run0 := by decide +kernel

private theorem box27768_8_gram60_run : box27768_8_gram59_left.bind (run row27768Orientation.signs 5 0x605282a1a27152103210) = box27768_8_gram60_run0 :=
  box27768_8_gram60_run0_eq

private def box27768_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram60_run0 0 0 0 5 (128118433368351) false).map Grid.toRows)
private def box27768_8_gram60_left : Option (Grid 12) := box27768_8_gram60_leftRows.map Grid.ofRows
private theorem box27768_8_gram60_left_eq : splitChild? row27768Orientation.signs box27768_8_gram60_run0 0 0 0 5 (128118433368351) false = box27768_8_gram60_left := by decide +kernel

private def box27768_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram60_run0 0 0 0 5 (128118433368351) true).map Grid.toRows)
private def box27768_8_gram60_right : Option (Grid 12) := box27768_8_gram60_rightRows.map Grid.ofRows
private theorem box27768_8_gram60_right_eq : splitChild? row27768Orientation.signs box27768_8_gram60_run0 0 0 0 5 (128118433368351) true = box27768_8_gram60_right := by decide +kernel

private def box27768_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram60_left.bind (run row27768Orientation.signs 20 0x826186b996b8618798b686b996b898b6983286719231762196509640905361526052954053105210))).map Grid.toRows)
private def box27768_8_gram61_run0 : Option (Grid 12) := box27768_8_gram61_run0Rows.map Grid.ofRows
private theorem box27768_8_gram61_run0_eq : (box27768_8_gram60_left.bind (run row27768Orientation.signs 20 0x826186b996b8618798b686b996b898b6983286719231762196509640905361526052954053105210)) = box27768_8_gram61_run0 := by decide +kernel

private theorem box27768_8_gram61_run : box27768_8_gram60_left.bind (run row27768Orientation.signs 20 0x826186b996b8618798b686b996b898b6983286719231762196509640905361526052954053105210) = box27768_8_gram61_run0 :=
  box27768_8_gram61_run0_eq

def box27768_8_gram61 : Tree 12 := .close 20 0x826186b996b8618798b686b996b898b6983286719231762196509640905361526052954053105210
private theorem box27768_8_gram61_checked : box27768_8_gram61.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram61_run (by decide +kernel)

private def box27768_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram60_right.bind (run row27768Orientation.signs 21 0x826186b996b898b698328671923176219650915096409540905361526052405160216150954053105210))).map Grid.toRows)
private def box27768_8_gram62_run0 : Option (Grid 12) := box27768_8_gram62_run0Rows.map Grid.ofRows
private theorem box27768_8_gram62_run0_eq : (box27768_8_gram60_right.bind (run row27768Orientation.signs 21 0x826186b996b898b698328671923176219650915096409540905361526052405160216150954053105210)) = box27768_8_gram62_run0 := by decide +kernel

private theorem box27768_8_gram62_run : box27768_8_gram60_right.bind (run row27768Orientation.signs 21 0x826186b996b898b698328671923176219650915096409540905361526052405160216150954053105210) = box27768_8_gram62_run0 :=
  box27768_8_gram62_run0_eq

def box27768_8_gram62 : Tree 12 := .close 21 0x826186b996b898b698328671923176219650915096409540905361526052405160216150954053105210
private theorem box27768_8_gram62_checked : box27768_8_gram62.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram60_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram62_run (by decide +kernel)

def box27768_8_gram60 : Tree 12 := .split 5 0x605282a1a27152103210 0 5 (128118433368351) box27768_8_gram61 box27768_8_gram62
private theorem box27768_8_gram60_checked : box27768_8_gram60.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram59_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram60_run box27768_8_gram60_left_eq box27768_8_gram60_right_eq box27768_8_gram61_checked box27768_8_gram62_checked

private def box27768_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram59_right.bind (run row27768Orientation.signs 32 0xa974715498327532803287a175a18271732198b684a5715475a1867171548273753287a175a185717621732196407154753287a175a17321a02160217154a054a45261526052753252a1a2519231a02152103210))).map Grid.toRows)
private def box27768_8_gram63_run0 : Option (Grid 12) := box27768_8_gram63_run0Rows.map Grid.ofRows
private theorem box27768_8_gram63_run0_eq : (box27768_8_gram59_right.bind (run row27768Orientation.signs 32 0xa974715498327532803287a175a18271732198b684a5715475a1867171548273753287a175a185717621732196407154753287a175a17321a02160217154a054a45261526052753252a1a2519231a02152103210)) = box27768_8_gram63_run0 := by decide +kernel

private def box27768_8_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram63_run0.bind (run row27768Orientation.signs 10 0xa974715498327532803287a175a18271732198b6))).map Grid.toRows)
private def box27768_8_gram63_run32 : Option (Grid 12) := box27768_8_gram63_run32Rows.map Grid.ofRows
private theorem box27768_8_gram63_run32_eq : (box27768_8_gram63_run0.bind (run row27768Orientation.signs 10 0xa974715498327532803287a175a18271732198b6)) = box27768_8_gram63_run32 := by decide +kernel

private theorem box27768_8_gram63_run : box27768_8_gram59_right.bind (run row27768Orientation.signs 42 0xa974715498327532803287a175a18271732198b684a5715475a1867171548273753287a175a185717621732196407154753287a175a17321a02160217154a054a45261526052753252a1a2519231a02152103210) = box27768_8_gram63_run32 :=
  run_from_eq row27768Orientation.signs 32 10 0xa974715498327532803287a175a18271732198b684a5715475a1867171548273753287a175a185717621732196407154753287a175a17321a02160217154a054a45261526052753252a1a2519231a02152103210 box27768_8_gram63_run0_eq (box27768_8_gram63_run32_eq)

private def box27768_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram63_run32 0 0 0 5 (128118433368351) false).map Grid.toRows)
private def box27768_8_gram63_left : Option (Grid 12) := box27768_8_gram63_leftRows.map Grid.ofRows
private theorem box27768_8_gram63_left_eq : splitChild? row27768Orientation.signs box27768_8_gram63_run32 0 0 0 5 (128118433368351) false = box27768_8_gram63_left := by decide +kernel

private def box27768_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram63_run32 0 0 0 5 (128118433368351) true).map Grid.toRows)
private def box27768_8_gram63_right : Option (Grid 12) := box27768_8_gram63_rightRows.map Grid.ofRows
private theorem box27768_8_gram63_right_eq : splitChild? row27768Orientation.signs box27768_8_gram63_run32 0 0 0 5 (128118433368351) true = box27768_8_gram63_right := by decide +kernel

private def box27768_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram63_left.bind (run row27768Orientation.signs 17 0x1053536263b996b863b8b39898b68671762196509640905361526052405153105210))).map Grid.toRows)
private def box27768_8_gram64_run0 : Option (Grid 12) := box27768_8_gram64_run0Rows.map Grid.ofRows
private theorem box27768_8_gram64_run0_eq : (box27768_8_gram63_left.bind (run row27768Orientation.signs 17 0x1053536263b996b863b8b39898b68671762196509640905361526052405153105210)) = box27768_8_gram64_run0 := by decide +kernel

private theorem box27768_8_gram64_run : box27768_8_gram63_left.bind (run row27768Orientation.signs 17 0x1053536263b996b863b8b39898b68671762196509640905361526052405153105210) = box27768_8_gram64_run0 :=
  box27768_8_gram64_run0_eq

def box27768_8_gram64 : Tree 12 := .close 17 0x1053536263b996b863b8b39898b68671762196509640905361526052405153105210
private theorem box27768_8_gram64_checked : box27768_8_gram64.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram63_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram64_run (by decide +kernel)

private def box27768_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram63_right.bind (run row27768Orientation.signs 32 0x90a8a09898b698a5a095a9748064a954975485939053804360529832753282a152a186718461a25176217321602184a0849043904350a9409640954096b898b6a095a975a475a17580649754715490536152605298327532803282a18671a251405176216021849096506150954053105210))).map Grid.toRows)
private def box27768_8_gram65_run0 : Option (Grid 12) := box27768_8_gram65_run0Rows.map Grid.ofRows
private theorem box27768_8_gram65_run0_eq : (box27768_8_gram63_right.bind (run row27768Orientation.signs 32 0x90a8a09898b698a5a095a9748064a954975485939053804360529832753282a152a186718461a25176217321602184a0849043904350a9409640954096b898b6a095a975a475a17580649754715490536152605298327532803282a18671a251405176216021849096506150954053105210)) = box27768_8_gram65_run0 := by decide +kernel

private def box27768_8_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram65_run0.bind (run row27768Orientation.signs 25 0x90a8a09898b698a5a095a9748064a954975485939053804360529832753282a152a186718461a25176217321602184a08490))).map Grid.toRows)
private def box27768_8_gram65_run32 : Option (Grid 12) := box27768_8_gram65_run32Rows.map Grid.ofRows
private theorem box27768_8_gram65_run32_eq : (box27768_8_gram65_run0.bind (run row27768Orientation.signs 25 0x90a8a09898b698a5a095a9748064a954975485939053804360529832753282a152a186718461a25176217321602184a08490)) = box27768_8_gram65_run32 := by decide +kernel

private theorem box27768_8_gram65_run : box27768_8_gram63_right.bind (run row27768Orientation.signs 57 0x90a8a09898b698a5a095a9748064a954975485939053804360529832753282a152a186718461a25176217321602184a0849043904350a9409640954096b898b6a095a975a475a17580649754715490536152605298327532803282a18671a251405176216021849096506150954053105210) = box27768_8_gram65_run32 :=
  run_from_eq row27768Orientation.signs 32 25 0x90a8a09898b698a5a095a9748064a954975485939053804360529832753282a152a186718461a25176217321602184a0849043904350a9409640954096b898b6a095a975a475a17580649754715490536152605298327532803282a18671a251405176216021849096506150954053105210 box27768_8_gram65_run0_eq (box27768_8_gram65_run32_eq)

def box27768_8_gram65 : Tree 12 := .close 57 0x90a8a09898b698a5a095a9748064a954975485939053804360529832753282a152a186718461a25176217321602184a0849043904350a9409640954096b898b6a095a975a475a17580649754715490536152605298327532803282a18671a251405176216021849096506150954053105210
private theorem box27768_8_gram65_checked : box27768_8_gram65.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram65_run (by decide +kernel)

def box27768_8_gram63 : Tree 12 := .split 42 0xa974715498327532803287a175a18271732198b684a5715475a1867171548273753287a175a185717621732196407154753287a175a17321a02160217154a054a45261526052753252a1a2519231a02152103210 0 5 (128118433368351) box27768_8_gram64 box27768_8_gram65
private theorem box27768_8_gram63_checked : box27768_8_gram63.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram59_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram63_run box27768_8_gram63_left_eq box27768_8_gram63_right_eq box27768_8_gram64_checked box27768_8_gram65_checked

def box27768_8_gram59 : Tree 12 := .split 6 0x905395409053405191505310 1 2 (71195452234623) box27768_8_gram60 box27768_8_gram63
private theorem box27768_8_gram59_checked : box27768_8_gram59.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram58_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram59_run box27768_8_gram59_left_eq box27768_8_gram59_right_eq box27768_8_gram60_checked box27768_8_gram63_checked

private def box27768_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram58_right.bind (run row27768Orientation.signs 32 0x846086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043a9526052534184319231403184a0439095404310a0959053914380435043a952803282715341923140314390954084a5a47590438571a0214390a940913043107154a054a95390539143a0427532a032a251425140514350954053105210))).map Grid.toRows)
private def box27768_8_gram66_run0 : Option (Grid 12) := box27768_8_gram66_run0Rows.map Grid.ofRows
private theorem box27768_8_gram66_run0_eq : (box27768_8_gram58_right.bind (run row27768Orientation.signs 32 0x846086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043a9526052534184319231403184a0439095404310a0959053914380435043a952803282715341923140314390954084a5a47590438571a0214390a940913043107154a054a95390539143a0427532a032a251425140514350954053105210)) = box27768_8_gram66_run0 := by decide +kernel

private def box27768_8_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram66_run0.bind (run row27768Orientation.signs 32 0x846086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043a9526052534184319231403184a0439095404310a0959053914380435043))).map Grid.toRows)
private def box27768_8_gram66_run32 : Option (Grid 12) := box27768_8_gram66_run32Rows.map Grid.ofRows
private theorem box27768_8_gram66_run32_eq : (box27768_8_gram66_run0.bind (run row27768Orientation.signs 32 0x846086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043a9526052534184319231403184a0439095404310a0959053914380435043)) = box27768_8_gram66_run32 := by decide +kernel

private def box27768_8_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram66_run32.bind (run row27768Orientation.signs 2 0x846086b9))).map Grid.toRows)
private def box27768_8_gram66_run64 : Option (Grid 12) := box27768_8_gram66_run64Rows.map Grid.ofRows
private theorem box27768_8_gram66_run64_eq : (box27768_8_gram66_run32.bind (run row27768Orientation.signs 2 0x846086b9)) = box27768_8_gram66_run64 := by decide +kernel

private theorem box27768_8_gram66_run : box27768_8_gram58_right.bind (run row27768Orientation.signs 66 0x846086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043a9526052534184319231403184a0439095404310a0959053914380435043a952803282715341923140314390954084a5a47590438571a0214390a940913043107154a054a95390539143a0427532a032a251425140514350954053105210) = box27768_8_gram66_run64 :=
  run_from_eq row27768Orientation.signs 32 34 0x846086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043a9526052534184319231403184a0439095404310a0959053914380435043a952803282715341923140314390954084a5a47590438571a0214390a940913043107154a054a95390539143a0427532a032a251425140514350954053105210 box27768_8_gram66_run0_eq (run_from_eq row27768Orientation.signs 32 2 0x846086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043a9526052534184319231403184a0439095404310a0959053914380435043 box27768_8_gram66_run32_eq (box27768_8_gram66_run64_eq))

def box27768_8_gram66 : Tree 12 := .close 66 0x846086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043a9526052534184319231403184a0439095404310a0959053914380435043a952803282715341923140314390954084a5a47590438571a0214390a940913043107154a054a95390539143a0427532a032a251425140514350954053105210
private theorem box27768_8_gram66_checked : box27768_8_gram66.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram66_run (by decide +kernel)

def box27768_8_gram58 : Tree 12 := .split 12 0xa4757532732173a2a32182a7764252a1a271a25152103210 0 5 (139403343787288) box27768_8_gram59 box27768_8_gram66
private theorem box27768_8_gram58_checked : box27768_8_gram58.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram58_run box27768_8_gram58_left_eq box27768_8_gram58_right_eq box27768_8_gram59_checked box27768_8_gram66_checked

def box27768_8_gram44 : Tree 12 := .split 1 0x4051 1 2 (54873979622446) box27768_8_gram45 box27768_8_gram58
private theorem box27768_8_gram44_checked : box27768_8_gram44.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram44_run box27768_8_gram44_left_eq box27768_8_gram44_right_eq box27768_8_gram45_checked box27768_8_gram58_checked

private def box27768_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram43_right.bind (run row27768Orientation.signs 3 0x4390a0514051))).map Grid.toRows)
private def box27768_8_gram67_run0 : Option (Grid 12) := box27768_8_gram67_run0Rows.map Grid.ofRows
private theorem box27768_8_gram67_run0_eq : (box27768_8_gram43_right.bind (run row27768Orientation.signs 3 0x4390a0514051)) = box27768_8_gram67_run0 := by decide +kernel

private theorem box27768_8_gram67_run : box27768_8_gram43_right.bind (run row27768Orientation.signs 3 0x4390a0514051) = box27768_8_gram67_run0 :=
  box27768_8_gram67_run0_eq

private def box27768_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram67_run0 0 0 1 2 (54873979622446) false).map Grid.toRows)
private def box27768_8_gram67_left : Option (Grid 12) := box27768_8_gram67_leftRows.map Grid.ofRows
private theorem box27768_8_gram67_left_eq : splitChild? row27768Orientation.signs box27768_8_gram67_run0 0 0 1 2 (54873979622446) false = box27768_8_gram67_left := by decide +kernel

private def box27768_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram67_run0 0 0 1 2 (54873979622446) true).map Grid.toRows)
private def box27768_8_gram67_right : Option (Grid 12) := box27768_8_gram67_rightRows.map Grid.ofRows
private theorem box27768_8_gram67_right_eq : splitChild? row27768Orientation.signs box27768_8_gram67_run0 0 0 1 2 (54873979622446) true = box27768_8_gram67_right := by decide +kernel

private theorem box27768_8_gram68_run : box27768_8_gram67_left.bind (run row27768Orientation.signs 0 0x0) = box27768_8_gram67_left :=
  run_from_zero row27768Orientation.signs 0 box27768_8_gram67_left

private def box27768_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram67_left 0 0 0 5 (184542985463034) false).map Grid.toRows)
private def box27768_8_gram68_left : Option (Grid 12) := box27768_8_gram68_leftRows.map Grid.ofRows
private theorem box27768_8_gram68_left_eq : splitChild? row27768Orientation.signs box27768_8_gram67_left 0 0 0 5 (184542985463034) false = box27768_8_gram68_left := by decide +kernel

private def box27768_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram67_left 0 0 0 5 (184542985463034) true).map Grid.toRows)
private def box27768_8_gram68_right : Option (Grid 12) := box27768_8_gram68_rightRows.map Grid.ofRows
private theorem box27768_8_gram68_right_eq : splitChild? row27768Orientation.signs box27768_8_gram67_left 0 0 0 5 (184542985463034) true = box27768_8_gram68_right := by decide +kernel

private def box27768_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram68_left.bind (run row27768Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27768_8_gram69_run0 : Option (Grid 12) := box27768_8_gram69_run0Rows.map Grid.ofRows
private theorem box27768_8_gram69_run0_eq : (box27768_8_gram68_left.bind (run row27768Orientation.signs 3 0x304143505310)) = box27768_8_gram69_run0 := by decide +kernel

private theorem box27768_8_gram69_run : box27768_8_gram68_left.bind (run row27768Orientation.signs 3 0x304143505310) = box27768_8_gram69_run0 :=
  box27768_8_gram69_run0_eq

def box27768_8_gram69 : Tree 12 := .close 3 0x304143505310
private theorem box27768_8_gram69_checked : box27768_8_gram69.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram68_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram69_run (by decide +kernel)

private def box27768_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram68_right.bind (run row27768Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27768_8_gram70_run0 : Option (Grid 12) := box27768_8_gram70_run0Rows.map Grid.ofRows
private theorem box27768_8_gram70_run0_eq : (box27768_8_gram68_right.bind (run row27768Orientation.signs 3 0x543143505310)) = box27768_8_gram70_run0 := by decide +kernel

private theorem box27768_8_gram70_run : box27768_8_gram68_right.bind (run row27768Orientation.signs 3 0x543143505310) = box27768_8_gram70_run0 :=
  box27768_8_gram70_run0_eq

def box27768_8_gram70 : Tree 12 := .close 3 0x543143505310
private theorem box27768_8_gram70_checked : box27768_8_gram70.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram68_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram70_run (by decide +kernel)

def box27768_8_gram68 : Tree 12 := .split 0 0x0 0 5 (184542985463034) box27768_8_gram69 box27768_8_gram70
private theorem box27768_8_gram68_checked : box27768_8_gram68.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram67_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram68_run box27768_8_gram68_left_eq box27768_8_gram68_right_eq box27768_8_gram69_checked box27768_8_gram70_checked

private def box27768_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram67_right.bind (run row27768Orientation.signs 7 0xa21021a5a152a032a25152103210))).map Grid.toRows)
private def box27768_8_gram71_run0 : Option (Grid 12) := box27768_8_gram71_run0Rows.map Grid.ofRows
private theorem box27768_8_gram71_run0_eq : (box27768_8_gram67_right.bind (run row27768Orientation.signs 7 0xa21021a5a152a032a25152103210)) = box27768_8_gram71_run0 := by decide +kernel

private theorem box27768_8_gram71_run : box27768_8_gram67_right.bind (run row27768Orientation.signs 7 0xa21021a5a152a032a25152103210) = box27768_8_gram71_run0 :=
  box27768_8_gram71_run0_eq

def box27768_8_gram71 : Tree 12 := .close 7 0xa21021a5a152a032a25152103210
private theorem box27768_8_gram71_checked : box27768_8_gram71.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram71_run (by decide +kernel)

def box27768_8_gram67 : Tree 12 := .split 3 0x4390a0514051 1 2 (54873979622446) box27768_8_gram68 box27768_8_gram71
private theorem box27768_8_gram67_checked : box27768_8_gram67.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram67_run box27768_8_gram67_left_eq box27768_8_gram67_right_eq box27768_8_gram68_checked box27768_8_gram71_checked

def box27768_8_gram43 : Tree 12 := .split 0 0x0 0 5 (161973164625161) box27768_8_gram44 box27768_8_gram67
private theorem box27768_8_gram43_checked : box27768_8_gram43.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram43_run box27768_8_gram43_left_eq box27768_8_gram43_right_eq box27768_8_gram44_checked box27768_8_gram67_checked

private def box27768_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram42_right.bind (run row27768Orientation.signs 32 0xa681a62186b996b898b6a17561529832753275a182a152a18671a251923176219640213052103210a1757154914361526042753252a142514051732153214321502121305210321082a773a2764252a1a25142515021213052103210))).map Grid.toRows)
private def box27768_8_gram72_run0 : Option (Grid 12) := box27768_8_gram72_run0Rows.map Grid.ofRows
private theorem box27768_8_gram72_run0_eq : (box27768_8_gram42_right.bind (run row27768Orientation.signs 32 0xa681a62186b996b898b6a17561529832753275a182a152a18671a251923176219640213052103210a1757154914361526042753252a142514051732153214321502121305210321082a773a2764252a1a25142515021213052103210)) = box27768_8_gram72_run0 := by decide +kernel

private def box27768_8_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram72_run0.bind (run row27768Orientation.signs 14 0xa681a62186b996b898b6a17561529832753275a182a152a18671a251))).map Grid.toRows)
private def box27768_8_gram72_run32 : Option (Grid 12) := box27768_8_gram72_run32Rows.map Grid.ofRows
private theorem box27768_8_gram72_run32_eq : (box27768_8_gram72_run0.bind (run row27768Orientation.signs 14 0xa681a62186b996b898b6a17561529832753275a182a152a18671a251)) = box27768_8_gram72_run32 := by decide +kernel

private theorem box27768_8_gram72_run : box27768_8_gram42_right.bind (run row27768Orientation.signs 46 0xa681a62186b996b898b6a17561529832753275a182a152a18671a251923176219640213052103210a1757154914361526042753252a142514051732153214321502121305210321082a773a2764252a1a25142515021213052103210) = box27768_8_gram72_run32 :=
  run_from_eq row27768Orientation.signs 32 14 0xa681a62186b996b898b6a17561529832753275a182a152a18671a251923176219640213052103210a1757154914361526042753252a142514051732153214321502121305210321082a773a2764252a1a25142515021213052103210 box27768_8_gram72_run0_eq (box27768_8_gram72_run32_eq)

def box27768_8_gram72 : Tree 12 := .close 46 0xa681a62186b996b898b6a17561529832753275a182a152a18671a251923176219640213052103210a1757154914361526042753252a142514051732153214321502121305210321082a773a2764252a1a25142515021213052103210
private theorem box27768_8_gram72_checked : box27768_8_gram72.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram72_run (by decide +kernel)

def box27768_8_gram42 : Tree 12 := .split 0 0x0 1 2 (87516924846800) box27768_8_gram43 box27768_8_gram72
theorem box27768_8_gram42_checked : box27768_8_gram42.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram42_run box27768_8_gram42_left_eq box27768_8_gram42_right_eq box27768_8_gram43_checked box27768_8_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

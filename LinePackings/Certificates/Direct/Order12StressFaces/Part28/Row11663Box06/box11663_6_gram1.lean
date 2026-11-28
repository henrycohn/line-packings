module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.Bounds

/-! # Gram checks for row 11663 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_6_gram1_run : box11663_6_gram0_left.bind (run row11663Orientation.signs 0 0x0) = box11663_6_gram0_left :=
  run_from_zero row11663Orientation.signs 0 box11663_6_gram0_left

private def box11663_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram0_left 0 0 8 11 (-111441398841220) false).map Grid.toRows)
private def box11663_6_gram1_left : Option (Grid 12) := box11663_6_gram1_leftRows.map Grid.ofRows
private theorem box11663_6_gram1_left_eq : splitChild? row11663Orientation.signs box11663_6_gram0_left 0 0 8 11 (-111441398841220) false = box11663_6_gram1_left := by decide +kernel

private def box11663_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram0_left 0 0 8 11 (-111441398841220) true).map Grid.toRows)
private def box11663_6_gram1_right : Option (Grid 12) := box11663_6_gram1_rightRows.map Grid.ofRows
private theorem box11663_6_gram1_right_eq : splitChild? row11663Orientation.signs box11663_6_gram0_left 0 0 8 11 (-111441398841220) true = box11663_6_gram1_right := by decide +kernel

private def box11663_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram1_left.bind (run row11663Orientation.signs 3 0x84b9b083b380))).map Grid.toRows)
private def box11663_6_gram2_run0 : Option (Grid 12) := box11663_6_gram2_run0Rows.map Grid.ofRows
private theorem box11663_6_gram2_run0_eq : (box11663_6_gram1_left.bind (run row11663Orientation.signs 3 0x84b9b083b380)) = box11663_6_gram2_run0 := by decide +kernel

private theorem box11663_6_gram2_run : box11663_6_gram1_left.bind (run row11663Orientation.signs 3 0x84b9b083b380) = box11663_6_gram2_run0 :=
  box11663_6_gram2_run0_eq

private def box11663_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram2_run0 0 0 0 11 (20481883183312) false).map Grid.toRows)
private def box11663_6_gram2_left : Option (Grid 12) := box11663_6_gram2_leftRows.map Grid.ofRows
private theorem box11663_6_gram2_left_eq : splitChild? row11663Orientation.signs box11663_6_gram2_run0 0 0 0 11 (20481883183312) false = box11663_6_gram2_left := by decide +kernel

private def box11663_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram2_run0 0 0 0 11 (20481883183312) true).map Grid.toRows)
private def box11663_6_gram2_right : Option (Grid 12) := box11663_6_gram2_rightRows.map Grid.ofRows
private theorem box11663_6_gram2_right_eq : splitChild? row11663Orientation.signs box11663_6_gram2_run0 0 0 0 11 (20481883183312) true = box11663_6_gram2_right := by decide +kernel

private def box11663_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram2_left.bind (run row11663Orientation.signs 15 0xb1949183b4809380b13084b990b890b681b380b360b3b480b380b830b130))).map Grid.toRows)
private def box11663_6_gram3_run0 : Option (Grid 12) := box11663_6_gram3_run0Rows.map Grid.ofRows
private theorem box11663_6_gram3_run0_eq : (box11663_6_gram2_left.bind (run row11663Orientation.signs 15 0xb1949183b4809380b13084b990b890b681b380b360b3b480b380b830b130)) = box11663_6_gram3_run0 := by decide +kernel

private theorem box11663_6_gram3_run : box11663_6_gram2_left.bind (run row11663Orientation.signs 15 0xb1949183b4809380b13084b990b890b681b380b360b3b480b380b830b130) = box11663_6_gram3_run0 :=
  box11663_6_gram3_run0_eq

def box11663_6_gram3 : Tree 12 := .close 15 0xb1949183b4809380b13084b990b890b681b380b360b3b480b380b830b130
private theorem box11663_6_gram3_checked : box11663_6_gram3.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram3_run (by decide +kernel)

private def box11663_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram2_right.bind (run row11663Orientation.signs 2 0x81b3b130))).map Grid.toRows)
private def box11663_6_gram4_run0 : Option (Grid 12) := box11663_6_gram4_run0Rows.map Grid.ofRows
private theorem box11663_6_gram4_run0_eq : (box11663_6_gram2_right.bind (run row11663Orientation.signs 2 0x81b3b130)) = box11663_6_gram4_run0 := by decide +kernel

private theorem box11663_6_gram4_run : box11663_6_gram2_right.bind (run row11663Orientation.signs 2 0x81b3b130) = box11663_6_gram4_run0 :=
  box11663_6_gram4_run0_eq

private def box11663_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram4_run0 0 0 8 11 (-145369205517885) false).map Grid.toRows)
private def box11663_6_gram4_left : Option (Grid 12) := box11663_6_gram4_leftRows.map Grid.ofRows
private theorem box11663_6_gram4_left_eq : splitChild? row11663Orientation.signs box11663_6_gram4_run0 0 0 8 11 (-145369205517885) false = box11663_6_gram4_left := by decide +kernel

private def box11663_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram4_run0 0 0 8 11 (-145369205517885) true).map Grid.toRows)
private def box11663_6_gram4_right : Option (Grid 12) := box11663_6_gram4_rightRows.map Grid.ofRows
private theorem box11663_6_gram4_right_eq : splitChild? row11663Orientation.signs box11663_6_gram4_run0 0 0 8 11 (-145369205517885) true = box11663_6_gram4_right := by decide +kernel

private def box11663_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram4_left.bind (run row11663Orientation.signs 9 0xb19881b39183b830b13093baa3b8ba83b380))).map Grid.toRows)
private def box11663_6_gram5_run0 : Option (Grid 12) := box11663_6_gram5_run0Rows.map Grid.ofRows
private theorem box11663_6_gram5_run0_eq : (box11663_6_gram4_left.bind (run row11663Orientation.signs 9 0xb19881b39183b830b13093baa3b8ba83b380)) = box11663_6_gram5_run0 := by decide +kernel

private theorem box11663_6_gram5_run : box11663_6_gram4_left.bind (run row11663Orientation.signs 9 0xb19881b39183b830b13093baa3b8ba83b380) = box11663_6_gram5_run0 :=
  box11663_6_gram5_run0_eq

def box11663_6_gram5 : Tree 12 := .close 9 0xb19881b39183b830b13093baa3b8ba83b380
private theorem box11663_6_gram5_checked : box11663_6_gram5.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram5_run (by decide +kernel)

private def box11663_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram4_right.bind (run row11663Orientation.signs 11 0x80b990414031431040b890b69184b48084b996b8b480))).map Grid.toRows)
private def box11663_6_gram6_run0 : Option (Grid 12) := box11663_6_gram6_run0Rows.map Grid.ofRows
private theorem box11663_6_gram6_run0_eq : (box11663_6_gram4_right.bind (run row11663Orientation.signs 11 0x80b990414031431040b890b69184b48084b996b8b480)) = box11663_6_gram6_run0 := by decide +kernel

private theorem box11663_6_gram6_run : box11663_6_gram4_right.bind (run row11663Orientation.signs 11 0x80b990414031431040b890b69184b48084b996b8b480) = box11663_6_gram6_run0 :=
  box11663_6_gram6_run0_eq

def box11663_6_gram6 : Tree 12 := .close 11 0x80b990414031431040b890b69184b48084b996b8b480
private theorem box11663_6_gram6_checked : box11663_6_gram6.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram6_run (by decide +kernel)

def box11663_6_gram4 : Tree 12 := .split 2 0x81b3b130 8 11 (-145369205517885) box11663_6_gram5 box11663_6_gram6
private theorem box11663_6_gram4_checked : box11663_6_gram4.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram4_run box11663_6_gram4_left_eq box11663_6_gram4_right_eq box11663_6_gram5_checked box11663_6_gram6_checked

def box11663_6_gram2 : Tree 12 := .split 3 0x84b9b083b380 0 11 (20481883183312) box11663_6_gram3 box11663_6_gram4
private theorem box11663_6_gram2_checked : box11663_6_gram2.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram2_run box11663_6_gram2_left_eq box11663_6_gram2_right_eq box11663_6_gram3_checked box11663_6_gram4_checked

private theorem box11663_6_gram7_run : box11663_6_gram1_right.bind (run row11663Orientation.signs 0 0x0) = box11663_6_gram1_right :=
  run_from_zero row11663Orientation.signs 0 box11663_6_gram1_right

private def box11663_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram1_right 0 0 0 11 (-17117248258379) false).map Grid.toRows)
private def box11663_6_gram7_left : Option (Grid 12) := box11663_6_gram7_leftRows.map Grid.ofRows
private theorem box11663_6_gram7_left_eq : splitChild? row11663Orientation.signs box11663_6_gram1_right 0 0 0 11 (-17117248258379) false = box11663_6_gram7_left := by decide +kernel

private def box11663_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram1_right 0 0 0 11 (-17117248258379) true).map Grid.toRows)
private def box11663_6_gram7_right : Option (Grid 12) := box11663_6_gram7_rightRows.map Grid.ofRows
private theorem box11663_6_gram7_right_eq : splitChild? row11663Orientation.signs box11663_6_gram1_right 0 0 0 11 (-17117248258379) true = box11663_6_gram7_right := by decide +kernel

private def box11663_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram7_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_6_gram8_run0 : Option (Grid 12) := box11663_6_gram8_run0Rows.map Grid.ofRows
private theorem box11663_6_gram8_run0_eq : (box11663_6_gram7_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_6_gram8_run0 := by decide +kernel

private theorem box11663_6_gram8_run : box11663_6_gram7_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_6_gram8_run0 :=
  box11663_6_gram8_run0_eq

private def box11663_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram8_run0 0 0 8 11 (-69706763522566) false).map Grid.toRows)
private def box11663_6_gram8_left : Option (Grid 12) := box11663_6_gram8_leftRows.map Grid.ofRows
private theorem box11663_6_gram8_left_eq : splitChild? row11663Orientation.signs box11663_6_gram8_run0 0 0 8 11 (-69706763522566) false = box11663_6_gram8_left := by decide +kernel

private def box11663_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram8_run0 0 0 8 11 (-69706763522566) true).map Grid.toRows)
private def box11663_6_gram8_right : Option (Grid 12) := box11663_6_gram8_rightRows.map Grid.ofRows
private theorem box11663_6_gram8_right_eq : splitChild? row11663Orientation.signs box11663_6_gram8_run0 0 0 8 11 (-69706763522566) true = box11663_6_gram8_right := by decide +kernel

private def box11663_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram8_left.bind (run row11663Orientation.signs 17 0x61b9b198619891839380b1308130613090b8817090b687b380b370b360b3b083b380))).map Grid.toRows)
private def box11663_6_gram9_run0 : Option (Grid 12) := box11663_6_gram9_run0Rows.map Grid.ofRows
private theorem box11663_6_gram9_run0_eq : (box11663_6_gram8_left.bind (run row11663Orientation.signs 17 0x61b9b198619891839380b1308130613090b8817090b687b380b370b360b3b083b380)) = box11663_6_gram9_run0 := by decide +kernel

private theorem box11663_6_gram9_run : box11663_6_gram8_left.bind (run row11663Orientation.signs 17 0x61b9b198619891839380b1308130613090b8817090b687b380b370b360b3b083b380) = box11663_6_gram9_run0 :=
  box11663_6_gram9_run0_eq

def box11663_6_gram9 : Tree 12 := .close 17 0x61b9b198619891839380b1308130613090b8817090b687b380b370b360b3b083b380
private theorem box11663_6_gram9_checked : box11663_6_gram9.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram9_run (by decide +kernel)

private def box11663_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram8_right.bind (run row11663Orientation.signs 28 0x903191309183903193b890b8b89691838163b3809380613096b890b860b8b89680b3b083b38096b8b89696b8b896908696b890b660b3b380))).map Grid.toRows)
private def box11663_6_gram10_run0 : Option (Grid 12) := box11663_6_gram10_run0Rows.map Grid.ofRows
private theorem box11663_6_gram10_run0_eq : (box11663_6_gram8_right.bind (run row11663Orientation.signs 28 0x903191309183903193b890b8b89691838163b3809380613096b890b860b8b89680b3b083b38096b8b89696b8b896908696b890b660b3b380)) = box11663_6_gram10_run0 := by decide +kernel

private theorem box11663_6_gram10_run : box11663_6_gram8_right.bind (run row11663Orientation.signs 28 0x903191309183903193b890b8b89691838163b3809380613096b890b860b8b89680b3b083b38096b8b89696b8b896908696b890b660b3b380) = box11663_6_gram10_run0 :=
  box11663_6_gram10_run0_eq

def box11663_6_gram10 : Tree 12 := .close 28 0x903191309183903193b890b8b89691838163b3809380613096b890b860b8b89680b3b083b38096b8b89696b8b896908696b890b660b3b380
private theorem box11663_6_gram10_checked : box11663_6_gram10.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram10_run (by decide +kernel)

def box11663_6_gram8 : Tree 12 := .split 1 0x96b8 8 11 (-69706763522566) box11663_6_gram9 box11663_6_gram10
private theorem box11663_6_gram8_checked : box11663_6_gram8.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram8_run box11663_6_gram8_left_eq box11663_6_gram8_right_eq box11663_6_gram9_checked box11663_6_gram10_checked

private def box11663_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram7_right.bind (run row11663Orientation.signs 1 0xb380))).map Grid.toRows)
private def box11663_6_gram11_run0 : Option (Grid 12) := box11663_6_gram11_run0Rows.map Grid.ofRows
private theorem box11663_6_gram11_run0_eq : (box11663_6_gram7_right.bind (run row11663Orientation.signs 1 0xb380)) = box11663_6_gram11_run0 := by decide +kernel

private theorem box11663_6_gram11_run : box11663_6_gram7_right.bind (run row11663Orientation.signs 1 0xb380) = box11663_6_gram11_run0 :=
  box11663_6_gram11_run0_eq

private def box11663_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram11_run0 0 0 3 11 (84594702472805) false).map Grid.toRows)
private def box11663_6_gram11_left : Option (Grid 12) := box11663_6_gram11_leftRows.map Grid.ofRows
private theorem box11663_6_gram11_left_eq : splitChild? row11663Orientation.signs box11663_6_gram11_run0 0 0 3 11 (84594702472805) false = box11663_6_gram11_left := by decide +kernel

private def box11663_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram11_run0 0 0 3 11 (84594702472805) true).map Grid.toRows)
private def box11663_6_gram11_right : Option (Grid 12) := box11663_6_gram11_rightRows.map Grid.ofRows
private theorem box11663_6_gram11_right_eq : splitChild? row11663Orientation.signs box11663_6_gram11_run0 0 0 3 11 (84594702472805) true = box11663_6_gram11_right := by decide +kernel

private theorem box11663_6_gram12_run : box11663_6_gram11_left.bind (run row11663Orientation.signs 0 0x0) = box11663_6_gram11_left :=
  run_from_zero row11663Orientation.signs 0 box11663_6_gram11_left

private def box11663_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram11_left 0 0 8 11 (-65752753463599) false).map Grid.toRows)
private def box11663_6_gram12_left : Option (Grid 12) := box11663_6_gram12_leftRows.map Grid.ofRows
private theorem box11663_6_gram12_left_eq : splitChild? row11663Orientation.signs box11663_6_gram11_left 0 0 8 11 (-65752753463599) false = box11663_6_gram12_left := by decide +kernel

private def box11663_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram11_left 0 0 8 11 (-65752753463599) true).map Grid.toRows)
private def box11663_6_gram12_right : Option (Grid 12) := box11663_6_gram12_rightRows.map Grid.ofRows
private theorem box11663_6_gram12_right_eq : splitChild? row11663Orientation.signs box11663_6_gram11_left 0 0 8 11 (-65752753463599) true = box11663_6_gram12_right := by decide +kernel

private def box11663_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram12_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_6_gram13_run0 : Option (Grid 12) := box11663_6_gram13_run0Rows.map Grid.ofRows
private theorem box11663_6_gram13_run0_eq : (box11663_6_gram12_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_6_gram13_run0 := by decide +kernel

private theorem box11663_6_gram13_run : box11663_6_gram12_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_6_gram13_run0 :=
  box11663_6_gram13_run0_eq

private def box11663_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram13_run0 0 0 0 11 (20131282199191) false).map Grid.toRows)
private def box11663_6_gram13_left : Option (Grid 12) := box11663_6_gram13_leftRows.map Grid.ofRows
private theorem box11663_6_gram13_left_eq : splitChild? row11663Orientation.signs box11663_6_gram13_run0 0 0 0 11 (20131282199191) false = box11663_6_gram13_left := by decide +kernel

private def box11663_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram13_run0 0 0 0 11 (20131282199191) true).map Grid.toRows)
private def box11663_6_gram13_right : Option (Grid 12) := box11663_6_gram13_rightRows.map Grid.ofRows
private theorem box11663_6_gram13_right_eq : splitChild? row11663Orientation.signs box11663_6_gram13_run0 0 0 0 11 (20131282199191) true = box11663_6_gram13_right := by decide +kernel

private def box11663_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram13_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_6_gram14_run0 : Option (Grid 12) := box11663_6_gram14_run0Rows.map Grid.ofRows
private theorem box11663_6_gram14_run0_eq : (box11663_6_gram13_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_6_gram14_run0 := by decide +kernel

private theorem box11663_6_gram14_run : box11663_6_gram13_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_6_gram14_run0 :=
  box11663_6_gram14_run0_eq

private def box11663_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram14_run0 0 0 3 11 (52329405279391) false).map Grid.toRows)
private def box11663_6_gram14_left : Option (Grid 12) := box11663_6_gram14_leftRows.map Grid.ofRows
private theorem box11663_6_gram14_left_eq : splitChild? row11663Orientation.signs box11663_6_gram14_run0 0 0 3 11 (52329405279391) false = box11663_6_gram14_left := by decide +kernel

private def box11663_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram14_run0 0 0 3 11 (52329405279391) true).map Grid.toRows)
private def box11663_6_gram14_right : Option (Grid 12) := box11663_6_gram14_rightRows.map Grid.ofRows
private theorem box11663_6_gram14_right_eq : splitChild? row11663Orientation.signs box11663_6_gram14_run0 0 0 3 11 (52329405279391) true = box11663_6_gram14_right := by decide +kernel

private def box11663_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram14_left.bind (run row11663Orientation.signs 7 0x90419183813093b681b380b3b130))).map Grid.toRows)
private def box11663_6_gram15_run0 : Option (Grid 12) := box11663_6_gram15_run0Rows.map Grid.ofRows
private theorem box11663_6_gram15_run0_eq : (box11663_6_gram14_left.bind (run row11663Orientation.signs 7 0x90419183813093b681b380b3b130)) = box11663_6_gram15_run0 := by decide +kernel

private theorem box11663_6_gram15_run : box11663_6_gram14_left.bind (run row11663Orientation.signs 7 0x90419183813093b681b380b3b130) = box11663_6_gram15_run0 :=
  box11663_6_gram15_run0_eq

private def box11663_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram15_run0 0 0 8 11 (-88597076152410) false).map Grid.toRows)
private def box11663_6_gram15_left : Option (Grid 12) := box11663_6_gram15_leftRows.map Grid.ofRows
private theorem box11663_6_gram15_left_eq : splitChild? row11663Orientation.signs box11663_6_gram15_run0 0 0 8 11 (-88597076152410) false = box11663_6_gram15_left := by decide +kernel

private def box11663_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram15_run0 0 0 8 11 (-88597076152410) true).map Grid.toRows)
private def box11663_6_gram15_right : Option (Grid 12) := box11663_6_gram15_rightRows.map Grid.ofRows
private theorem box11663_6_gram15_right_eq : splitChild? row11663Orientation.signs box11663_6_gram15_run0 0 0 8 11 (-88597076152410) true = box11663_6_gram15_right := by decide +kernel

private def box11663_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram15_left.bind (run row11663Orientation.signs 5 0x9031913093b890b880b3))).map Grid.toRows)
private def box11663_6_gram16_run0 : Option (Grid 12) := box11663_6_gram16_run0Rows.map Grid.ofRows
private theorem box11663_6_gram16_run0_eq : (box11663_6_gram15_left.bind (run row11663Orientation.signs 5 0x9031913093b890b880b3)) = box11663_6_gram16_run0 := by decide +kernel

private theorem box11663_6_gram16_run : box11663_6_gram15_left.bind (run row11663Orientation.signs 5 0x9031913093b890b880b3) = box11663_6_gram16_run0 :=
  box11663_6_gram16_run0_eq

def box11663_6_gram16 : Tree 12 := .close 5 0x9031913093b890b880b3
private theorem box11663_6_gram16_checked : box11663_6_gram16.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram16_run (by decide +kernel)

private def box11663_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram15_right.bind (run row11663Orientation.signs 4 0xb194b48084b9b480))).map Grid.toRows)
private def box11663_6_gram17_run0 : Option (Grid 12) := box11663_6_gram17_run0Rows.map Grid.ofRows
private theorem box11663_6_gram17_run0_eq : (box11663_6_gram15_right.bind (run row11663Orientation.signs 4 0xb194b48084b9b480)) = box11663_6_gram17_run0 := by decide +kernel

private theorem box11663_6_gram17_run : box11663_6_gram15_right.bind (run row11663Orientation.signs 4 0xb194b48084b9b480) = box11663_6_gram17_run0 :=
  box11663_6_gram17_run0_eq

def box11663_6_gram17 : Tree 12 := .close 4 0xb194b48084b9b480
private theorem box11663_6_gram17_checked : box11663_6_gram17.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram17_run (by decide +kernel)

def box11663_6_gram15 : Tree 12 := .split 7 0x90419183813093b681b380b3b130 8 11 (-88597076152410) box11663_6_gram16 box11663_6_gram17
private theorem box11663_6_gram15_checked : box11663_6_gram15.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram15_run box11663_6_gram15_left_eq box11663_6_gram15_right_eq box11663_6_gram16_checked box11663_6_gram17_checked

private def box11663_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram14_right.bind (run row11663Orientation.signs 16 0x61b9b19861989183938061708130613090b876b381b380b370b360b3b830b130))).map Grid.toRows)
private def box11663_6_gram18_run0 : Option (Grid 12) := box11663_6_gram18_run0Rows.map Grid.ofRows
private theorem box11663_6_gram18_run0_eq : (box11663_6_gram14_right.bind (run row11663Orientation.signs 16 0x61b9b19861989183938061708130613090b876b381b380b370b360b3b830b130)) = box11663_6_gram18_run0 := by decide +kernel

private theorem box11663_6_gram18_run : box11663_6_gram14_right.bind (run row11663Orientation.signs 16 0x61b9b19861989183938061708130613090b876b381b380b370b360b3b830b130) = box11663_6_gram18_run0 :=
  box11663_6_gram18_run0_eq

def box11663_6_gram18 : Tree 12 := .close 16 0x61b9b19861989183938061708130613090b876b381b380b370b360b3b830b130
private theorem box11663_6_gram18_checked : box11663_6_gram18.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram18_run (by decide +kernel)

def box11663_6_gram14 : Tree 12 := .split 1 0x90b6 3 11 (52329405279391) box11663_6_gram15 box11663_6_gram18
private theorem box11663_6_gram14_checked : box11663_6_gram14.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram14_run box11663_6_gram14_left_eq box11663_6_gram14_right_eq box11663_6_gram15_checked box11663_6_gram18_checked

private def box11663_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram13_right.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_6_gram19_run0 : Option (Grid 12) := box11663_6_gram19_run0Rows.map Grid.ofRows
private theorem box11663_6_gram19_run0_eq : (box11663_6_gram13_right.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_6_gram19_run0 := by decide +kernel

private theorem box11663_6_gram19_run : box11663_6_gram13_right.bind (run row11663Orientation.signs 1 0x90b6) = box11663_6_gram19_run0 :=
  box11663_6_gram19_run0_eq

private def box11663_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram19_run0 0 0 3 11 (52329405279391) false).map Grid.toRows)
private def box11663_6_gram19_left : Option (Grid 12) := box11663_6_gram19_leftRows.map Grid.ofRows
private theorem box11663_6_gram19_left_eq : splitChild? row11663Orientation.signs box11663_6_gram19_run0 0 0 3 11 (52329405279391) false = box11663_6_gram19_left := by decide +kernel

private def box11663_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram19_run0 0 0 3 11 (52329405279391) true).map Grid.toRows)
private def box11663_6_gram19_right : Option (Grid 12) := box11663_6_gram19_rightRows.map Grid.ofRows
private theorem box11663_6_gram19_right_eq : splitChild? row11663Orientation.signs box11663_6_gram19_run0 0 0 3 11 (52329405279391) true = box11663_6_gram19_right := by decide +kernel

private def box11663_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram19_left.bind (run row11663Orientation.signs 3 0x93b681b3b130))).map Grid.toRows)
private def box11663_6_gram20_run0 : Option (Grid 12) := box11663_6_gram20_run0Rows.map Grid.ofRows
private theorem box11663_6_gram20_run0_eq : (box11663_6_gram19_left.bind (run row11663Orientation.signs 3 0x93b681b3b130)) = box11663_6_gram20_run0 := by decide +kernel

private theorem box11663_6_gram20_run : box11663_6_gram19_left.bind (run row11663Orientation.signs 3 0x93b681b3b130) = box11663_6_gram20_run0 :=
  box11663_6_gram20_run0_eq

private def box11663_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram20_run0 0 0 8 11 (-88597076152410) false).map Grid.toRows)
private def box11663_6_gram20_left : Option (Grid 12) := box11663_6_gram20_leftRows.map Grid.ofRows
private theorem box11663_6_gram20_left_eq : splitChild? row11663Orientation.signs box11663_6_gram20_run0 0 0 8 11 (-88597076152410) false = box11663_6_gram20_left := by decide +kernel

private def box11663_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram20_run0 0 0 8 11 (-88597076152410) true).map Grid.toRows)
private def box11663_6_gram20_right : Option (Grid 12) := box11663_6_gram20_rightRows.map Grid.ofRows
private theorem box11663_6_gram20_right_eq : splitChild? row11663Orientation.signs box11663_6_gram20_run0 0 0 8 11 (-88597076152410) true = box11663_6_gram20_right := by decide +kernel

private def box11663_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram20_left.bind (run row11663Orientation.signs 5 0x81b9b198918393b881b3))).map Grid.toRows)
private def box11663_6_gram21_run0 : Option (Grid 12) := box11663_6_gram21_run0Rows.map Grid.ofRows
private theorem box11663_6_gram21_run0_eq : (box11663_6_gram20_left.bind (run row11663Orientation.signs 5 0x81b9b198918393b881b3)) = box11663_6_gram21_run0 := by decide +kernel

private theorem box11663_6_gram21_run : box11663_6_gram20_left.bind (run row11663Orientation.signs 5 0x81b9b198918393b881b3) = box11663_6_gram21_run0 :=
  box11663_6_gram21_run0_eq

def box11663_6_gram21 : Tree 12 := .close 5 0x81b9b198918393b881b3
private theorem box11663_6_gram21_checked : box11663_6_gram21.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram21_run (by decide +kernel)

private def box11663_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram20_right.bind (run row11663Orientation.signs 8 0x918381b9b1988193918393b893b696b8))).map Grid.toRows)
private def box11663_6_gram22_run0 : Option (Grid 12) := box11663_6_gram22_run0Rows.map Grid.ofRows
private theorem box11663_6_gram22_run0_eq : (box11663_6_gram20_right.bind (run row11663Orientation.signs 8 0x918381b9b1988193918393b893b696b8)) = box11663_6_gram22_run0 := by decide +kernel

private theorem box11663_6_gram22_run : box11663_6_gram20_right.bind (run row11663Orientation.signs 8 0x918381b9b1988193918393b893b696b8) = box11663_6_gram22_run0 :=
  box11663_6_gram22_run0_eq

def box11663_6_gram22 : Tree 12 := .close 8 0x918381b9b1988193918393b893b696b8
private theorem box11663_6_gram22_checked : box11663_6_gram22.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram22_run (by decide +kernel)

def box11663_6_gram20 : Tree 12 := .split 3 0x93b681b3b130 8 11 (-88597076152410) box11663_6_gram21 box11663_6_gram22
private theorem box11663_6_gram20_checked : box11663_6_gram20.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram20_run box11663_6_gram20_left_eq box11663_6_gram20_right_eq box11663_6_gram21_checked box11663_6_gram22_checked

private def box11663_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram19_right.bind (run row11663Orientation.signs 2 0x81b3b130))).map Grid.toRows)
private def box11663_6_gram23_run0 : Option (Grid 12) := box11663_6_gram23_run0Rows.map Grid.ofRows
private theorem box11663_6_gram23_run0_eq : (box11663_6_gram19_right.bind (run row11663Orientation.signs 2 0x81b3b130)) = box11663_6_gram23_run0 := by decide +kernel

private theorem box11663_6_gram23_run : box11663_6_gram19_right.bind (run row11663Orientation.signs 2 0x81b3b130) = box11663_6_gram23_run0 :=
  box11663_6_gram23_run0_eq

private def box11663_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram23_run0 0 0 8 11 (-88597076152410) false).map Grid.toRows)
private def box11663_6_gram23_left : Option (Grid 12) := box11663_6_gram23_leftRows.map Grid.ofRows
private theorem box11663_6_gram23_left_eq : splitChild? row11663Orientation.signs box11663_6_gram23_run0 0 0 8 11 (-88597076152410) false = box11663_6_gram23_left := by decide +kernel

private def box11663_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram23_run0 0 0 8 11 (-88597076152410) true).map Grid.toRows)
private def box11663_6_gram23_right : Option (Grid 12) := box11663_6_gram23_rightRows.map Grid.ofRows
private theorem box11663_6_gram23_right_eq : splitChild? row11663Orientation.signs box11663_6_gram23_run0 0 0 8 11 (-88597076152410) true = box11663_6_gram23_right := by decide +kernel

private def box11663_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram23_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891839380813090b880b3))).map Grid.toRows)
private def box11663_6_gram24_run0 : Option (Grid 12) := box11663_6_gram24_run0Rows.map Grid.ofRows
private theorem box11663_6_gram24_run0_eq : (box11663_6_gram23_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891839380813090b880b3)) = box11663_6_gram24_run0 := by decide +kernel

private theorem box11663_6_gram24_run : box11663_6_gram23_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891839380813090b880b3) = box11663_6_gram24_run0 :=
  box11663_6_gram24_run0_eq

def box11663_6_gram24 : Tree 12 := .close 8 0x81b991b8b19891839380813090b880b3
private theorem box11663_6_gram24_checked : box11663_6_gram24.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram24_run (by decide +kernel)

private def box11663_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram23_right.bind (run row11663Orientation.signs 17 0x813081b980b9b19890319380913081b990319380913090319183938093b890b880b3))).map Grid.toRows)
private def box11663_6_gram25_run0 : Option (Grid 12) := box11663_6_gram25_run0Rows.map Grid.ofRows
private theorem box11663_6_gram25_run0_eq : (box11663_6_gram23_right.bind (run row11663Orientation.signs 17 0x813081b980b9b19890319380913081b990319380913090319183938093b890b880b3)) = box11663_6_gram25_run0 := by decide +kernel

private theorem box11663_6_gram25_run : box11663_6_gram23_right.bind (run row11663Orientation.signs 17 0x813081b980b9b19890319380913081b990319380913090319183938093b890b880b3) = box11663_6_gram25_run0 :=
  box11663_6_gram25_run0_eq

def box11663_6_gram25 : Tree 12 := .close 17 0x813081b980b9b19890319380913081b990319380913090319183938093b890b880b3
private theorem box11663_6_gram25_checked : box11663_6_gram25.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram25_run (by decide +kernel)

def box11663_6_gram23 : Tree 12 := .split 2 0x81b3b130 8 11 (-88597076152410) box11663_6_gram24 box11663_6_gram25
private theorem box11663_6_gram23_checked : box11663_6_gram23.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram23_run box11663_6_gram23_left_eq box11663_6_gram23_right_eq box11663_6_gram24_checked box11663_6_gram25_checked

def box11663_6_gram19 : Tree 12 := .split 1 0x90b6 3 11 (52329405279391) box11663_6_gram20 box11663_6_gram23
private theorem box11663_6_gram19_checked : box11663_6_gram19.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram19_run box11663_6_gram19_left_eq box11663_6_gram19_right_eq box11663_6_gram20_checked box11663_6_gram23_checked

def box11663_6_gram13 : Tree 12 := .split 1 0x96b8 0 11 (20131282199191) box11663_6_gram14 box11663_6_gram19
private theorem box11663_6_gram13_checked : box11663_6_gram13.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram13_run box11663_6_gram13_left_eq box11663_6_gram13_right_eq box11663_6_gram14_checked box11663_6_gram19_checked

private def box11663_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram12_right.bind (run row11663Orientation.signs 7 0xb98686b996b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_6_gram26_run0 : Option (Grid 12) := box11663_6_gram26_run0Rows.map Grid.ofRows
private theorem box11663_6_gram26_run0_eq : (box11663_6_gram12_right.bind (run row11663Orientation.signs 7 0xb98686b996b8b89696b8b89696b8)) = box11663_6_gram26_run0 := by decide +kernel

private theorem box11663_6_gram26_run : box11663_6_gram12_right.bind (run row11663Orientation.signs 7 0xb98686b996b8b89696b8b89696b8) = box11663_6_gram26_run0 :=
  box11663_6_gram26_run0_eq

def box11663_6_gram26 : Tree 12 := .close 7 0xb98686b996b8b89696b8b89696b8
private theorem box11663_6_gram26_checked : box11663_6_gram26.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram26_run (by decide +kernel)

def box11663_6_gram12 : Tree 12 := .split 0 0x0 8 11 (-65752753463599) box11663_6_gram13 box11663_6_gram26
private theorem box11663_6_gram12_checked : box11663_6_gram12.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram12_run box11663_6_gram12_left_eq box11663_6_gram12_right_eq box11663_6_gram13_checked box11663_6_gram26_checked

private def box11663_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram11_right.bind (run row11663Orientation.signs 1 0xb130))).map Grid.toRows)
private def box11663_6_gram27_run0 : Option (Grid 12) := box11663_6_gram27_run0Rows.map Grid.ofRows
private theorem box11663_6_gram27_run0_eq : (box11663_6_gram11_right.bind (run row11663Orientation.signs 1 0xb130)) = box11663_6_gram27_run0 := by decide +kernel

private theorem box11663_6_gram27_run : box11663_6_gram11_right.bind (run row11663Orientation.signs 1 0xb130) = box11663_6_gram27_run0 :=
  box11663_6_gram27_run0_eq

private def box11663_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram27_run0 0 0 8 11 (-56923257819105) false).map Grid.toRows)
private def box11663_6_gram27_left : Option (Grid 12) := box11663_6_gram27_leftRows.map Grid.ofRows
private theorem box11663_6_gram27_left_eq : splitChild? row11663Orientation.signs box11663_6_gram27_run0 0 0 8 11 (-56923257819105) false = box11663_6_gram27_left := by decide +kernel

private def box11663_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram27_run0 0 0 8 11 (-56923257819105) true).map Grid.toRows)
private def box11663_6_gram27_right : Option (Grid 12) := box11663_6_gram27_rightRows.map Grid.ofRows
private theorem box11663_6_gram27_right_eq : splitChild? row11663Orientation.signs box11663_6_gram27_run0 0 0 8 11 (-56923257819105) true = box11663_6_gram27_right := by decide +kernel

private def box11663_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram27_left.bind (run row11663Orientation.signs 26 0x61b9b19891b66170b130813096b8619880b370b360b391837183708387b076b0b380b830813096b881b380b370b360b3b083b380))).map Grid.toRows)
private def box11663_6_gram28_run0 : Option (Grid 12) := box11663_6_gram28_run0Rows.map Grid.ofRows
private theorem box11663_6_gram28_run0_eq : (box11663_6_gram27_left.bind (run row11663Orientation.signs 26 0x61b9b19891b66170b130813096b8619880b370b360b391837183708387b076b0b380b830813096b881b380b370b360b3b083b380)) = box11663_6_gram28_run0 := by decide +kernel

private theorem box11663_6_gram28_run : box11663_6_gram27_left.bind (run row11663Orientation.signs 26 0x61b9b19891b66170b130813096b8619880b370b360b391837183708387b076b0b380b830813096b881b380b370b360b3b083b380) = box11663_6_gram28_run0 :=
  box11663_6_gram28_run0_eq

def box11663_6_gram28 : Tree 12 := .close 26 0x61b9b19891b66170b130813096b8619880b370b360b391837183708387b076b0b380b830813096b881b380b370b360b3b083b380
private theorem box11663_6_gram28_checked : box11663_6_gram28.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram28_run (by decide +kernel)

private def box11663_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram27_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_6_gram29_run0 : Option (Grid 12) := box11663_6_gram29_run0Rows.map Grid.ofRows
private theorem box11663_6_gram29_run0_eq : (box11663_6_gram27_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_6_gram29_run0 := by decide +kernel

private theorem box11663_6_gram29_run : box11663_6_gram27_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_6_gram29_run0 :=
  box11663_6_gram29_run0_eq

def box11663_6_gram29 : Tree 12 := .close 1 0xb986
private theorem box11663_6_gram29_checked : box11663_6_gram29.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram29_run (by decide +kernel)

def box11663_6_gram27 : Tree 12 := .split 1 0xb130 8 11 (-56923257819105) box11663_6_gram28 box11663_6_gram29
private theorem box11663_6_gram27_checked : box11663_6_gram27.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram27_run box11663_6_gram27_left_eq box11663_6_gram27_right_eq box11663_6_gram28_checked box11663_6_gram29_checked

def box11663_6_gram11 : Tree 12 := .split 1 0xb380 3 11 (84594702472805) box11663_6_gram12 box11663_6_gram27
private theorem box11663_6_gram11_checked : box11663_6_gram11.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram11_run box11663_6_gram11_left_eq box11663_6_gram11_right_eq box11663_6_gram12_checked box11663_6_gram27_checked

def box11663_6_gram7 : Tree 12 := .split 0 0x0 0 11 (-17117248258379) box11663_6_gram8 box11663_6_gram11
private theorem box11663_6_gram7_checked : box11663_6_gram7.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram7_run box11663_6_gram7_left_eq box11663_6_gram7_right_eq box11663_6_gram8_checked box11663_6_gram11_checked

def box11663_6_gram1 : Tree 12 := .split 0 0x0 8 11 (-111441398841220) box11663_6_gram2 box11663_6_gram7
theorem box11663_6_gram1_checked : box11663_6_gram1.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram1_run box11663_6_gram1_left_eq box11663_6_gram1_right_eq box11663_6_gram2_checked box11663_6_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

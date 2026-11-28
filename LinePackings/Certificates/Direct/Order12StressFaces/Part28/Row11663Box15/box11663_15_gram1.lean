module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

/-! # Gram checks for row 11663 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_15_gram1_run : box11663_15_gram0_left.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram0_left :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram0_left

private def box11663_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram0_left 0 0 8 11 (-115344141586572) false).map Grid.toRows)
private def box11663_15_gram1_left : Option (Grid 12) := box11663_15_gram1_leftRows.map Grid.ofRows
private theorem box11663_15_gram1_left_eq : splitChild? row11663Orientation.signs box11663_15_gram0_left 0 0 8 11 (-115344141586572) false = box11663_15_gram1_left := by decide +kernel

private def box11663_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram0_left 0 0 8 11 (-115344141586572) true).map Grid.toRows)
private def box11663_15_gram1_right : Option (Grid 12) := box11663_15_gram1_rightRows.map Grid.ofRows
private theorem box11663_15_gram1_right_eq : splitChild? row11663Orientation.signs box11663_15_gram0_left 0 0 8 11 (-115344141586572) true = box11663_15_gram1_right := by decide +kernel

private def box11663_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram1_left.bind (run row11663Orientation.signs 5 0x81b3b13084b9b380b083))).map Grid.toRows)
private def box11663_15_gram2_run0 : Option (Grid 12) := box11663_15_gram2_run0Rows.map Grid.ofRows
private theorem box11663_15_gram2_run0_eq : (box11663_15_gram1_left.bind (run row11663Orientation.signs 5 0x81b3b13084b9b380b083)) = box11663_15_gram2_run0 := by decide +kernel

private theorem box11663_15_gram2_run : box11663_15_gram1_left.bind (run row11663Orientation.signs 5 0x81b3b13084b9b380b083) = box11663_15_gram2_run0 :=
  box11663_15_gram2_run0_eq

private def box11663_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram2_run0 0 0 8 11 (-149836890147327) false).map Grid.toRows)
private def box11663_15_gram2_left : Option (Grid 12) := box11663_15_gram2_leftRows.map Grid.ofRows
private theorem box11663_15_gram2_left_eq : splitChild? row11663Orientation.signs box11663_15_gram2_run0 0 0 8 11 (-149836890147327) false = box11663_15_gram2_left := by decide +kernel

private def box11663_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram2_run0 0 0 8 11 (-149836890147327) true).map Grid.toRows)
private def box11663_15_gram2_right : Option (Grid 12) := box11663_15_gram2_rightRows.map Grid.ofRows
private theorem box11663_15_gram2_right_eq : splitChild? row11663Orientation.signs box11663_15_gram2_run0 0 0 8 11 (-149836890147327) true = box11663_15_gram2_right := by decide +kernel

private def box11663_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram2_left.bind (run row11663Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box11663_15_gram3_run0 : Option (Grid 12) := box11663_15_gram3_run0Rows.map Grid.ofRows
private theorem box11663_15_gram3_run0_eq : (box11663_15_gram2_left.bind (run row11663Orientation.signs 1 0xa3b8)) = box11663_15_gram3_run0 := by decide +kernel

private theorem box11663_15_gram3_run : box11663_15_gram2_left.bind (run row11663Orientation.signs 1 0xa3b8) = box11663_15_gram3_run0 :=
  box11663_15_gram3_run0_eq

def box11663_15_gram3 : Tree 12 := .close 1 0xa3b8
private theorem box11663_15_gram3_checked : box11663_15_gram3.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram3_run (by decide +kernel)

private def box11663_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram2_right.bind (run row11663Orientation.signs 32 0xb194b48084b94031b480438140318143438184b9918481434381b48084b94031b48084b943814031b48084b94381b48084b94031b48084b943814031b48084b94381b48084b9b480))).map Grid.toRows)
private def box11663_15_gram4_run0 : Option (Grid 12) := box11663_15_gram4_run0Rows.map Grid.ofRows
private theorem box11663_15_gram4_run0_eq : (box11663_15_gram2_right.bind (run row11663Orientation.signs 32 0xb194b48084b94031b480438140318143438184b9918481434381b48084b94031b48084b943814031b48084b94381b48084b94031b48084b943814031b48084b94381b48084b9b480)) = box11663_15_gram4_run0 := by decide +kernel

private def box11663_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram4_run0.bind (run row11663Orientation.signs 4 0xb194b48084b94031))).map Grid.toRows)
private def box11663_15_gram4_run32 : Option (Grid 12) := box11663_15_gram4_run32Rows.map Grid.ofRows
private theorem box11663_15_gram4_run32_eq : (box11663_15_gram4_run0.bind (run row11663Orientation.signs 4 0xb194b48084b94031)) = box11663_15_gram4_run32 := by decide +kernel

private theorem box11663_15_gram4_run : box11663_15_gram2_right.bind (run row11663Orientation.signs 36 0xb194b48084b94031b480438140318143438184b9918481434381b48084b94031b48084b943814031b48084b94381b48084b94031b48084b943814031b48084b94381b48084b9b480) = box11663_15_gram4_run32 :=
  run_from_eq row11663Orientation.signs 32 4 0xb194b48084b94031b480438140318143438184b9918481434381b48084b94031b48084b943814031b48084b94381b48084b94031b48084b943814031b48084b94381b48084b9b480 box11663_15_gram4_run0_eq (box11663_15_gram4_run32_eq)

private def box11663_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram4_run32 0 0 0 11 (42578978739492) false).map Grid.toRows)
private def box11663_15_gram4_left : Option (Grid 12) := box11663_15_gram4_leftRows.map Grid.ofRows
private theorem box11663_15_gram4_left_eq : splitChild? row11663Orientation.signs box11663_15_gram4_run32 0 0 0 11 (42578978739492) false = box11663_15_gram4_left := by decide +kernel

private def box11663_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram4_run32 0 0 0 11 (42578978739492) true).map Grid.toRows)
private def box11663_15_gram4_right : Option (Grid 12) := box11663_15_gram4_rightRows.map Grid.ofRows
private theorem box11663_15_gram4_right_eq : splitChild? row11663Orientation.signs box11663_15_gram4_run32 0 0 0 11 (42578978739492) true = box11663_15_gram4_right := by decide +kernel

private def box11663_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram4_left.bind (run row11663Orientation.signs 2 0xb830b310))).map Grid.toRows)
private def box11663_15_gram5_run0 : Option (Grid 12) := box11663_15_gram5_run0Rows.map Grid.ofRows
private theorem box11663_15_gram5_run0_eq : (box11663_15_gram4_left.bind (run row11663Orientation.signs 2 0xb830b310)) = box11663_15_gram5_run0 := by decide +kernel

private theorem box11663_15_gram5_run : box11663_15_gram4_left.bind (run row11663Orientation.signs 2 0xb830b310) = box11663_15_gram5_run0 :=
  box11663_15_gram5_run0_eq

def box11663_15_gram5 : Tree 12 := .close 2 0xb830b310
private theorem box11663_15_gram5_checked : box11663_15_gram5.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram5_run (by decide +kernel)

private def box11663_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram4_right.bind (run row11663Orientation.signs 5 0x843181b991b881b3b130))).map Grid.toRows)
private def box11663_15_gram6_run0 : Option (Grid 12) := box11663_15_gram6_run0Rows.map Grid.ofRows
private theorem box11663_15_gram6_run0_eq : (box11663_15_gram4_right.bind (run row11663Orientation.signs 5 0x843181b991b881b3b130)) = box11663_15_gram6_run0 := by decide +kernel

private theorem box11663_15_gram6_run : box11663_15_gram4_right.bind (run row11663Orientation.signs 5 0x843181b991b881b3b130) = box11663_15_gram6_run0 :=
  box11663_15_gram6_run0_eq

def box11663_15_gram6 : Tree 12 := .close 5 0x843181b991b881b3b130
private theorem box11663_15_gram6_checked : box11663_15_gram6.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram6_run (by decide +kernel)

def box11663_15_gram4 : Tree 12 := .split 36 0xb194b48084b94031b480438140318143438184b9918481434381b48084b94031b48084b943814031b48084b94381b48084b94031b48084b943814031b48084b94381b48084b9b480 0 11 (42578978739492) box11663_15_gram5 box11663_15_gram6
private theorem box11663_15_gram4_checked : box11663_15_gram4.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram4_run box11663_15_gram4_left_eq box11663_15_gram4_right_eq box11663_15_gram5_checked box11663_15_gram6_checked

def box11663_15_gram2 : Tree 12 := .split 5 0x81b3b13084b9b380b083 8 11 (-149836890147327) box11663_15_gram3 box11663_15_gram4
private theorem box11663_15_gram2_checked : box11663_15_gram2.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram2_run box11663_15_gram2_left_eq box11663_15_gram2_right_eq box11663_15_gram3_checked box11663_15_gram4_checked

private theorem box11663_15_gram7_run : box11663_15_gram1_right.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram1_right :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram1_right

private def box11663_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram1_right 0 0 0 11 (8002309846043) false).map Grid.toRows)
private def box11663_15_gram7_left : Option (Grid 12) := box11663_15_gram7_leftRows.map Grid.ofRows
private theorem box11663_15_gram7_left_eq : splitChild? row11663Orientation.signs box11663_15_gram1_right 0 0 0 11 (8002309846043) false = box11663_15_gram7_left := by decide +kernel

private def box11663_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram1_right 0 0 0 11 (8002309846043) true).map Grid.toRows)
private def box11663_15_gram7_right : Option (Grid 12) := box11663_15_gram7_rightRows.map Grid.ofRows
private theorem box11663_15_gram7_right_eq : splitChild? row11663Orientation.signs box11663_15_gram1_right 0 0 0 11 (8002309846043) true = box11663_15_gram7_right := by decide +kernel

private def box11663_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram7_left.bind (run row11663Orientation.signs 2 0xb86096b8))).map Grid.toRows)
private def box11663_15_gram8_run0 : Option (Grid 12) := box11663_15_gram8_run0Rows.map Grid.ofRows
private theorem box11663_15_gram8_run0_eq : (box11663_15_gram7_left.bind (run row11663Orientation.signs 2 0xb86096b8)) = box11663_15_gram8_run0 := by decide +kernel

private theorem box11663_15_gram8_run : box11663_15_gram7_left.bind (run row11663Orientation.signs 2 0xb86096b8) = box11663_15_gram8_run0 :=
  box11663_15_gram8_run0_eq

private def box11663_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram8_run0 0 0 8 11 (-75160961013414) false).map Grid.toRows)
private def box11663_15_gram8_left : Option (Grid 12) := box11663_15_gram8_leftRows.map Grid.ofRows
private theorem box11663_15_gram8_left_eq : splitChild? row11663Orientation.signs box11663_15_gram8_run0 0 0 8 11 (-75160961013414) false = box11663_15_gram8_left := by decide +kernel

private def box11663_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram8_run0 0 0 8 11 (-75160961013414) true).map Grid.toRows)
private def box11663_15_gram8_right : Option (Grid 12) := box11663_15_gram8_rightRows.map Grid.ofRows
private theorem box11663_15_gram8_right_eq : splitChild? row11663Orientation.signs box11663_15_gram8_run0 0 0 8 11 (-75160961013414) true = box11663_15_gram8_right := by decide +kernel

private def box11663_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram8_left.bind (run row11663Orientation.signs 17 0xb031b1949183b480b3809380813084b981b380b3b480b13084b990b660b3b083b380))).map Grid.toRows)
private def box11663_15_gram9_run0 : Option (Grid 12) := box11663_15_gram9_run0Rows.map Grid.ofRows
private theorem box11663_15_gram9_run0_eq : (box11663_15_gram8_left.bind (run row11663Orientation.signs 17 0xb031b1949183b480b3809380813084b981b380b3b480b13084b990b660b3b083b380)) = box11663_15_gram9_run0 := by decide +kernel

private theorem box11663_15_gram9_run : box11663_15_gram8_left.bind (run row11663Orientation.signs 17 0xb031b1949183b480b3809380813084b981b380b3b480b13084b990b660b3b083b380) = box11663_15_gram9_run0 :=
  box11663_15_gram9_run0_eq

def box11663_15_gram9 : Tree 12 := .close 17 0xb031b1949183b480b3809380813084b981b380b3b480b13084b990b660b3b083b380
private theorem box11663_15_gram9_checked : box11663_15_gram9.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram9_run (by decide +kernel)

private def box11663_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram8_right.bind (run row11663Orientation.signs 18 0x84b084b9b0834031b480431084b940b8b89680b3b083b480b38084b996b8b89696b8b480))).map Grid.toRows)
private def box11663_15_gram10_run0 : Option (Grid 12) := box11663_15_gram10_run0Rows.map Grid.ofRows
private theorem box11663_15_gram10_run0_eq : (box11663_15_gram8_right.bind (run row11663Orientation.signs 18 0x84b084b9b0834031b480431084b940b8b89680b3b083b480b38084b996b8b89696b8b480)) = box11663_15_gram10_run0 := by decide +kernel

private theorem box11663_15_gram10_run : box11663_15_gram8_right.bind (run row11663Orientation.signs 18 0x84b084b9b0834031b480431084b940b8b89680b3b083b480b38084b996b8b89696b8b480) = box11663_15_gram10_run0 :=
  box11663_15_gram10_run0_eq

def box11663_15_gram10 : Tree 12 := .close 18 0x84b084b9b0834031b480431084b940b8b89680b3b083b480b38084b996b8b89696b8b480
private theorem box11663_15_gram10_checked : box11663_15_gram10.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram10_run (by decide +kernel)

def box11663_15_gram8 : Tree 12 := .split 2 0xb86096b8 8 11 (-75160961013414) box11663_15_gram9 box11663_15_gram10
private theorem box11663_15_gram8_checked : box11663_15_gram8.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram8_run box11663_15_gram8_left_eq box11663_15_gram8_right_eq box11663_15_gram9_checked box11663_15_gram10_checked

private theorem box11663_15_gram11_run : box11663_15_gram7_right.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram7_right :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram7_right

private def box11663_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram7_right 0 0 3 11 (92028432528125) false).map Grid.toRows)
private def box11663_15_gram11_left : Option (Grid 12) := box11663_15_gram11_leftRows.map Grid.ofRows
private theorem box11663_15_gram11_left_eq : splitChild? row11663Orientation.signs box11663_15_gram7_right 0 0 3 11 (92028432528125) false = box11663_15_gram11_left := by decide +kernel

private def box11663_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram7_right 0 0 3 11 (92028432528125) true).map Grid.toRows)
private def box11663_15_gram11_right : Option (Grid 12) := box11663_15_gram11_rightRows.map Grid.ofRows
private theorem box11663_15_gram11_right_eq : splitChild? row11663Orientation.signs box11663_15_gram7_right 0 0 3 11 (92028432528125) true = box11663_15_gram11_right := by decide +kernel

private theorem box11663_15_gram12_run : box11663_15_gram11_left.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram11_left :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram11_left

private def box11663_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram11_left 0 0 8 11 (-72610256770087) false).map Grid.toRows)
private def box11663_15_gram12_left : Option (Grid 12) := box11663_15_gram12_leftRows.map Grid.ofRows
private theorem box11663_15_gram12_left_eq : splitChild? row11663Orientation.signs box11663_15_gram11_left 0 0 8 11 (-72610256770087) false = box11663_15_gram12_left := by decide +kernel

private def box11663_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram11_left 0 0 8 11 (-72610256770087) true).map Grid.toRows)
private def box11663_15_gram12_right : Option (Grid 12) := box11663_15_gram12_rightRows.map Grid.ofRows
private theorem box11663_15_gram12_right_eq : splitChild? row11663Orientation.signs box11663_15_gram11_left 0 0 8 11 (-72610256770087) true = box11663_15_gram12_right := by decide +kernel

private def box11663_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram12_left.bind (run row11663Orientation.signs 2 0x84b996b8))).map Grid.toRows)
private def box11663_15_gram13_run0 : Option (Grid 12) := box11663_15_gram13_run0Rows.map Grid.ofRows
private theorem box11663_15_gram13_run0_eq : (box11663_15_gram12_left.bind (run row11663Orientation.signs 2 0x84b996b8)) = box11663_15_gram13_run0 := by decide +kernel

private theorem box11663_15_gram13_run : box11663_15_gram12_left.bind (run row11663Orientation.signs 2 0x84b996b8) = box11663_15_gram13_run0 :=
  box11663_15_gram13_run0_eq

private def box11663_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram13_run0 0 0 0 11 (41618401146609) false).map Grid.toRows)
private def box11663_15_gram13_left : Option (Grid 12) := box11663_15_gram13_leftRows.map Grid.ofRows
private theorem box11663_15_gram13_left_eq : splitChild? row11663Orientation.signs box11663_15_gram13_run0 0 0 0 11 (41618401146609) false = box11663_15_gram13_left := by decide +kernel

private def box11663_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram13_run0 0 0 0 11 (41618401146609) true).map Grid.toRows)
private def box11663_15_gram13_right : Option (Grid 12) := box11663_15_gram13_rightRows.map Grid.ofRows
private theorem box11663_15_gram13_right_eq : splitChild? row11663Orientation.signs box11663_15_gram13_run0 0 0 0 11 (41618401146609) true = box11663_15_gram13_right := by decide +kernel

private def box11663_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram13_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_15_gram14_run0 : Option (Grid 12) := box11663_15_gram14_run0Rows.map Grid.ofRows
private theorem box11663_15_gram14_run0_eq : (box11663_15_gram13_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_15_gram14_run0 := by decide +kernel

private theorem box11663_15_gram14_run : box11663_15_gram13_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_15_gram14_run0 :=
  box11663_15_gram14_run0_eq

private def box11663_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram14_run0 0 0 3 11 (60952402240863) false).map Grid.toRows)
private def box11663_15_gram14_left : Option (Grid 12) := box11663_15_gram14_leftRows.map Grid.ofRows
private theorem box11663_15_gram14_left_eq : splitChild? row11663Orientation.signs box11663_15_gram14_run0 0 0 3 11 (60952402240863) false = box11663_15_gram14_left := by decide +kernel

private def box11663_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram14_run0 0 0 3 11 (60952402240863) true).map Grid.toRows)
private def box11663_15_gram14_right : Option (Grid 12) := box11663_15_gram14_rightRows.map Grid.ofRows
private theorem box11663_15_gram14_right_eq : splitChild? row11663Orientation.signs box11663_15_gram14_run0 0 0 3 11 (60952402240863) true = box11663_15_gram14_right := by decide +kernel

private def box11663_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram14_left.bind (run row11663Orientation.signs 9 0x91b3938090b8619891b381b361b380b3b130))).map Grid.toRows)
private def box11663_15_gram15_run0 : Option (Grid 12) := box11663_15_gram15_run0Rows.map Grid.ofRows
private theorem box11663_15_gram15_run0_eq : (box11663_15_gram14_left.bind (run row11663Orientation.signs 9 0x91b3938090b8619891b381b361b380b3b130)) = box11663_15_gram15_run0 := by decide +kernel

private theorem box11663_15_gram15_run : box11663_15_gram14_left.bind (run row11663Orientation.signs 9 0x91b3938090b8619891b381b361b380b3b130) = box11663_15_gram15_run0 :=
  box11663_15_gram15_run0_eq

private def box11663_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram15_run0 0 0 8 11 (-93977199178330) false).map Grid.toRows)
private def box11663_15_gram15_left : Option (Grid 12) := box11663_15_gram15_leftRows.map Grid.ofRows
private theorem box11663_15_gram15_left_eq : splitChild? row11663Orientation.signs box11663_15_gram15_run0 0 0 8 11 (-93977199178330) false = box11663_15_gram15_left := by decide +kernel

private def box11663_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram15_run0 0 0 8 11 (-93977199178330) true).map Grid.toRows)
private def box11663_15_gram15_right : Option (Grid 12) := box11663_15_gram15_rightRows.map Grid.ofRows
private theorem box11663_15_gram15_right_eq : splitChild? row11663Orientation.signs box11663_15_gram15_run0 0 0 8 11 (-93977199178330) true = box11663_15_gram15_right := by decide +kernel

private def box11663_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram15_left.bind (run row11663Orientation.signs 12 0x81b991b891b6b1949183b480938084b996b890b8619881b3))).map Grid.toRows)
private def box11663_15_gram16_run0 : Option (Grid 12) := box11663_15_gram16_run0Rows.map Grid.ofRows
private theorem box11663_15_gram16_run0_eq : (box11663_15_gram15_left.bind (run row11663Orientation.signs 12 0x81b991b891b6b1949183b480938084b996b890b8619881b3)) = box11663_15_gram16_run0 := by decide +kernel

private theorem box11663_15_gram16_run : box11663_15_gram15_left.bind (run row11663Orientation.signs 12 0x81b991b891b6b1949183b480938084b996b890b8619881b3) = box11663_15_gram16_run0 :=
  box11663_15_gram16_run0_eq

def box11663_15_gram16 : Tree 12 := .close 12 0x81b991b891b6b1949183b480938084b996b890b8619881b3
private theorem box11663_15_gram16_checked : box11663_15_gram16.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram16_run (by decide +kernel)

private def box11663_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram15_right.bind (run row11663Orientation.signs 17 0xb194b48084b940b891b6b194b48084b99183b48084b993b6b48084b996b880b3b480))).map Grid.toRows)
private def box11663_15_gram17_run0 : Option (Grid 12) := box11663_15_gram17_run0Rows.map Grid.ofRows
private theorem box11663_15_gram17_run0_eq : (box11663_15_gram15_right.bind (run row11663Orientation.signs 17 0xb194b48084b940b891b6b194b48084b99183b48084b993b6b48084b996b880b3b480)) = box11663_15_gram17_run0 := by decide +kernel

private theorem box11663_15_gram17_run : box11663_15_gram15_right.bind (run row11663Orientation.signs 17 0xb194b48084b940b891b6b194b48084b99183b48084b993b6b48084b996b880b3b480) = box11663_15_gram17_run0 :=
  box11663_15_gram17_run0_eq

def box11663_15_gram17 : Tree 12 := .close 17 0xb194b48084b940b891b6b194b48084b99183b48084b993b6b48084b996b880b3b480
private theorem box11663_15_gram17_checked : box11663_15_gram17.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram17_run (by decide +kernel)

def box11663_15_gram15 : Tree 12 := .split 9 0x91b3938090b8619891b381b361b380b3b130 8 11 (-93977199178330) box11663_15_gram16 box11663_15_gram17
private theorem box11663_15_gram15_checked : box11663_15_gram15.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram15_run box11663_15_gram15_left_eq box11663_15_gram15_right_eq box11663_15_gram16_checked box11663_15_gram17_checked

private def box11663_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram14_right.bind (run row11663Orientation.signs 22 0x761061b996b8b1986198918370839380b830b130813093b890b887b376b381b380b370b360b3b083b830b130))).map Grid.toRows)
private def box11663_15_gram18_run0 : Option (Grid 12) := box11663_15_gram18_run0Rows.map Grid.ofRows
private theorem box11663_15_gram18_run0_eq : (box11663_15_gram14_right.bind (run row11663Orientation.signs 22 0x761061b996b8b1986198918370839380b830b130813093b890b887b376b381b380b370b360b3b083b830b130)) = box11663_15_gram18_run0 := by decide +kernel

private theorem box11663_15_gram18_run : box11663_15_gram14_right.bind (run row11663Orientation.signs 22 0x761061b996b8b1986198918370839380b830b130813093b890b887b376b381b380b370b360b3b083b830b130) = box11663_15_gram18_run0 :=
  box11663_15_gram18_run0_eq

def box11663_15_gram18 : Tree 12 := .close 22 0x761061b996b8b1986198918370839380b830b130813093b890b887b376b381b380b370b360b3b083b830b130
private theorem box11663_15_gram18_checked : box11663_15_gram18.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram18_run (by decide +kernel)

def box11663_15_gram14 : Tree 12 := .split 1 0x90b6 3 11 (60952402240863) box11663_15_gram15 box11663_15_gram18
private theorem box11663_15_gram14_checked : box11663_15_gram14.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram14_run box11663_15_gram14_left_eq box11663_15_gram14_right_eq box11663_15_gram15_checked box11663_15_gram18_checked

private def box11663_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram13_right.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_15_gram19_run0 : Option (Grid 12) := box11663_15_gram19_run0Rows.map Grid.ofRows
private theorem box11663_15_gram19_run0_eq : (box11663_15_gram13_right.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_15_gram19_run0 := by decide +kernel

private theorem box11663_15_gram19_run : box11663_15_gram13_right.bind (run row11663Orientation.signs 1 0x90b6) = box11663_15_gram19_run0 :=
  box11663_15_gram19_run0_eq

private def box11663_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram19_run0 0 0 3 11 (60952402240863) false).map Grid.toRows)
private def box11663_15_gram19_left : Option (Grid 12) := box11663_15_gram19_leftRows.map Grid.ofRows
private theorem box11663_15_gram19_left_eq : splitChild? row11663Orientation.signs box11663_15_gram19_run0 0 0 3 11 (60952402240863) false = box11663_15_gram19_left := by decide +kernel

private def box11663_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram19_run0 0 0 3 11 (60952402240863) true).map Grid.toRows)
private def box11663_15_gram19_right : Option (Grid 12) := box11663_15_gram19_rightRows.map Grid.ofRows
private theorem box11663_15_gram19_right_eq : splitChild? row11663Orientation.signs box11663_15_gram19_run0 0 0 3 11 (60952402240863) true = box11663_15_gram19_right := by decide +kernel

private def box11663_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram19_left.bind (run row11663Orientation.signs 2 0x61b3b130))).map Grid.toRows)
private def box11663_15_gram20_run0 : Option (Grid 12) := box11663_15_gram20_run0Rows.map Grid.ofRows
private theorem box11663_15_gram20_run0_eq : (box11663_15_gram19_left.bind (run row11663Orientation.signs 2 0x61b3b130)) = box11663_15_gram20_run0 := by decide +kernel

private theorem box11663_15_gram20_run : box11663_15_gram19_left.bind (run row11663Orientation.signs 2 0x61b3b130) = box11663_15_gram20_run0 :=
  box11663_15_gram20_run0_eq

private def box11663_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram20_run0 0 0 8 11 (-93977199178330) false).map Grid.toRows)
private def box11663_15_gram20_left : Option (Grid 12) := box11663_15_gram20_leftRows.map Grid.ofRows
private theorem box11663_15_gram20_left_eq : splitChild? row11663Orientation.signs box11663_15_gram20_run0 0 0 8 11 (-93977199178330) false = box11663_15_gram20_left := by decide +kernel

private def box11663_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram20_run0 0 0 8 11 (-93977199178330) true).map Grid.toRows)
private def box11663_15_gram20_right : Option (Grid 12) := box11663_15_gram20_rightRows.map Grid.ofRows
private theorem box11663_15_gram20_right_eq : splitChild? row11663Orientation.signs box11663_15_gram20_run0 0 0 8 11 (-93977199178330) true = box11663_15_gram20_right := by decide +kernel

private def box11663_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram20_left.bind (run row11663Orientation.signs 32 0x90818031813081b980b991b6b19490414031b4809130431040b890414031b480431084b940b8b48084b9b48084b99183b48084b9619893b691b0b48084b996b893b863b890b881b3))).map Grid.toRows)
private def box11663_15_gram21_run0 : Option (Grid 12) := box11663_15_gram21_run0Rows.map Grid.ofRows
private theorem box11663_15_gram21_run0_eq : (box11663_15_gram20_left.bind (run row11663Orientation.signs 32 0x90818031813081b980b991b6b19490414031b4809130431040b890414031b480431084b940b8b48084b9b48084b99183b48084b9619893b691b0b48084b996b893b863b890b881b3)) = box11663_15_gram21_run0 := by decide +kernel

private def box11663_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram21_run0.bind (run row11663Orientation.signs 4 0x90818031813081b9))).map Grid.toRows)
private def box11663_15_gram21_run32 : Option (Grid 12) := box11663_15_gram21_run32Rows.map Grid.ofRows
private theorem box11663_15_gram21_run32_eq : (box11663_15_gram21_run0.bind (run row11663Orientation.signs 4 0x90818031813081b9)) = box11663_15_gram21_run32 := by decide +kernel

private theorem box11663_15_gram21_run : box11663_15_gram20_left.bind (run row11663Orientation.signs 36 0x90818031813081b980b991b6b19490414031b4809130431040b890414031b480431084b940b8b48084b9b48084b99183b48084b9619893b691b0b48084b996b893b863b890b881b3) = box11663_15_gram21_run32 :=
  run_from_eq row11663Orientation.signs 32 4 0x90818031813081b980b991b6b19490414031b4809130431040b890414031b480431084b940b8b48084b9b48084b99183b48084b9619893b691b0b48084b996b893b863b890b881b3 box11663_15_gram21_run0_eq (box11663_15_gram21_run32_eq)

def box11663_15_gram21 : Tree 12 := .close 36 0x90818031813081b980b991b6b19490414031b4809130431040b890414031b480431084b940b8b48084b9b48084b99183b48084b9619893b691b0b48084b996b893b863b890b881b3
private theorem box11663_15_gram21_checked : box11663_15_gram21.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram21_run (by decide +kernel)

private def box11663_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram20_right.bind (run row11663Orientation.signs 6 0x93b691b096b893b863b890b8))).map Grid.toRows)
private def box11663_15_gram22_run0 : Option (Grid 12) := box11663_15_gram22_run0Rows.map Grid.ofRows
private theorem box11663_15_gram22_run0_eq : (box11663_15_gram20_right.bind (run row11663Orientation.signs 6 0x93b691b096b893b863b890b8)) = box11663_15_gram22_run0 := by decide +kernel

private theorem box11663_15_gram22_run : box11663_15_gram20_right.bind (run row11663Orientation.signs 6 0x93b691b096b893b863b890b8) = box11663_15_gram22_run0 :=
  box11663_15_gram22_run0_eq

private def box11663_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram22_run0 0 0 0 11 (58426446796892) false).map Grid.toRows)
private def box11663_15_gram22_left : Option (Grid 12) := box11663_15_gram22_leftRows.map Grid.ofRows
private theorem box11663_15_gram22_left_eq : splitChild? row11663Orientation.signs box11663_15_gram22_run0 0 0 0 11 (58426446796892) false = box11663_15_gram22_left := by decide +kernel

private def box11663_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram22_run0 0 0 0 11 (58426446796892) true).map Grid.toRows)
private def box11663_15_gram22_right : Option (Grid 12) := box11663_15_gram22_rightRows.map Grid.ofRows
private theorem box11663_15_gram22_right_eq : splitChild? row11663Orientation.signs box11663_15_gram22_run0 0 0 0 11 (58426446796892) true = box11663_15_gram22_right := by decide +kernel

private def box11663_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram22_left.bind (run row11663Orientation.signs 14 0xb19891b681b961b991b6619881b991b691309183619881b361b3b130))).map Grid.toRows)
private def box11663_15_gram23_run0 : Option (Grid 12) := box11663_15_gram23_run0Rows.map Grid.ofRows
private theorem box11663_15_gram23_run0_eq : (box11663_15_gram22_left.bind (run row11663Orientation.signs 14 0xb19891b681b961b991b6619881b991b691309183619881b361b3b130)) = box11663_15_gram23_run0 := by decide +kernel

private theorem box11663_15_gram23_run : box11663_15_gram22_left.bind (run row11663Orientation.signs 14 0xb19891b681b961b991b6619881b991b691309183619881b361b3b130) = box11663_15_gram23_run0 :=
  box11663_15_gram23_run0_eq

def box11663_15_gram23 : Tree 12 := .close 14 0xb19891b681b961b991b6619881b991b691309183619881b361b3b130
private theorem box11663_15_gram23_checked : box11663_15_gram23.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram23_run (by decide +kernel)

private def box11663_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram22_right.bind (run row11663Orientation.signs 22 0x9286b26382b032b0b26332b0b26332b0b26332b0b26332b0b26332b09183b26332b060b881b3b26332b0b130))).map Grid.toRows)
private def box11663_15_gram24_run0 : Option (Grid 12) := box11663_15_gram24_run0Rows.map Grid.ofRows
private theorem box11663_15_gram24_run0_eq : (box11663_15_gram22_right.bind (run row11663Orientation.signs 22 0x9286b26382b032b0b26332b0b26332b0b26332b0b26332b0b26332b09183b26332b060b881b3b26332b0b130)) = box11663_15_gram24_run0 := by decide +kernel

private theorem box11663_15_gram24_run : box11663_15_gram22_right.bind (run row11663Orientation.signs 22 0x9286b26382b032b0b26332b0b26332b0b26332b0b26332b0b26332b09183b26332b060b881b3b26332b0b130) = box11663_15_gram24_run0 :=
  box11663_15_gram24_run0_eq

private def box11663_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram24_run0 0 0 3 11 (45414387097232) false).map Grid.toRows)
private def box11663_15_gram24_left : Option (Grid 12) := box11663_15_gram24_leftRows.map Grid.ofRows
private theorem box11663_15_gram24_left_eq : splitChild? row11663Orientation.signs box11663_15_gram24_run0 0 0 3 11 (45414387097232) false = box11663_15_gram24_left := by decide +kernel

private def box11663_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram24_run0 0 0 3 11 (45414387097232) true).map Grid.toRows)
private def box11663_15_gram24_right : Option (Grid 12) := box11663_15_gram24_rightRows.map Grid.ofRows
private theorem box11663_15_gram24_right_eq : splitChild? row11663Orientation.signs box11663_15_gram24_run0 0 0 3 11 (45414387097232) true = box11663_15_gram24_right := by decide +kernel

private def box11663_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram24_left.bind (run row11663Orientation.signs 19 0x61b9b19881939183613232b0213081b993b863b891b681b3b2639132613232b061b0b1302130))).map Grid.toRows)
private def box11663_15_gram25_run0 : Option (Grid 12) := box11663_15_gram25_run0Rows.map Grid.ofRows
private theorem box11663_15_gram25_run0_eq : (box11663_15_gram24_left.bind (run row11663Orientation.signs 19 0x61b9b19881939183613232b0213081b993b863b891b681b3b2639132613232b061b0b1302130)) = box11663_15_gram25_run0 := by decide +kernel

private theorem box11663_15_gram25_run : box11663_15_gram24_left.bind (run row11663Orientation.signs 19 0x61b9b19881939183613232b0213081b993b863b891b681b3b2639132613232b061b0b1302130) = box11663_15_gram25_run0 :=
  box11663_15_gram25_run0_eq

def box11663_15_gram25 : Tree 12 := .close 19 0x61b9b19881939183613232b0213081b993b863b891b681b3b2639132613232b061b0b1302130
private theorem box11663_15_gram25_checked : box11663_15_gram25.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram25_run (by decide +kernel)

private def box11663_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram24_right.bind (run row11663Orientation.signs 11 0x81b9918381b993b891b681b361b3913261b0b1302130))).map Grid.toRows)
private def box11663_15_gram26_run0 : Option (Grid 12) := box11663_15_gram26_run0Rows.map Grid.ofRows
private theorem box11663_15_gram26_run0_eq : (box11663_15_gram24_right.bind (run row11663Orientation.signs 11 0x81b9918381b993b891b681b361b3913261b0b1302130)) = box11663_15_gram26_run0 := by decide +kernel

private theorem box11663_15_gram26_run : box11663_15_gram24_right.bind (run row11663Orientation.signs 11 0x81b9918381b993b891b681b361b3913261b0b1302130) = box11663_15_gram26_run0 :=
  box11663_15_gram26_run0_eq

def box11663_15_gram26 : Tree 12 := .close 11 0x81b9918381b993b891b681b361b3913261b0b1302130
private theorem box11663_15_gram26_checked : box11663_15_gram26.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram26_run (by decide +kernel)

def box11663_15_gram24 : Tree 12 := .split 22 0x9286b26382b032b0b26332b0b26332b0b26332b0b26332b0b26332b09183b26332b060b881b3b26332b0b130 3 11 (45414387097232) box11663_15_gram25 box11663_15_gram26
private theorem box11663_15_gram24_checked : box11663_15_gram24.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram24_run box11663_15_gram24_left_eq box11663_15_gram24_right_eq box11663_15_gram25_checked box11663_15_gram26_checked

def box11663_15_gram22 : Tree 12 := .split 6 0x93b691b096b893b863b890b8 0 11 (58426446796892) box11663_15_gram23 box11663_15_gram24
private theorem box11663_15_gram22_checked : box11663_15_gram22.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram22_run box11663_15_gram22_left_eq box11663_15_gram22_right_eq box11663_15_gram23_checked box11663_15_gram24_checked

def box11663_15_gram20 : Tree 12 := .split 2 0x61b3b130 8 11 (-93977199178330) box11663_15_gram21 box11663_15_gram22
private theorem box11663_15_gram20_checked : box11663_15_gram20.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram20_run box11663_15_gram20_left_eq box11663_15_gram20_right_eq box11663_15_gram21_checked box11663_15_gram22_checked

private def box11663_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram19_right.bind (run row11663Orientation.signs 3 0x81b361b3b130))).map Grid.toRows)
private def box11663_15_gram27_run0 : Option (Grid 12) := box11663_15_gram27_run0Rows.map Grid.ofRows
private theorem box11663_15_gram27_run0_eq : (box11663_15_gram19_right.bind (run row11663Orientation.signs 3 0x81b361b3b130)) = box11663_15_gram27_run0 := by decide +kernel

private theorem box11663_15_gram27_run : box11663_15_gram19_right.bind (run row11663Orientation.signs 3 0x81b361b3b130) = box11663_15_gram27_run0 :=
  box11663_15_gram27_run0_eq

private def box11663_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram27_run0 0 0 8 11 (-93977199178330) false).map Grid.toRows)
private def box11663_15_gram27_left : Option (Grid 12) := box11663_15_gram27_leftRows.map Grid.ofRows
private theorem box11663_15_gram27_left_eq : splitChild? row11663Orientation.signs box11663_15_gram27_run0 0 0 8 11 (-93977199178330) false = box11663_15_gram27_left := by decide +kernel

private def box11663_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram27_run0 0 0 8 11 (-93977199178330) true).map Grid.toRows)
private def box11663_15_gram27_right : Option (Grid 12) := box11663_15_gram27_rightRows.map Grid.ofRows
private theorem box11663_15_gram27_right_eq : splitChild? row11663Orientation.signs box11663_15_gram27_run0 0 0 8 11 (-93977199178330) true = box11663_15_gram27_right := by decide +kernel

private def box11663_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram27_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891b66198918396b881b3))).map Grid.toRows)
private def box11663_15_gram28_run0 : Option (Grid 12) := box11663_15_gram28_run0Rows.map Grid.ofRows
private theorem box11663_15_gram28_run0_eq : (box11663_15_gram27_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891b66198918396b881b3)) = box11663_15_gram28_run0 := by decide +kernel

private theorem box11663_15_gram28_run : box11663_15_gram27_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891b66198918396b881b3) = box11663_15_gram28_run0 :=
  box11663_15_gram28_run0_eq

def box11663_15_gram28 : Tree 12 := .close 8 0x81b991b8b19891b66198918396b881b3
private theorem box11663_15_gram28_checked : box11663_15_gram28.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram28_run (by decide +kernel)

private def box11663_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram27_right.bind (run row11663Orientation.signs 32 0x40b84031b480431084b940b8b48084b9b48084b94031b48084b943914031b480938091304391903140319380913043919031938091309031938091309031938091b6903161989183938096b893b890b880b3))).map Grid.toRows)
private def box11663_15_gram29_run0 : Option (Grid 12) := box11663_15_gram29_run0Rows.map Grid.ofRows
private theorem box11663_15_gram29_run0_eq : (box11663_15_gram27_right.bind (run row11663Orientation.signs 32 0x40b84031b480431084b940b8b48084b9b48084b94031b48084b943914031b480938091304391903140319380913043919031938091309031938091309031938091b6903161989183938096b893b890b880b3)) = box11663_15_gram29_run0 := by decide +kernel

private def box11663_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram29_run0.bind (run row11663Orientation.signs 9 0x40b84031b480431084b940b8b48084b9b480))).map Grid.toRows)
private def box11663_15_gram29_run32 : Option (Grid 12) := box11663_15_gram29_run32Rows.map Grid.ofRows
private theorem box11663_15_gram29_run32_eq : (box11663_15_gram29_run0.bind (run row11663Orientation.signs 9 0x40b84031b480431084b940b8b48084b9b480)) = box11663_15_gram29_run32 := by decide +kernel

private theorem box11663_15_gram29_run : box11663_15_gram27_right.bind (run row11663Orientation.signs 41 0x40b84031b480431084b940b8b48084b9b48084b94031b48084b943914031b480938091304391903140319380913043919031938091309031938091309031938091b6903161989183938096b893b890b880b3) = box11663_15_gram29_run32 :=
  run_from_eq row11663Orientation.signs 32 9 0x40b84031b480431084b940b8b48084b9b48084b94031b48084b943914031b480938091304391903140319380913043919031938091309031938091309031938091b6903161989183938096b893b890b880b3 box11663_15_gram29_run0_eq (box11663_15_gram29_run32_eq)

private def box11663_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram29_run32 0 0 0 11 (58426446796892) false).map Grid.toRows)
private def box11663_15_gram29_left : Option (Grid 12) := box11663_15_gram29_leftRows.map Grid.ofRows
private theorem box11663_15_gram29_left_eq : splitChild? row11663Orientation.signs box11663_15_gram29_run32 0 0 0 11 (58426446796892) false = box11663_15_gram29_left := by decide +kernel

private def box11663_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram29_run32 0 0 0 11 (58426446796892) true).map Grid.toRows)
private def box11663_15_gram29_right : Option (Grid 12) := box11663_15_gram29_rightRows.map Grid.ofRows
private theorem box11663_15_gram29_right_eq : splitChild? row11663Orientation.signs box11663_15_gram29_run32 0 0 0 11 (58426446796892) true = box11663_15_gram29_right := by decide +kernel

private def box11663_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram29_left.bind (run row11663Orientation.signs 5 0xb09880b3904140314310))).map Grid.toRows)
private def box11663_15_gram30_run0 : Option (Grid 12) := box11663_15_gram30_run0Rows.map Grid.ofRows
private theorem box11663_15_gram30_run0_eq : (box11663_15_gram29_left.bind (run row11663Orientation.signs 5 0xb09880b3904140314310)) = box11663_15_gram30_run0 := by decide +kernel

private theorem box11663_15_gram30_run : box11663_15_gram29_left.bind (run row11663Orientation.signs 5 0xb09880b3904140314310) = box11663_15_gram30_run0 :=
  box11663_15_gram30_run0_eq

def box11663_15_gram30 : Tree 12 := .close 5 0xb09880b3904140314310
private theorem box11663_15_gram30_checked : box11663_15_gram30.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram30_run (by decide +kernel)

private def box11663_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram29_right.bind (run row11663Orientation.signs 4 0x80b9904140314310))).map Grid.toRows)
private def box11663_15_gram31_run0 : Option (Grid 12) := box11663_15_gram31_run0Rows.map Grid.ofRows
private theorem box11663_15_gram31_run0_eq : (box11663_15_gram29_right.bind (run row11663Orientation.signs 4 0x80b9904140314310)) = box11663_15_gram31_run0 := by decide +kernel

private theorem box11663_15_gram31_run : box11663_15_gram29_right.bind (run row11663Orientation.signs 4 0x80b9904140314310) = box11663_15_gram31_run0 :=
  box11663_15_gram31_run0_eq

def box11663_15_gram31 : Tree 12 := .close 4 0x80b9904140314310
private theorem box11663_15_gram31_checked : box11663_15_gram31.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram31_run (by decide +kernel)

def box11663_15_gram29 : Tree 12 := .split 41 0x40b84031b480431084b940b8b48084b9b48084b94031b48084b943914031b480938091304391903140319380913043919031938091309031938091309031938091b6903161989183938096b893b890b880b3 0 11 (58426446796892) box11663_15_gram30 box11663_15_gram31
private theorem box11663_15_gram29_checked : box11663_15_gram29.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram29_run box11663_15_gram29_left_eq box11663_15_gram29_right_eq box11663_15_gram30_checked box11663_15_gram31_checked

def box11663_15_gram27 : Tree 12 := .split 3 0x81b361b3b130 8 11 (-93977199178330) box11663_15_gram28 box11663_15_gram29
private theorem box11663_15_gram27_checked : box11663_15_gram27.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram27_run box11663_15_gram27_left_eq box11663_15_gram27_right_eq box11663_15_gram28_checked box11663_15_gram29_checked

def box11663_15_gram19 : Tree 12 := .split 1 0x90b6 3 11 (60952402240863) box11663_15_gram20 box11663_15_gram27
private theorem box11663_15_gram19_checked : box11663_15_gram19.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram19_run box11663_15_gram19_left_eq box11663_15_gram19_right_eq box11663_15_gram20_checked box11663_15_gram27_checked

def box11663_15_gram13 : Tree 12 := .split 2 0x84b996b8 0 11 (41618401146609) box11663_15_gram14 box11663_15_gram19
private theorem box11663_15_gram13_checked : box11663_15_gram13.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram13_run box11663_15_gram13_left_eq box11663_15_gram13_right_eq box11663_15_gram14_checked box11663_15_gram19_checked

private def box11663_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram12_right.bind (run row11663Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box11663_15_gram32_run0 : Option (Grid 12) := box11663_15_gram32_run0Rows.map Grid.ofRows
private theorem box11663_15_gram32_run0_eq : (box11663_15_gram12_right.bind (run row11663Orientation.signs 2 0x86b996b8)) = box11663_15_gram32_run0 := by decide +kernel

private theorem box11663_15_gram32_run : box11663_15_gram12_right.bind (run row11663Orientation.signs 2 0x86b996b8) = box11663_15_gram32_run0 :=
  box11663_15_gram32_run0_eq

def box11663_15_gram32 : Tree 12 := .close 2 0x86b996b8
private theorem box11663_15_gram32_checked : box11663_15_gram32.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram32_run (by decide +kernel)

def box11663_15_gram12 : Tree 12 := .split 0 0x0 8 11 (-72610256770087) box11663_15_gram13 box11663_15_gram32
private theorem box11663_15_gram12_checked : box11663_15_gram12.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram12_run box11663_15_gram12_left_eq box11663_15_gram12_right_eq box11663_15_gram13_checked box11663_15_gram32_checked

private def box11663_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram11_right.bind (run row11663Orientation.signs 10 0x8170873096b870b387637063b38063b7b083b830))).map Grid.toRows)
private def box11663_15_gram33_run0 : Option (Grid 12) := box11663_15_gram33_run0Rows.map Grid.ofRows
private theorem box11663_15_gram33_run0_eq : (box11663_15_gram11_right.bind (run row11663Orientation.signs 10 0x8170873096b870b387637063b38063b7b083b830)) = box11663_15_gram33_run0 := by decide +kernel

private theorem box11663_15_gram33_run : box11663_15_gram11_right.bind (run row11663Orientation.signs 10 0x8170873096b870b387637063b38063b7b083b830) = box11663_15_gram33_run0 :=
  box11663_15_gram33_run0_eq

private def box11663_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram33_run0 0 0 8 11 (-61770244565053) false).map Grid.toRows)
private def box11663_15_gram33_left : Option (Grid 12) := box11663_15_gram33_leftRows.map Grid.ofRows
private theorem box11663_15_gram33_left_eq : splitChild? row11663Orientation.signs box11663_15_gram33_run0 0 0 8 11 (-61770244565053) false = box11663_15_gram33_left := by decide +kernel

private def box11663_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram33_run0 0 0 8 11 (-61770244565053) true).map Grid.toRows)
private def box11663_15_gram33_right : Option (Grid 12) := box11663_15_gram33_rightRows.map Grid.ofRows
private theorem box11663_15_gram33_right_eq : splitChild? row11663Orientation.signs box11663_15_gram33_run0 0 0 8 11 (-61770244565053) true = box11663_15_gram33_right := by decide +kernel

private def box11663_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram33_left.bind (run row11663Orientation.signs 32 0x631061b9b198609891b690b680b360b3903163b0b38093806170b830b1309130813096b893b890b86198609890b680b370b360b3918371839083708387b076b0b3809380b830813093b890b680b370b360b3b083b380))).map Grid.toRows)
private def box11663_15_gram34_run0 : Option (Grid 12) := box11663_15_gram34_run0Rows.map Grid.ofRows
private theorem box11663_15_gram34_run0_eq : (box11663_15_gram33_left.bind (run row11663Orientation.signs 32 0x631061b9b198609891b690b680b360b3903163b0b38093806170b830b1309130813096b893b890b86198609890b680b370b360b3918371839083708387b076b0b3809380b830813093b890b680b370b360b3b083b380)) = box11663_15_gram34_run0 := by decide +kernel

private def box11663_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram34_run0.bind (run row11663Orientation.signs 11 0x631061b9b198609891b690b680b360b3903163b0b380))).map Grid.toRows)
private def box11663_15_gram34_run32 : Option (Grid 12) := box11663_15_gram34_run32Rows.map Grid.ofRows
private theorem box11663_15_gram34_run32_eq : (box11663_15_gram34_run0.bind (run row11663Orientation.signs 11 0x631061b9b198609891b690b680b360b3903163b0b380)) = box11663_15_gram34_run32 := by decide +kernel

private theorem box11663_15_gram34_run : box11663_15_gram33_left.bind (run row11663Orientation.signs 43 0x631061b9b198609891b690b680b360b3903163b0b38093806170b830b1309130813096b893b890b86198609890b680b370b360b3918371839083708387b076b0b3809380b830813093b890b680b370b360b3b083b380) = box11663_15_gram34_run32 :=
  run_from_eq row11663Orientation.signs 32 11 0x631061b9b198609891b690b680b360b3903163b0b38093806170b830b1309130813096b893b890b86198609890b680b370b360b3918371839083708387b076b0b3809380b830813093b890b680b370b360b3b083b380 box11663_15_gram34_run0_eq (box11663_15_gram34_run32_eq)

def box11663_15_gram34 : Tree 12 := .close 43 0x631061b9b198609891b690b680b360b3903163b0b38093806170b830b1309130813096b893b890b86198609890b680b370b360b3918371839083708387b076b0b3809380b830813093b890b680b370b360b3b083b380
private theorem box11663_15_gram34_checked : box11663_15_gram34.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram34_run (by decide +kernel)

private def box11663_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram33_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_15_gram35_run0 : Option (Grid 12) := box11663_15_gram35_run0Rows.map Grid.ofRows
private theorem box11663_15_gram35_run0_eq : (box11663_15_gram33_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_15_gram35_run0 := by decide +kernel

private theorem box11663_15_gram35_run : box11663_15_gram33_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_15_gram35_run0 :=
  box11663_15_gram35_run0_eq

def box11663_15_gram35 : Tree 12 := .close 1 0xb986
private theorem box11663_15_gram35_checked : box11663_15_gram35.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram35_run (by decide +kernel)

def box11663_15_gram33 : Tree 12 := .split 10 0x8170873096b870b387637063b38063b7b083b830 8 11 (-61770244565053) box11663_15_gram34 box11663_15_gram35
private theorem box11663_15_gram33_checked : box11663_15_gram33.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram33_run box11663_15_gram33_left_eq box11663_15_gram33_right_eq box11663_15_gram34_checked box11663_15_gram35_checked

def box11663_15_gram11 : Tree 12 := .split 0 0x0 3 11 (92028432528125) box11663_15_gram12 box11663_15_gram33
private theorem box11663_15_gram11_checked : box11663_15_gram11.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram11_run box11663_15_gram11_left_eq box11663_15_gram11_right_eq box11663_15_gram12_checked box11663_15_gram33_checked

def box11663_15_gram7 : Tree 12 := .split 0 0x0 0 11 (8002309846043) box11663_15_gram8 box11663_15_gram11
private theorem box11663_15_gram7_checked : box11663_15_gram7.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram7_run box11663_15_gram7_left_eq box11663_15_gram7_right_eq box11663_15_gram8_checked box11663_15_gram11_checked

def box11663_15_gram1 : Tree 12 := .split 0 0x0 8 11 (-115344141586572) box11663_15_gram2 box11663_15_gram7
theorem box11663_15_gram1_checked : box11663_15_gram1.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram1_run box11663_15_gram1_left_eq box11663_15_gram1_right_eq box11663_15_gram2_checked box11663_15_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

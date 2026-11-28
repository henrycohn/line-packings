module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box01.Bounds

/-! # Gram checks for row 11663 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_1_gram1_run : box11663_1_gram0_left.bind (run row11663Orientation.signs 0 0x0) = box11663_1_gram0_left :=
  run_from_zero row11663Orientation.signs 0 box11663_1_gram0_left

private def box11663_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram0_left 0 0 8 11 (-109046172045775) false).map Grid.toRows)
private def box11663_1_gram1_left : Option (Grid 12) := box11663_1_gram1_leftRows.map Grid.ofRows
private theorem box11663_1_gram1_left_eq : splitChild? row11663Orientation.signs box11663_1_gram0_left 0 0 8 11 (-109046172045775) false = box11663_1_gram1_left := by decide +kernel

private def box11663_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram0_left 0 0 8 11 (-109046172045775) true).map Grid.toRows)
private def box11663_1_gram1_right : Option (Grid 12) := box11663_1_gram1_rightRows.map Grid.ofRows
private theorem box11663_1_gram1_right_eq : splitChild? row11663Orientation.signs box11663_1_gram0_left 0 0 8 11 (-109046172045775) true = box11663_1_gram1_right := by decide +kernel

private def box11663_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram1_left.bind (run row11663Orientation.signs 2 0xb083b380))).map Grid.toRows)
private def box11663_1_gram2_run0 : Option (Grid 12) := box11663_1_gram2_run0Rows.map Grid.ofRows
private theorem box11663_1_gram2_run0_eq : (box11663_1_gram1_left.bind (run row11663Orientation.signs 2 0xb083b380)) = box11663_1_gram2_run0 := by decide +kernel

private theorem box11663_1_gram2_run : box11663_1_gram1_left.bind (run row11663Orientation.signs 2 0xb083b380) = box11663_1_gram2_run0 :=
  box11663_1_gram2_run0_eq

private def box11663_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram2_run0 0 0 0 11 (9271216286021) false).map Grid.toRows)
private def box11663_1_gram2_left : Option (Grid 12) := box11663_1_gram2_leftRows.map Grid.ofRows
private theorem box11663_1_gram2_left_eq : splitChild? row11663Orientation.signs box11663_1_gram2_run0 0 0 0 11 (9271216286021) false = box11663_1_gram2_left := by decide +kernel

private def box11663_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram2_run0 0 0 0 11 (9271216286021) true).map Grid.toRows)
private def box11663_1_gram2_right : Option (Grid 12) := box11663_1_gram2_rightRows.map Grid.ofRows
private theorem box11663_1_gram2_right_eq : splitChild? row11663Orientation.signs box11663_1_gram2_run0 0 0 0 11 (9271216286021) true = box11663_1_gram2_right := by decide +kernel

private def box11663_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram2_left.bind (run row11663Orientation.signs 9 0xb1989183b130813081b380b3b380b830b130))).map Grid.toRows)
private def box11663_1_gram3_run0 : Option (Grid 12) := box11663_1_gram3_run0Rows.map Grid.ofRows
private theorem box11663_1_gram3_run0_eq : (box11663_1_gram2_left.bind (run row11663Orientation.signs 9 0xb1989183b130813081b380b3b380b830b130)) = box11663_1_gram3_run0 := by decide +kernel

private theorem box11663_1_gram3_run : box11663_1_gram2_left.bind (run row11663Orientation.signs 9 0xb1989183b130813081b380b3b380b830b130) = box11663_1_gram3_run0 :=
  box11663_1_gram3_run0_eq

def box11663_1_gram3 : Tree 12 := .close 9 0xb1989183b130813081b380b3b380b830b130
private theorem box11663_1_gram3_checked : box11663_1_gram3.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram3_run (by decide +kernel)

private def box11663_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram2_right.bind (run row11663Orientation.signs 3 0x81b3b130b380))).map Grid.toRows)
private def box11663_1_gram4_run0 : Option (Grid 12) := box11663_1_gram4_run0Rows.map Grid.ofRows
private theorem box11663_1_gram4_run0_eq : (box11663_1_gram2_right.bind (run row11663Orientation.signs 3 0x81b3b130b380)) = box11663_1_gram4_run0 := by decide +kernel

private theorem box11663_1_gram4_run : box11663_1_gram2_right.bind (run row11663Orientation.signs 3 0x81b3b130b380) = box11663_1_gram4_run0 :=
  box11663_1_gram4_run0_eq

private def box11663_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram4_run0 0 0 8 11 (-143986445349157) false).map Grid.toRows)
private def box11663_1_gram4_left : Option (Grid 12) := box11663_1_gram4_leftRows.map Grid.ofRows
private theorem box11663_1_gram4_left_eq : splitChild? row11663Orientation.signs box11663_1_gram4_run0 0 0 8 11 (-143986445349157) false = box11663_1_gram4_left := by decide +kernel

private def box11663_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram4_run0 0 0 8 11 (-143986445349157) true).map Grid.toRows)
private def box11663_1_gram4_right : Option (Grid 12) := box11663_1_gram4_rightRows.map Grid.ofRows
private theorem box11663_1_gram4_right_eq : splitChild? row11663Orientation.signs box11663_1_gram4_run0 0 0 8 11 (-143986445349157) true = box11663_1_gram4_right := by decide +kernel

private def box11663_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram4_left.bind (run row11663Orientation.signs 9 0xb1989183b830b130813093ba80b3ba83b380))).map Grid.toRows)
private def box11663_1_gram5_run0 : Option (Grid 12) := box11663_1_gram5_run0Rows.map Grid.ofRows
private theorem box11663_1_gram5_run0_eq : (box11663_1_gram4_left.bind (run row11663Orientation.signs 9 0xb1989183b830b130813093ba80b3ba83b380)) = box11663_1_gram5_run0 := by decide +kernel

private theorem box11663_1_gram5_run : box11663_1_gram4_left.bind (run row11663Orientation.signs 9 0xb1989183b830b130813093ba80b3ba83b380) = box11663_1_gram5_run0 :=
  box11663_1_gram5_run0_eq

def box11663_1_gram5 : Tree 12 := .close 9 0xb1989183b830b130813093ba80b3ba83b380
private theorem box11663_1_gram5_checked : box11663_1_gram5.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram5_run (by decide +kernel)

private def box11663_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram4_right.bind (run row11663Orientation.signs 32 0x61b991b8b1986198918381b9b19881b9918381b991836132938081b990b880b6918381b991836032904132b0938090b880b6b28681b39183603282b032b0b3809380213090b880b6b2866032904182b032b0b286918382b09380613090b890b6b286603282b032b0b26096b860b8))).map Grid.toRows)
private def box11663_1_gram6_run0 : Option (Grid 12) := box11663_1_gram6_run0Rows.map Grid.ofRows
private theorem box11663_1_gram6_run0_eq : (box11663_1_gram4_right.bind (run row11663Orientation.signs 32 0x61b991b8b1986198918381b9b19881b9918381b991836132938081b990b880b6918381b991836032904132b0938090b880b6b28681b39183603282b032b0b3809380213090b880b6b2866032904182b032b0b286918382b09380613090b890b6b286603282b032b0b26096b860b8)) = box11663_1_gram6_run0 := by decide +kernel

private def box11663_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram6_run0.bind (run row11663Orientation.signs 23 0x61b991b8b1986198918381b9b19881b9918381b991836132938081b990b880b6918381b991836032904132b09380))).map Grid.toRows)
private def box11663_1_gram6_run32 : Option (Grid 12) := box11663_1_gram6_run32Rows.map Grid.ofRows
private theorem box11663_1_gram6_run32_eq : (box11663_1_gram6_run0.bind (run row11663Orientation.signs 23 0x61b991b8b1986198918381b9b19881b9918381b991836132938081b990b880b6918381b991836032904132b09380)) = box11663_1_gram6_run32 := by decide +kernel

private theorem box11663_1_gram6_run : box11663_1_gram4_right.bind (run row11663Orientation.signs 55 0x61b991b8b1986198918381b9b19881b9918381b991836132938081b990b880b6918381b991836032904132b0938090b880b6b28681b39183603282b032b0b3809380213090b880b6b2866032904182b032b0b286918382b09380613090b890b6b286603282b032b0b26096b860b8) = box11663_1_gram6_run32 :=
  run_from_eq row11663Orientation.signs 32 23 0x61b991b8b1986198918381b9b19881b9918381b991836132938081b990b880b6918381b991836032904132b0938090b880b6b28681b39183603282b032b0b3809380213090b880b6b2866032904182b032b0b286918382b09380613090b890b6b286603282b032b0b26096b860b8 box11663_1_gram6_run0_eq (box11663_1_gram6_run32_eq)

def box11663_1_gram6 : Tree 12 := .close 55 0x61b991b8b1986198918381b9b19881b9918381b991836132938081b990b880b6918381b991836032904132b0938090b880b6b28681b39183603282b032b0b3809380213090b880b6b2866032904182b032b0b286918382b09380613090b890b6b286603282b032b0b26096b860b8
private theorem box11663_1_gram6_checked : box11663_1_gram6.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram6_run (by decide +kernel)

def box11663_1_gram4 : Tree 12 := .split 3 0x81b3b130b380 8 11 (-143986445349157) box11663_1_gram5 box11663_1_gram6
private theorem box11663_1_gram4_checked : box11663_1_gram4.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram4_run box11663_1_gram4_left_eq box11663_1_gram4_right_eq box11663_1_gram5_checked box11663_1_gram6_checked

def box11663_1_gram2 : Tree 12 := .split 2 0xb083b380 0 11 (9271216286021) box11663_1_gram3 box11663_1_gram4
private theorem box11663_1_gram2_checked : box11663_1_gram2.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram2_run box11663_1_gram2_left_eq box11663_1_gram2_right_eq box11663_1_gram3_checked box11663_1_gram4_checked

private theorem box11663_1_gram7_run : box11663_1_gram1_right.bind (run row11663Orientation.signs 0 0x0) = box11663_1_gram1_right :=
  run_from_zero row11663Orientation.signs 0 box11663_1_gram1_right

private def box11663_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram1_right 0 0 0 11 (-29533066077713) false).map Grid.toRows)
private def box11663_1_gram7_left : Option (Grid 12) := box11663_1_gram7_leftRows.map Grid.ofRows
private theorem box11663_1_gram7_left_eq : splitChild? row11663Orientation.signs box11663_1_gram1_right 0 0 0 11 (-29533066077713) false = box11663_1_gram7_left := by decide +kernel

private def box11663_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram1_right 0 0 0 11 (-29533066077713) true).map Grid.toRows)
private def box11663_1_gram7_right : Option (Grid 12) := box11663_1_gram7_rightRows.map Grid.ofRows
private theorem box11663_1_gram7_right_eq : splitChild? row11663Orientation.signs box11663_1_gram1_right 0 0 0 11 (-29533066077713) true = box11663_1_gram7_right := by decide +kernel

private def box11663_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram7_left.bind (run row11663Orientation.signs 6 0x8163613096b860b3b380b860))).map Grid.toRows)
private def box11663_1_gram8_run0 : Option (Grid 12) := box11663_1_gram8_run0Rows.map Grid.ofRows
private theorem box11663_1_gram8_run0_eq : (box11663_1_gram7_left.bind (run row11663Orientation.signs 6 0x8163613096b860b3b380b860)) = box11663_1_gram8_run0 := by decide +kernel

private theorem box11663_1_gram8_run : box11663_1_gram7_left.bind (run row11663Orientation.signs 6 0x8163613096b860b3b380b860) = box11663_1_gram8_run0 :=
  box11663_1_gram8_run0_eq

private def box11663_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram8_run0 0 0 8 11 (-65691330087219) false).map Grid.toRows)
private def box11663_1_gram8_left : Option (Grid 12) := box11663_1_gram8_leftRows.map Grid.ofRows
private theorem box11663_1_gram8_left_eq : splitChild? row11663Orientation.signs box11663_1_gram8_run0 0 0 8 11 (-65691330087219) false = box11663_1_gram8_left := by decide +kernel

private def box11663_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram8_run0 0 0 8 11 (-65691330087219) true).map Grid.toRows)
private def box11663_1_gram8_right : Option (Grid 12) := box11663_1_gram8_rightRows.map Grid.ofRows
private theorem box11663_1_gram8_right_eq : splitChild? row11663Orientation.signs box11663_1_gram8_run0 0 0 8 11 (-65691330087219) true = box11663_1_gram8_right := by decide +kernel

private def box11663_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram8_left.bind (run row11663Orientation.signs 12 0x61b9b198619891839380b130813090b890b680b3b083b380))).map Grid.toRows)
private def box11663_1_gram9_run0 : Option (Grid 12) := box11663_1_gram9_run0Rows.map Grid.ofRows
private theorem box11663_1_gram9_run0_eq : (box11663_1_gram8_left.bind (run row11663Orientation.signs 12 0x61b9b198619891839380b130813090b890b680b3b083b380)) = box11663_1_gram9_run0 := by decide +kernel

private theorem box11663_1_gram9_run : box11663_1_gram8_left.bind (run row11663Orientation.signs 12 0x61b9b198619891839380b130813090b890b680b3b083b380) = box11663_1_gram9_run0 :=
  box11663_1_gram9_run0_eq

def box11663_1_gram9 : Tree 12 := .close 12 0x61b9b198619891839380b130813090b890b680b3b083b380
private theorem box11663_1_gram9_checked : box11663_1_gram9.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram9_run (by decide +kernel)

private def box11663_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram8_right.bind (run row11663Orientation.signs 24 0x903191309310918381639031613093b89183938090b860b8b89680b3b083b38096b8b896908696b890b6b89696b860b8))).map Grid.toRows)
private def box11663_1_gram10_run0 : Option (Grid 12) := box11663_1_gram10_run0Rows.map Grid.ofRows
private theorem box11663_1_gram10_run0_eq : (box11663_1_gram8_right.bind (run row11663Orientation.signs 24 0x903191309310918381639031613093b89183938090b860b8b89680b3b083b38096b8b896908696b890b6b89696b860b8)) = box11663_1_gram10_run0 := by decide +kernel

private theorem box11663_1_gram10_run : box11663_1_gram8_right.bind (run row11663Orientation.signs 24 0x903191309310918381639031613093b89183938090b860b8b89680b3b083b38096b8b896908696b890b6b89696b860b8) = box11663_1_gram10_run0 :=
  box11663_1_gram10_run0_eq

def box11663_1_gram10 : Tree 12 := .close 24 0x903191309310918381639031613093b89183938090b860b8b89680b3b083b38096b8b896908696b890b6b89696b860b8
private theorem box11663_1_gram10_checked : box11663_1_gram10.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram10_run (by decide +kernel)

def box11663_1_gram8 : Tree 12 := .split 6 0x8163613096b860b3b380b860 8 11 (-65691330087219) box11663_1_gram9 box11663_1_gram10
private theorem box11663_1_gram8_checked : box11663_1_gram8.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram8_run box11663_1_gram8_left_eq box11663_1_gram8_right_eq box11663_1_gram9_checked box11663_1_gram10_checked

private theorem box11663_1_gram11_run : box11663_1_gram7_right.bind (run row11663Orientation.signs 0 0x0) = box11663_1_gram7_right :=
  run_from_zero row11663Orientation.signs 0 box11663_1_gram7_right

private def box11663_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram7_right 0 0 3 11 (80803111831807) false).map Grid.toRows)
private def box11663_1_gram11_left : Option (Grid 12) := box11663_1_gram11_leftRows.map Grid.ofRows
private theorem box11663_1_gram11_left_eq : splitChild? row11663Orientation.signs box11663_1_gram7_right 0 0 3 11 (80803111831807) false = box11663_1_gram11_left := by decide +kernel

private def box11663_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram7_right 0 0 3 11 (80803111831807) true).map Grid.toRows)
private def box11663_1_gram11_right : Option (Grid 12) := box11663_1_gram11_rightRows.map Grid.ofRows
private theorem box11663_1_gram11_right_eq : splitChild? row11663Orientation.signs box11663_1_gram7_right 0 0 3 11 (80803111831807) true = box11663_1_gram11_right := by decide +kernel

private theorem box11663_1_gram12_run : box11663_1_gram11_left.bind (run row11663Orientation.signs 0 0x0) = box11663_1_gram11_left :=
  run_from_zero row11663Orientation.signs 0 box11663_1_gram11_left

private def box11663_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram11_left 0 0 8 11 (-61863453137708) false).map Grid.toRows)
private def box11663_1_gram12_left : Option (Grid 12) := box11663_1_gram12_leftRows.map Grid.ofRows
private theorem box11663_1_gram12_left_eq : splitChild? row11663Orientation.signs box11663_1_gram11_left 0 0 8 11 (-61863453137708) false = box11663_1_gram12_left := by decide +kernel

private def box11663_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram11_left 0 0 8 11 (-61863453137708) true).map Grid.toRows)
private def box11663_1_gram12_right : Option (Grid 12) := box11663_1_gram12_rightRows.map Grid.ofRows
private theorem box11663_1_gram12_right_eq : splitChild? row11663Orientation.signs box11663_1_gram11_left 0 0 8 11 (-61863453137708) true = box11663_1_gram12_right := by decide +kernel

private def box11663_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram12_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_1_gram13_run0 : Option (Grid 12) := box11663_1_gram13_run0Rows.map Grid.ofRows
private theorem box11663_1_gram13_run0_eq : (box11663_1_gram12_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_1_gram13_run0 := by decide +kernel

private theorem box11663_1_gram13_run : box11663_1_gram12_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_1_gram13_run0 :=
  box11663_1_gram13_run0_eq

private def box11663_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram13_run0 0 0 0 11 (9476904093969) false).map Grid.toRows)
private def box11663_1_gram13_left : Option (Grid 12) := box11663_1_gram13_leftRows.map Grid.ofRows
private theorem box11663_1_gram13_left_eq : splitChild? row11663Orientation.signs box11663_1_gram13_run0 0 0 0 11 (9476904093969) false = box11663_1_gram13_left := by decide +kernel

private def box11663_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram13_run0 0 0 0 11 (9476904093969) true).map Grid.toRows)
private def box11663_1_gram13_right : Option (Grid 12) := box11663_1_gram13_rightRows.map Grid.ofRows
private theorem box11663_1_gram13_right_eq : splitChild? row11663Orientation.signs box11663_1_gram13_run0 0 0 0 11 (9476904093969) true = box11663_1_gram13_right := by decide +kernel

private def box11663_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram13_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_1_gram14_run0 : Option (Grid 12) := box11663_1_gram14_run0Rows.map Grid.ofRows
private theorem box11663_1_gram14_run0_eq : (box11663_1_gram13_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_1_gram14_run0 := by decide +kernel

private theorem box11663_1_gram14_run : box11663_1_gram13_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_1_gram14_run0 :=
  box11663_1_gram14_run0_eq

private def box11663_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram14_run0 0 0 3 11 (47741923030723) false).map Grid.toRows)
private def box11663_1_gram14_left : Option (Grid 12) := box11663_1_gram14_leftRows.map Grid.ofRows
private theorem box11663_1_gram14_left_eq : splitChild? row11663Orientation.signs box11663_1_gram14_run0 0 0 3 11 (47741923030723) false = box11663_1_gram14_left := by decide +kernel

private def box11663_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram14_run0 0 0 3 11 (47741923030723) true).map Grid.toRows)
private def box11663_1_gram14_right : Option (Grid 12) := box11663_1_gram14_rightRows.map Grid.ofRows
private theorem box11663_1_gram14_right_eq : splitChild? row11663Orientation.signs box11663_1_gram14_run0 0 0 3 11 (47741923030723) true = box11663_1_gram14_right := by decide +kernel

private def box11663_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram14_left.bind (run row11663Orientation.signs 14 0xb0848491409190319130931090319183813090b893b681b380b3b130))).map Grid.toRows)
private def box11663_1_gram15_run0 : Option (Grid 12) := box11663_1_gram15_run0Rows.map Grid.ofRows
private theorem box11663_1_gram15_run0_eq : (box11663_1_gram14_left.bind (run row11663Orientation.signs 14 0xb0848491409190319130931090319183813090b893b681b380b3b130)) = box11663_1_gram15_run0 := by decide +kernel

private theorem box11663_1_gram15_run : box11663_1_gram14_left.bind (run row11663Orientation.signs 14 0xb0848491409190319130931090319183813090b893b681b380b3b130) = box11663_1_gram15_run0 :=
  box11663_1_gram15_run0_eq

def box11663_1_gram15 : Tree 12 := .close 14 0xb0848491409190319130931090319183813090b893b681b380b3b130
private theorem box11663_1_gram15_checked : box11663_1_gram15.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram15_run (by decide +kernel)

private def box11663_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram14_right.bind (run row11663Orientation.signs 12 0x61b9b1986198918393808130613090b881b380b360b3b130))).map Grid.toRows)
private def box11663_1_gram16_run0 : Option (Grid 12) := box11663_1_gram16_run0Rows.map Grid.ofRows
private theorem box11663_1_gram16_run0_eq : (box11663_1_gram14_right.bind (run row11663Orientation.signs 12 0x61b9b1986198918393808130613090b881b380b360b3b130)) = box11663_1_gram16_run0 := by decide +kernel

private theorem box11663_1_gram16_run : box11663_1_gram14_right.bind (run row11663Orientation.signs 12 0x61b9b1986198918393808130613090b881b380b360b3b130) = box11663_1_gram16_run0 :=
  box11663_1_gram16_run0_eq

def box11663_1_gram16 : Tree 12 := .close 12 0x61b9b1986198918393808130613090b881b380b360b3b130
private theorem box11663_1_gram16_checked : box11663_1_gram16.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram16_run (by decide +kernel)

def box11663_1_gram14 : Tree 12 := .split 1 0x90b6 3 11 (47741923030723) box11663_1_gram15 box11663_1_gram16
private theorem box11663_1_gram14_checked : box11663_1_gram14.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram14_run box11663_1_gram14_left_eq box11663_1_gram14_right_eq box11663_1_gram15_checked box11663_1_gram16_checked

private def box11663_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram13_right.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_1_gram17_run0 : Option (Grid 12) := box11663_1_gram17_run0Rows.map Grid.ofRows
private theorem box11663_1_gram17_run0_eq : (box11663_1_gram13_right.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_1_gram17_run0 := by decide +kernel

private theorem box11663_1_gram17_run : box11663_1_gram13_right.bind (run row11663Orientation.signs 1 0x90b6) = box11663_1_gram17_run0 :=
  box11663_1_gram17_run0_eq

private def box11663_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram17_run0 0 0 3 11 (47741923030723) false).map Grid.toRows)
private def box11663_1_gram17_left : Option (Grid 12) := box11663_1_gram17_leftRows.map Grid.ofRows
private theorem box11663_1_gram17_left_eq : splitChild? row11663Orientation.signs box11663_1_gram17_run0 0 0 3 11 (47741923030723) false = box11663_1_gram17_left := by decide +kernel

private def box11663_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram17_run0 0 0 3 11 (47741923030723) true).map Grid.toRows)
private def box11663_1_gram17_right : Option (Grid 12) := box11663_1_gram17_rightRows.map Grid.ofRows
private theorem box11663_1_gram17_right_eq : splitChild? row11663Orientation.signs box11663_1_gram17_run0 0 0 3 11 (47741923030723) true = box11663_1_gram17_right := by decide +kernel

private def box11663_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram17_left.bind (run row11663Orientation.signs 12 0xb26332b0b26332b0b26332b0b263326093b681b360b3b130))).map Grid.toRows)
private def box11663_1_gram18_run0 : Option (Grid 12) := box11663_1_gram18_run0Rows.map Grid.ofRows
private theorem box11663_1_gram18_run0_eq : (box11663_1_gram17_left.bind (run row11663Orientation.signs 12 0xb26332b0b26332b0b26332b0b263326093b681b360b3b130)) = box11663_1_gram18_run0 := by decide +kernel

private theorem box11663_1_gram18_run : box11663_1_gram17_left.bind (run row11663Orientation.signs 12 0xb26332b0b26332b0b26332b0b263326093b681b360b3b130) = box11663_1_gram18_run0 :=
  box11663_1_gram18_run0_eq

private def box11663_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram18_run0 0 0 8 11 (-85454812591742) false).map Grid.toRows)
private def box11663_1_gram18_left : Option (Grid 12) := box11663_1_gram18_leftRows.map Grid.ofRows
private theorem box11663_1_gram18_left_eq : splitChild? row11663Orientation.signs box11663_1_gram18_run0 0 0 8 11 (-85454812591742) false = box11663_1_gram18_left := by decide +kernel

private def box11663_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram18_run0 0 0 8 11 (-85454812591742) true).map Grid.toRows)
private def box11663_1_gram18_right : Option (Grid 12) := box11663_1_gram18_rightRows.map Grid.ofRows
private theorem box11663_1_gram18_right_eq : splitChild? row11663Orientation.signs box11663_1_gram18_run0 0 0 8 11 (-85454812591742) true = box11663_1_gram18_right := by decide +kernel

private def box11663_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram18_left.bind (run row11663Orientation.signs 15 0x21b9b198b28692868193918382b0213096b893b882b6b28681b382b032b0))).map Grid.toRows)
private def box11663_1_gram19_run0 : Option (Grid 12) := box11663_1_gram19_run0Rows.map Grid.ofRows
private theorem box11663_1_gram19_run0_eq : (box11663_1_gram18_left.bind (run row11663Orientation.signs 15 0x21b9b198b28692868193918382b0213096b893b882b6b28681b382b032b0)) = box11663_1_gram19_run0 := by decide +kernel

private theorem box11663_1_gram19_run : box11663_1_gram18_left.bind (run row11663Orientation.signs 15 0x21b9b198b28692868193918382b0213096b893b882b6b28681b382b032b0) = box11663_1_gram19_run0 :=
  box11663_1_gram19_run0_eq

def box11663_1_gram19 : Tree 12 := .close 15 0x21b9b198b28692868193918382b0213096b893b882b6b28681b382b032b0
private theorem box11663_1_gram19_checked : box11663_1_gram19.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram19_run (by decide +kernel)

private def box11663_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram18_right.bind (run row11663Orientation.signs 5 0xb1949183b48084b9b480))).map Grid.toRows)
private def box11663_1_gram20_run0 : Option (Grid 12) := box11663_1_gram20_run0Rows.map Grid.ofRows
private theorem box11663_1_gram20_run0_eq : (box11663_1_gram18_right.bind (run row11663Orientation.signs 5 0xb1949183b48084b9b480)) = box11663_1_gram20_run0 := by decide +kernel

private theorem box11663_1_gram20_run : box11663_1_gram18_right.bind (run row11663Orientation.signs 5 0xb1949183b48084b9b480) = box11663_1_gram20_run0 :=
  box11663_1_gram20_run0_eq

def box11663_1_gram20 : Tree 12 := .close 5 0xb1949183b48084b9b480
private theorem box11663_1_gram20_checked : box11663_1_gram20.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram20_run (by decide +kernel)

def box11663_1_gram18 : Tree 12 := .split 12 0xb26332b0b26332b0b26332b0b263326093b681b360b3b130 8 11 (-85454812591742) box11663_1_gram19 box11663_1_gram20
private theorem box11663_1_gram18_checked : box11663_1_gram18.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram18_run box11663_1_gram18_left_eq box11663_1_gram18_right_eq box11663_1_gram19_checked box11663_1_gram20_checked

private def box11663_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram17_right.bind (run row11663Orientation.signs 3 0x81b361b3b130))).map Grid.toRows)
private def box11663_1_gram21_run0 : Option (Grid 12) := box11663_1_gram21_run0Rows.map Grid.ofRows
private theorem box11663_1_gram21_run0_eq : (box11663_1_gram17_right.bind (run row11663Orientation.signs 3 0x81b361b3b130)) = box11663_1_gram21_run0 := by decide +kernel

private theorem box11663_1_gram21_run : box11663_1_gram17_right.bind (run row11663Orientation.signs 3 0x81b361b3b130) = box11663_1_gram21_run0 :=
  box11663_1_gram21_run0_eq

private def box11663_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram21_run0 0 0 8 11 (-85454812591742) false).map Grid.toRows)
private def box11663_1_gram21_left : Option (Grid 12) := box11663_1_gram21_leftRows.map Grid.ofRows
private theorem box11663_1_gram21_left_eq : splitChild? row11663Orientation.signs box11663_1_gram21_run0 0 0 8 11 (-85454812591742) false = box11663_1_gram21_left := by decide +kernel

private def box11663_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram21_run0 0 0 8 11 (-85454812591742) true).map Grid.toRows)
private def box11663_1_gram21_right : Option (Grid 12) := box11663_1_gram21_rightRows.map Grid.ofRows
private theorem box11663_1_gram21_right_eq : splitChild? row11663Orientation.signs box11663_1_gram21_run0 0 0 8 11 (-85454812591742) true = box11663_1_gram21_right := by decide +kernel

private def box11663_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram21_left.bind (run row11663Orientation.signs 10 0x61b991b8b198619891839380813096b890b880b3))).map Grid.toRows)
private def box11663_1_gram22_run0 : Option (Grid 12) := box11663_1_gram22_run0Rows.map Grid.ofRows
private theorem box11663_1_gram22_run0_eq : (box11663_1_gram21_left.bind (run row11663Orientation.signs 10 0x61b991b8b198619891839380813096b890b880b3)) = box11663_1_gram22_run0 := by decide +kernel

private theorem box11663_1_gram22_run : box11663_1_gram21_left.bind (run row11663Orientation.signs 10 0x61b991b8b198619891839380813096b890b880b3) = box11663_1_gram22_run0 :=
  box11663_1_gram22_run0_eq

def box11663_1_gram22 : Tree 12 := .close 10 0x61b991b8b198619891839380813096b890b880b3
private theorem box11663_1_gram22_checked : box11663_1_gram22.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram22_run (by decide +kernel)

private def box11663_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram21_right.bind (run row11663Orientation.signs 9 0xb1949183b48084b9b480938084b990b8b480))).map Grid.toRows)
private def box11663_1_gram23_run0 : Option (Grid 12) := box11663_1_gram23_run0Rows.map Grid.ofRows
private theorem box11663_1_gram23_run0_eq : (box11663_1_gram21_right.bind (run row11663Orientation.signs 9 0xb1949183b48084b9b480938084b990b8b480)) = box11663_1_gram23_run0 := by decide +kernel

private theorem box11663_1_gram23_run : box11663_1_gram21_right.bind (run row11663Orientation.signs 9 0xb1949183b48084b9b480938084b990b8b480) = box11663_1_gram23_run0 :=
  box11663_1_gram23_run0_eq

def box11663_1_gram23 : Tree 12 := .close 9 0xb1949183b48084b9b480938084b990b8b480
private theorem box11663_1_gram23_checked : box11663_1_gram23.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram23_run (by decide +kernel)

def box11663_1_gram21 : Tree 12 := .split 3 0x81b361b3b130 8 11 (-85454812591742) box11663_1_gram22 box11663_1_gram23
private theorem box11663_1_gram21_checked : box11663_1_gram21.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram21_run box11663_1_gram21_left_eq box11663_1_gram21_right_eq box11663_1_gram22_checked box11663_1_gram23_checked

def box11663_1_gram17 : Tree 12 := .split 1 0x90b6 3 11 (47741923030723) box11663_1_gram18 box11663_1_gram21
private theorem box11663_1_gram17_checked : box11663_1_gram17.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram17_run box11663_1_gram17_left_eq box11663_1_gram17_right_eq box11663_1_gram18_checked box11663_1_gram21_checked

def box11663_1_gram13 : Tree 12 := .split 1 0x96b8 0 11 (9476904093969) box11663_1_gram14 box11663_1_gram17
private theorem box11663_1_gram13_checked : box11663_1_gram13.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram13_run box11663_1_gram13_left_eq box11663_1_gram13_right_eq box11663_1_gram14_checked box11663_1_gram17_checked

private def box11663_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram12_right.bind (run row11663Orientation.signs 11 0x304140b8b896b48084b996b8b48084b9b89696b8b480))).map Grid.toRows)
private def box11663_1_gram24_run0 : Option (Grid 12) := box11663_1_gram24_run0Rows.map Grid.ofRows
private theorem box11663_1_gram24_run0_eq : (box11663_1_gram12_right.bind (run row11663Orientation.signs 11 0x304140b8b896b48084b996b8b48084b9b89696b8b480)) = box11663_1_gram24_run0 := by decide +kernel

private theorem box11663_1_gram24_run : box11663_1_gram12_right.bind (run row11663Orientation.signs 11 0x304140b8b896b48084b996b8b48084b9b89696b8b480) = box11663_1_gram24_run0 :=
  box11663_1_gram24_run0_eq

def box11663_1_gram24 : Tree 12 := .close 11 0x304140b8b896b48084b996b8b48084b9b89696b8b480
private theorem box11663_1_gram24_checked : box11663_1_gram24.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram24_run (by decide +kernel)

def box11663_1_gram12 : Tree 12 := .split 0 0x0 8 11 (-61863453137708) box11663_1_gram13 box11663_1_gram24
private theorem box11663_1_gram12_checked : box11663_1_gram12.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram12_run box11663_1_gram12_left_eq box11663_1_gram12_right_eq box11663_1_gram13_checked box11663_1_gram24_checked

private def box11663_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram11_right.bind (run row11663Orientation.signs 2 0xb83096b8))).map Grid.toRows)
private def box11663_1_gram25_run0 : Option (Grid 12) := box11663_1_gram25_run0Rows.map Grid.ofRows
private theorem box11663_1_gram25_run0_eq : (box11663_1_gram11_right.bind (run row11663Orientation.signs 2 0xb83096b8)) = box11663_1_gram25_run0 := by decide +kernel

private theorem box11663_1_gram25_run : box11663_1_gram11_right.bind (run row11663Orientation.signs 2 0xb83096b8) = box11663_1_gram25_run0 :=
  box11663_1_gram25_run0_eq

private def box11663_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram25_run0 0 0 8 11 (-54617311783528) false).map Grid.toRows)
private def box11663_1_gram25_left : Option (Grid 12) := box11663_1_gram25_leftRows.map Grid.ofRows
private theorem box11663_1_gram25_left_eq : splitChild? row11663Orientation.signs box11663_1_gram25_run0 0 0 8 11 (-54617311783528) false = box11663_1_gram25_left := by decide +kernel

private def box11663_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram25_run0 0 0 8 11 (-54617311783528) true).map Grid.toRows)
private def box11663_1_gram25_right : Option (Grid 12) := box11663_1_gram25_rightRows.map Grid.ofRows
private theorem box11663_1_gram25_right_eq : splitChild? row11663Orientation.signs box11663_1_gram25_run0 0 0 8 11 (-54617311783528) true = box11663_1_gram25_right := by decide +kernel

private def box11663_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram25_left.bind (run row11663Orientation.signs 19 0x80b990319380913093b890b880b39183b38093808170b830873090b890b680b370b3b083b380))).map Grid.toRows)
private def box11663_1_gram26_run0 : Option (Grid 12) := box11663_1_gram26_run0Rows.map Grid.ofRows
private theorem box11663_1_gram26_run0_eq : (box11663_1_gram25_left.bind (run row11663Orientation.signs 19 0x80b990319380913093b890b880b39183b38093808170b830873090b890b680b370b3b083b380)) = box11663_1_gram26_run0 := by decide +kernel

private theorem box11663_1_gram26_run : box11663_1_gram25_left.bind (run row11663Orientation.signs 19 0x80b990319380913093b890b880b39183b38093808170b830873090b890b680b370b3b083b380) = box11663_1_gram26_run0 :=
  box11663_1_gram26_run0_eq

def box11663_1_gram26 : Tree 12 := .close 19 0x80b990319380913093b890b880b39183b38093808170b830873090b890b680b370b3b083b380
private theorem box11663_1_gram26_checked : box11663_1_gram26.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram26_run (by decide +kernel)

private def box11663_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram25_right.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_1_gram27_run0 : Option (Grid 12) := box11663_1_gram27_run0Rows.map Grid.ofRows
private theorem box11663_1_gram27_run0_eq : (box11663_1_gram25_right.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_1_gram27_run0 := by decide +kernel

private theorem box11663_1_gram27_run : box11663_1_gram25_right.bind (run row11663Orientation.signs 1 0x96b8) = box11663_1_gram27_run0 :=
  box11663_1_gram27_run0_eq

def box11663_1_gram27 : Tree 12 := .close 1 0x96b8
private theorem box11663_1_gram27_checked : box11663_1_gram27.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram27_run (by decide +kernel)

def box11663_1_gram25 : Tree 12 := .split 2 0xb83096b8 8 11 (-54617311783528) box11663_1_gram26 box11663_1_gram27
private theorem box11663_1_gram25_checked : box11663_1_gram25.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram25_run box11663_1_gram25_left_eq box11663_1_gram25_right_eq box11663_1_gram26_checked box11663_1_gram27_checked

def box11663_1_gram11 : Tree 12 := .split 0 0x0 3 11 (80803111831807) box11663_1_gram12 box11663_1_gram25
private theorem box11663_1_gram11_checked : box11663_1_gram11.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram11_run box11663_1_gram11_left_eq box11663_1_gram11_right_eq box11663_1_gram12_checked box11663_1_gram25_checked

def box11663_1_gram7 : Tree 12 := .split 0 0x0 0 11 (-29533066077713) box11663_1_gram8 box11663_1_gram11
private theorem box11663_1_gram7_checked : box11663_1_gram7.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram7_run box11663_1_gram7_left_eq box11663_1_gram7_right_eq box11663_1_gram8_checked box11663_1_gram11_checked

def box11663_1_gram1 : Tree 12 := .split 0 0x0 8 11 (-109046172045775) box11663_1_gram2 box11663_1_gram7
theorem box11663_1_gram1_checked : box11663_1_gram1.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram1_run box11663_1_gram1_left_eq box11663_1_gram1_right_eq box11663_1_gram2_checked box11663_1_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

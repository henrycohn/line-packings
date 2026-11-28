module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds

/-! # Gram checks for row 11663 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_10_gram1_run : box11663_10_gram0_left.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram0_left :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram0_left

private def box11663_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram0_left 0 0 8 11 (-113340290504919) false).map Grid.toRows)
private def box11663_10_gram1_left : Option (Grid 12) := box11663_10_gram1_leftRows.map Grid.ofRows
private theorem box11663_10_gram1_left_eq : splitChild? row11663Orientation.signs box11663_10_gram0_left 0 0 8 11 (-113340290504919) false = box11663_10_gram1_left := by decide +kernel

private def box11663_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram0_left 0 0 8 11 (-113340290504919) true).map Grid.toRows)
private def box11663_10_gram1_right : Option (Grid 12) := box11663_10_gram1_rightRows.map Grid.ofRows
private theorem box11663_10_gram1_right_eq : splitChild? row11663Orientation.signs box11663_10_gram0_left 0 0 8 11 (-113340290504919) true = box11663_10_gram1_right := by decide +kernel

private def box11663_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram1_left.bind (run row11663Orientation.signs 32 0x84b981b9b1949184b48084b94031b48084b981b9b194918443814031b48084b9b48084b943814031b48084b94381b48084b9b48084b9b48084b9b48084b981b3b480b13084b9b380b830a3b8b083))).map Grid.toRows)
private def box11663_10_gram2_run0 : Option (Grid 12) := box11663_10_gram2_run0Rows.map Grid.ofRows
private theorem box11663_10_gram2_run0_eq : (box11663_10_gram1_left.bind (run row11663Orientation.signs 32 0x84b981b9b1949184b48084b94031b48084b981b9b194918443814031b48084b9b48084b943814031b48084b94381b48084b9b48084b9b48084b9b48084b981b3b480b13084b9b380b830a3b8b083)) = box11663_10_gram2_run0 := by decide +kernel

private def box11663_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram2_run0.bind (run row11663Orientation.signs 7 0x84b981b9b1949184b48084b94031))).map Grid.toRows)
private def box11663_10_gram2_run32 : Option (Grid 12) := box11663_10_gram2_run32Rows.map Grid.ofRows
private theorem box11663_10_gram2_run32_eq : (box11663_10_gram2_run0.bind (run row11663Orientation.signs 7 0x84b981b9b1949184b48084b94031)) = box11663_10_gram2_run32 := by decide +kernel

private theorem box11663_10_gram2_run : box11663_10_gram1_left.bind (run row11663Orientation.signs 39 0x84b981b9b1949184b48084b94031b48084b981b9b194918443814031b48084b9b48084b943814031b48084b94381b48084b9b48084b9b48084b9b48084b981b3b480b13084b9b380b830a3b8b083) = box11663_10_gram2_run32 :=
  run_from_eq row11663Orientation.signs 32 7 0x84b981b9b1949184b48084b94031b48084b981b9b194918443814031b48084b9b48084b943814031b48084b94381b48084b9b48084b9b48084b9b48084b981b3b480b13084b9b380b830a3b8b083 box11663_10_gram2_run0_eq (box11663_10_gram2_run32_eq)

private def box11663_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram2_run32 0 0 8 11 (-148522910009384) false).map Grid.toRows)
private def box11663_10_gram2_left : Option (Grid 12) := box11663_10_gram2_leftRows.map Grid.ofRows
private theorem box11663_10_gram2_left_eq : splitChild? row11663Orientation.signs box11663_10_gram2_run32 0 0 8 11 (-148522910009384) false = box11663_10_gram2_left := by decide +kernel

private def box11663_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram2_run32 0 0 8 11 (-148522910009384) true).map Grid.toRows)
private def box11663_10_gram2_right : Option (Grid 12) := box11663_10_gram2_rightRows.map Grid.ofRows
private theorem box11663_10_gram2_right_eq : splitChild? row11663Orientation.signs box11663_10_gram2_run32 0 0 8 11 (-148522910009384) true = box11663_10_gram2_right := by decide +kernel

private def box11663_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram2_left.bind (run row11663Orientation.signs 11 0xb830b310b1a9a187918487b381b3ba83a183b083b380))).map Grid.toRows)
private def box11663_10_gram3_run0 : Option (Grid 12) := box11663_10_gram3_run0Rows.map Grid.ofRows
private theorem box11663_10_gram3_run0_eq : (box11663_10_gram2_left.bind (run row11663Orientation.signs 11 0xb830b310b1a9a187918487b381b3ba83a183b083b380)) = box11663_10_gram3_run0 := by decide +kernel

private theorem box11663_10_gram3_run : box11663_10_gram2_left.bind (run row11663Orientation.signs 11 0xb830b310b1a9a187918487b381b3ba83a183b083b380) = box11663_10_gram3_run0 :=
  box11663_10_gram3_run0_eq

def box11663_10_gram3 : Tree 12 := .close 11 0xb830b310b1a9a187918487b381b3ba83a183b083b380
private theorem box11663_10_gram3_checked : box11663_10_gram3.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram3_run (by decide +kernel)

private def box11663_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram2_right.bind (run row11663Orientation.signs 7 0x843184b981b991b8b1949184b480))).map Grid.toRows)
private def box11663_10_gram4_run0 : Option (Grid 12) := box11663_10_gram4_run0Rows.map Grid.ofRows
private theorem box11663_10_gram4_run0_eq : (box11663_10_gram2_right.bind (run row11663Orientation.signs 7 0x843184b981b991b8b1949184b480)) = box11663_10_gram4_run0 := by decide +kernel

private theorem box11663_10_gram4_run : box11663_10_gram2_right.bind (run row11663Orientation.signs 7 0x843184b981b991b8b1949184b480) = box11663_10_gram4_run0 :=
  box11663_10_gram4_run0_eq

def box11663_10_gram4 : Tree 12 := .close 7 0x843184b981b991b8b1949184b480
private theorem box11663_10_gram4_checked : box11663_10_gram4.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram4_run (by decide +kernel)

def box11663_10_gram2 : Tree 12 := .split 39 0x84b981b9b1949184b48084b94031b48084b981b9b194918443814031b48084b9b48084b943814031b48084b94381b48084b9b48084b9b48084b9b48084b981b3b480b13084b9b380b830a3b8b083 8 11 (-148522910009384) box11663_10_gram3 box11663_10_gram4
private theorem box11663_10_gram2_checked : box11663_10_gram2.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram2_run box11663_10_gram2_left_eq box11663_10_gram2_right_eq box11663_10_gram3_checked box11663_10_gram4_checked

private theorem box11663_10_gram5_run : box11663_10_gram1_right.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram1_right :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram1_right

private def box11663_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram1_right 0 0 0 11 (-6415420491205) false).map Grid.toRows)
private def box11663_10_gram5_left : Option (Grid 12) := box11663_10_gram5_leftRows.map Grid.ofRows
private theorem box11663_10_gram5_left_eq : splitChild? row11663Orientation.signs box11663_10_gram1_right 0 0 0 11 (-6415420491205) false = box11663_10_gram5_left := by decide +kernel

private def box11663_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram1_right 0 0 0 11 (-6415420491205) true).map Grid.toRows)
private def box11663_10_gram5_right : Option (Grid 12) := box11663_10_gram5_rightRows.map Grid.ofRows
private theorem box11663_10_gram5_right_eq : splitChild? row11663Orientation.signs box11663_10_gram1_right 0 0 0 11 (-6415420491205) true = box11663_10_gram5_right := by decide +kernel

private def box11663_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram5_left.bind (run row11663Orientation.signs 4 0x90b660b3b36096b8))).map Grid.toRows)
private def box11663_10_gram6_run0 : Option (Grid 12) := box11663_10_gram6_run0Rows.map Grid.ofRows
private theorem box11663_10_gram6_run0_eq : (box11663_10_gram5_left.bind (run row11663Orientation.signs 4 0x90b660b3b36096b8)) = box11663_10_gram6_run0 := by decide +kernel

private theorem box11663_10_gram6_run : box11663_10_gram5_left.bind (run row11663Orientation.signs 4 0x90b660b3b36096b8) = box11663_10_gram6_run0 :=
  box11663_10_gram6_run0_eq

private def box11663_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram6_run0 0 0 8 11 (-72875753088222) false).map Grid.toRows)
private def box11663_10_gram6_left : Option (Grid 12) := box11663_10_gram6_leftRows.map Grid.ofRows
private theorem box11663_10_gram6_left_eq : splitChild? row11663Orientation.signs box11663_10_gram6_run0 0 0 8 11 (-72875753088222) false = box11663_10_gram6_left := by decide +kernel

private def box11663_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram6_run0 0 0 8 11 (-72875753088222) true).map Grid.toRows)
private def box11663_10_gram6_right : Option (Grid 12) := box11663_10_gram6_rightRows.map Grid.ofRows
private theorem box11663_10_gram6_right_eq : splitChild? row11663Orientation.signs box11663_10_gram6_run0 0 0 8 11 (-72875753088222) true = box11663_10_gram6_right := by decide +kernel

private def box11663_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram6_left.bind (run row11663Orientation.signs 21 0x631061b9b198619860b391839380b1308130613090b880b3b380817090b687b380b370b360b3b083b380))).map Grid.toRows)
private def box11663_10_gram7_run0 : Option (Grid 12) := box11663_10_gram7_run0Rows.map Grid.ofRows
private theorem box11663_10_gram7_run0_eq : (box11663_10_gram6_left.bind (run row11663Orientation.signs 21 0x631061b9b198619860b391839380b1308130613090b880b3b380817090b687b380b370b360b3b083b380)) = box11663_10_gram7_run0 := by decide +kernel

private theorem box11663_10_gram7_run : box11663_10_gram6_left.bind (run row11663Orientation.signs 21 0x631061b9b198619860b391839380b1308130613090b880b3b380817090b687b380b370b360b3b083b380) = box11663_10_gram7_run0 :=
  box11663_10_gram7_run0_eq

def box11663_10_gram7 : Tree 12 := .close 21 0x631061b9b198619860b391839380b1308130613090b880b3b380817090b687b380b370b360b3b083b380
private theorem box11663_10_gram7_checked : box11663_10_gram7.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram7_run (by decide +kernel)

private def box11663_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram6_right.bind (run row11663Orientation.signs 32 0x91309310918381639031613093b890b860b86398b89680b391838163b380613096b893b860b8b89680b3b380938096b890b8b89680b3b083b38096b8b896908696b860b8b89696b8))).map Grid.toRows)
private def box11663_10_gram8_run0 : Option (Grid 12) := box11663_10_gram8_run0Rows.map Grid.ofRows
private theorem box11663_10_gram8_run0_eq : (box11663_10_gram6_right.bind (run row11663Orientation.signs 32 0x91309310918381639031613093b890b860b86398b89680b391838163b380613096b893b860b8b89680b3b380938096b890b8b89680b3b083b38096b8b896908696b860b8b89696b8)) = box11663_10_gram8_run0 := by decide +kernel

private def box11663_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram8_run0.bind (run row11663Orientation.signs 4 0x9130931091838163))).map Grid.toRows)
private def box11663_10_gram8_run32 : Option (Grid 12) := box11663_10_gram8_run32Rows.map Grid.ofRows
private theorem box11663_10_gram8_run32_eq : (box11663_10_gram8_run0.bind (run row11663Orientation.signs 4 0x9130931091838163)) = box11663_10_gram8_run32 := by decide +kernel

private theorem box11663_10_gram8_run : box11663_10_gram6_right.bind (run row11663Orientation.signs 36 0x91309310918381639031613093b890b860b86398b89680b391838163b380613096b893b860b8b89680b3b380938096b890b8b89680b3b083b38096b8b896908696b860b8b89696b8) = box11663_10_gram8_run32 :=
  run_from_eq row11663Orientation.signs 32 4 0x91309310918381639031613093b890b860b86398b89680b391838163b380613096b893b860b8b89680b3b380938096b890b8b89680b3b083b38096b8b896908696b860b8b89696b8 box11663_10_gram8_run0_eq (box11663_10_gram8_run32_eq)

def box11663_10_gram8 : Tree 12 := .close 36 0x91309310918381639031613093b890b860b86398b89680b391838163b380613096b893b860b8b89680b3b380938096b890b8b89680b3b083b38096b8b896908696b860b8b89696b8
private theorem box11663_10_gram8_checked : box11663_10_gram8.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram8_run (by decide +kernel)

def box11663_10_gram6 : Tree 12 := .split 4 0x90b660b3b36096b8 8 11 (-72875753088222) box11663_10_gram7 box11663_10_gram8
private theorem box11663_10_gram6_checked : box11663_10_gram6.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram6_run box11663_10_gram6_left_eq box11663_10_gram6_right_eq box11663_10_gram7_checked box11663_10_gram8_checked

private def box11663_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram5_right.bind (run row11663Orientation.signs 1 0xb380))).map Grid.toRows)
private def box11663_10_gram9_run0 : Option (Grid 12) := box11663_10_gram9_run0Rows.map Grid.ofRows
private theorem box11663_10_gram9_run0_eq : (box11663_10_gram5_right.bind (run row11663Orientation.signs 1 0xb380)) = box11663_10_gram9_run0 := by decide +kernel

private theorem box11663_10_gram9_run : box11663_10_gram5_right.bind (run row11663Orientation.signs 1 0xb380) = box11663_10_gram9_run0 :=
  box11663_10_gram9_run0_eq

private def box11663_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram9_run0 0 0 3 11 (87702682642977) false).map Grid.toRows)
private def box11663_10_gram9_left : Option (Grid 12) := box11663_10_gram9_leftRows.map Grid.ofRows
private theorem box11663_10_gram9_left_eq : splitChild? row11663Orientation.signs box11663_10_gram9_run0 0 0 3 11 (87702682642977) false = box11663_10_gram9_left := by decide +kernel

private def box11663_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram9_run0 0 0 3 11 (87702682642977) true).map Grid.toRows)
private def box11663_10_gram9_right : Option (Grid 12) := box11663_10_gram9_rightRows.map Grid.ofRows
private theorem box11663_10_gram9_right_eq : splitChild? row11663Orientation.signs box11663_10_gram9_run0 0 0 3 11 (87702682642977) true = box11663_10_gram9_right := by decide +kernel

private theorem box11663_10_gram10_run : box11663_10_gram9_left.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram9_left :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram9_left

private def box11663_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram9_left 0 0 8 11 (-68873004684585) false).map Grid.toRows)
private def box11663_10_gram10_left : Option (Grid 12) := box11663_10_gram10_leftRows.map Grid.ofRows
private theorem box11663_10_gram10_left_eq : splitChild? row11663Orientation.signs box11663_10_gram9_left 0 0 8 11 (-68873004684585) false = box11663_10_gram10_left := by decide +kernel

private def box11663_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram9_left 0 0 8 11 (-68873004684585) true).map Grid.toRows)
private def box11663_10_gram10_right : Option (Grid 12) := box11663_10_gram10_rightRows.map Grid.ofRows
private theorem box11663_10_gram10_right_eq : splitChild? row11663Orientation.signs box11663_10_gram9_left 0 0 8 11 (-68873004684585) true = box11663_10_gram10_right := by decide +kernel

private def box11663_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram10_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_10_gram11_run0 : Option (Grid 12) := box11663_10_gram11_run0Rows.map Grid.ofRows
private theorem box11663_10_gram11_run0_eq : (box11663_10_gram10_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_10_gram11_run0 := by decide +kernel

private theorem box11663_10_gram11_run : box11663_10_gram10_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_10_gram11_run0 :=
  box11663_10_gram11_run0_eq

private def box11663_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram11_run0 0 0 0 11 (29295762609791) false).map Grid.toRows)
private def box11663_10_gram11_left : Option (Grid 12) := box11663_10_gram11_leftRows.map Grid.ofRows
private theorem box11663_10_gram11_left_eq : splitChild? row11663Orientation.signs box11663_10_gram11_run0 0 0 0 11 (29295762609791) false = box11663_10_gram11_left := by decide +kernel

private def box11663_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram11_run0 0 0 0 11 (29295762609791) true).map Grid.toRows)
private def box11663_10_gram11_right : Option (Grid 12) := box11663_10_gram11_rightRows.map Grid.ofRows
private theorem box11663_10_gram11_right_eq : splitChild? row11663Orientation.signs box11663_10_gram11_run0 0 0 0 11 (29295762609791) true = box11663_10_gram11_right := by decide +kernel

private def box11663_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram11_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_10_gram12_run0 : Option (Grid 12) := box11663_10_gram12_run0Rows.map Grid.ofRows
private theorem box11663_10_gram12_run0_eq : (box11663_10_gram11_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_10_gram12_run0 := by decide +kernel

private theorem box11663_10_gram12_run : box11663_10_gram11_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_10_gram12_run0 :=
  box11663_10_gram12_run0_eq

private def box11663_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram12_run0 0 0 3 11 (56054200753613) false).map Grid.toRows)
private def box11663_10_gram12_left : Option (Grid 12) := box11663_10_gram12_leftRows.map Grid.ofRows
private theorem box11663_10_gram12_left_eq : splitChild? row11663Orientation.signs box11663_10_gram12_run0 0 0 3 11 (56054200753613) false = box11663_10_gram12_left := by decide +kernel

private def box11663_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram12_run0 0 0 3 11 (56054200753613) true).map Grid.toRows)
private def box11663_10_gram12_right : Option (Grid 12) := box11663_10_gram12_rightRows.map Grid.ofRows
private theorem box11663_10_gram12_right_eq : splitChild? row11663Orientation.signs box11663_10_gram12_run0 0 0 3 11 (56054200753613) true = box11663_10_gram12_right := by decide +kernel

private def box11663_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram12_left.bind (run row11663Orientation.signs 2 0x81b3b130))).map Grid.toRows)
private def box11663_10_gram13_run0 : Option (Grid 12) := box11663_10_gram13_run0Rows.map Grid.ofRows
private theorem box11663_10_gram13_run0_eq : (box11663_10_gram12_left.bind (run row11663Orientation.signs 2 0x81b3b130)) = box11663_10_gram13_run0 := by decide +kernel

private theorem box11663_10_gram13_run : box11663_10_gram12_left.bind (run row11663Orientation.signs 2 0x81b3b130) = box11663_10_gram13_run0 :=
  box11663_10_gram13_run0_eq

private def box11663_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram13_run0 0 0 8 11 (-91106647594752) false).map Grid.toRows)
private def box11663_10_gram13_left : Option (Grid 12) := box11663_10_gram13_leftRows.map Grid.ofRows
private theorem box11663_10_gram13_left_eq : splitChild? row11663Orientation.signs box11663_10_gram13_run0 0 0 8 11 (-91106647594752) false = box11663_10_gram13_left := by decide +kernel

private def box11663_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram13_run0 0 0 8 11 (-91106647594752) true).map Grid.toRows)
private def box11663_10_gram13_right : Option (Grid 12) := box11663_10_gram13_rightRows.map Grid.ofRows
private theorem box11663_10_gram13_right_eq : splitChild? row11663Orientation.signs box11663_10_gram13_run0 0 0 8 11 (-91106647594752) true = box11663_10_gram13_right := by decide +kernel

private def box11663_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram13_left.bind (run row11663Orientation.signs 10 0x41b991b8b1989183b4809380813084b990b880b3))).map Grid.toRows)
private def box11663_10_gram14_run0 : Option (Grid 12) := box11663_10_gram14_run0Rows.map Grid.ofRows
private theorem box11663_10_gram14_run0_eq : (box11663_10_gram13_left.bind (run row11663Orientation.signs 10 0x41b991b8b1989183b4809380813084b990b880b3)) = box11663_10_gram14_run0 := by decide +kernel

private theorem box11663_10_gram14_run : box11663_10_gram13_left.bind (run row11663Orientation.signs 10 0x41b991b8b1989183b4809380813084b990b880b3) = box11663_10_gram14_run0 :=
  box11663_10_gram14_run0_eq

def box11663_10_gram14 : Tree 12 := .close 10 0x41b991b8b1989183b4809380813084b990b880b3
private theorem box11663_10_gram14_checked : box11663_10_gram14.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram14_run (by decide +kernel)

private def box11663_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram13_right.bind (run row11663Orientation.signs 12 0x9031913093109183903193b893b69183938096b890b880b3))).map Grid.toRows)
private def box11663_10_gram15_run0 : Option (Grid 12) := box11663_10_gram15_run0Rows.map Grid.ofRows
private theorem box11663_10_gram15_run0_eq : (box11663_10_gram13_right.bind (run row11663Orientation.signs 12 0x9031913093109183903193b893b69183938096b890b880b3)) = box11663_10_gram15_run0 := by decide +kernel

private theorem box11663_10_gram15_run : box11663_10_gram13_right.bind (run row11663Orientation.signs 12 0x9031913093109183903193b893b69183938096b890b880b3) = box11663_10_gram15_run0 :=
  box11663_10_gram15_run0_eq

def box11663_10_gram15 : Tree 12 := .close 12 0x9031913093109183903193b893b69183938096b890b880b3
private theorem box11663_10_gram15_checked : box11663_10_gram15.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram15_run (by decide +kernel)

def box11663_10_gram13 : Tree 12 := .split 2 0x81b3b130 8 11 (-91106647594752) box11663_10_gram14 box11663_10_gram15
private theorem box11663_10_gram13_checked : box11663_10_gram13.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram13_run box11663_10_gram13_left_eq box11663_10_gram13_right_eq box11663_10_gram14_checked box11663_10_gram15_checked

private def box11663_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram12_right.bind (run row11663Orientation.signs 11 0x81b991b8b19891839380813090b881b380b3b830b130))).map Grid.toRows)
private def box11663_10_gram16_run0 : Option (Grid 12) := box11663_10_gram16_run0Rows.map Grid.ofRows
private theorem box11663_10_gram16_run0_eq : (box11663_10_gram12_right.bind (run row11663Orientation.signs 11 0x81b991b8b19891839380813090b881b380b3b830b130)) = box11663_10_gram16_run0 := by decide +kernel

private theorem box11663_10_gram16_run : box11663_10_gram12_right.bind (run row11663Orientation.signs 11 0x81b991b8b19891839380813090b881b380b3b830b130) = box11663_10_gram16_run0 :=
  box11663_10_gram16_run0_eq

def box11663_10_gram16 : Tree 12 := .close 11 0x81b991b8b19891839380813090b881b380b3b830b130
private theorem box11663_10_gram16_checked : box11663_10_gram16.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram16_run (by decide +kernel)

def box11663_10_gram12 : Tree 12 := .split 1 0x90b6 3 11 (56054200753613) box11663_10_gram13 box11663_10_gram16
private theorem box11663_10_gram12_checked : box11663_10_gram12.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram12_run box11663_10_gram12_left_eq box11663_10_gram12_right_eq box11663_10_gram13_checked box11663_10_gram16_checked

private def box11663_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram11_right.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_10_gram17_run0 : Option (Grid 12) := box11663_10_gram17_run0Rows.map Grid.ofRows
private theorem box11663_10_gram17_run0_eq : (box11663_10_gram11_right.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_10_gram17_run0 := by decide +kernel

private theorem box11663_10_gram17_run : box11663_10_gram11_right.bind (run row11663Orientation.signs 1 0x90b6) = box11663_10_gram17_run0 :=
  box11663_10_gram17_run0_eq

private def box11663_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram17_run0 0 0 3 11 (56054200753613) false).map Grid.toRows)
private def box11663_10_gram17_left : Option (Grid 12) := box11663_10_gram17_leftRows.map Grid.ofRows
private theorem box11663_10_gram17_left_eq : splitChild? row11663Orientation.signs box11663_10_gram17_run0 0 0 3 11 (56054200753613) false = box11663_10_gram17_left := by decide +kernel

private def box11663_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram17_run0 0 0 3 11 (56054200753613) true).map Grid.toRows)
private def box11663_10_gram17_right : Option (Grid 12) := box11663_10_gram17_rightRows.map Grid.ofRows
private theorem box11663_10_gram17_right_eq : splitChild? row11663Orientation.signs box11663_10_gram17_run0 0 0 3 11 (56054200753613) true = box11663_10_gram17_right := by decide +kernel

private def box11663_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram17_left.bind (run row11663Orientation.signs 3 0x81b361b3b130))).map Grid.toRows)
private def box11663_10_gram18_run0 : Option (Grid 12) := box11663_10_gram18_run0Rows.map Grid.ofRows
private theorem box11663_10_gram18_run0_eq : (box11663_10_gram17_left.bind (run row11663Orientation.signs 3 0x81b361b3b130)) = box11663_10_gram18_run0 := by decide +kernel

private theorem box11663_10_gram18_run : box11663_10_gram17_left.bind (run row11663Orientation.signs 3 0x81b361b3b130) = box11663_10_gram18_run0 :=
  box11663_10_gram18_run0_eq

private def box11663_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram18_run0 0 0 8 11 (-91106647594752) false).map Grid.toRows)
private def box11663_10_gram18_left : Option (Grid 12) := box11663_10_gram18_leftRows.map Grid.ofRows
private theorem box11663_10_gram18_left_eq : splitChild? row11663Orientation.signs box11663_10_gram18_run0 0 0 8 11 (-91106647594752) false = box11663_10_gram18_left := by decide +kernel

private def box11663_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram18_run0 0 0 8 11 (-91106647594752) true).map Grid.toRows)
private def box11663_10_gram18_right : Option (Grid 12) := box11663_10_gram18_rightRows.map Grid.ofRows
private theorem box11663_10_gram18_right_eq : splitChild? row11663Orientation.signs box11663_10_gram18_run0 0 0 8 11 (-91106647594752) true = box11663_10_gram18_right := by decide +kernel

private def box11663_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram18_left.bind (run row11663Orientation.signs 11 0x81b9b1949183b48084b993b893b6b48084b996b881b3))).map Grid.toRows)
private def box11663_10_gram19_run0 : Option (Grid 12) := box11663_10_gram19_run0Rows.map Grid.ofRows
private theorem box11663_10_gram19_run0_eq : (box11663_10_gram18_left.bind (run row11663Orientation.signs 11 0x81b9b1949183b48084b993b893b6b48084b996b881b3)) = box11663_10_gram19_run0 := by decide +kernel

private theorem box11663_10_gram19_run : box11663_10_gram18_left.bind (run row11663Orientation.signs 11 0x81b9b1949183b48084b993b893b6b48084b996b881b3) = box11663_10_gram19_run0 :=
  box11663_10_gram19_run0_eq

def box11663_10_gram19 : Tree 12 := .close 11 0x81b9b1949183b48084b993b893b6b48084b996b881b3
private theorem box11663_10_gram19_checked : box11663_10_gram19.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram19_run (by decide +kernel)

private def box11663_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram18_right.bind (run row11663Orientation.signs 22 0x41b991b6b194613232b0b4302130b2634361403132b0b2604391603161b963986198918393b893b664b996b8))).map Grid.toRows)
private def box11663_10_gram20_run0 : Option (Grid 12) := box11663_10_gram20_run0Rows.map Grid.ofRows
private theorem box11663_10_gram20_run0_eq : (box11663_10_gram18_right.bind (run row11663Orientation.signs 22 0x41b991b6b194613232b0b4302130b2634361403132b0b2604391603161b963986198918393b893b664b996b8)) = box11663_10_gram20_run0 := by decide +kernel

private theorem box11663_10_gram20_run : box11663_10_gram18_right.bind (run row11663Orientation.signs 22 0x41b991b6b194613232b0b4302130b2634361403132b0b2604391603161b963986198918393b893b664b996b8) = box11663_10_gram20_run0 :=
  box11663_10_gram20_run0_eq

def box11663_10_gram20 : Tree 12 := .close 22 0x41b991b6b194613232b0b4302130b2634361403132b0b2604391603161b963986198918393b893b664b996b8
private theorem box11663_10_gram20_checked : box11663_10_gram20.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram20_run (by decide +kernel)

def box11663_10_gram18 : Tree 12 := .split 3 0x81b361b3b130 8 11 (-91106647594752) box11663_10_gram19 box11663_10_gram20
private theorem box11663_10_gram18_checked : box11663_10_gram18.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram18_run box11663_10_gram18_left_eq box11663_10_gram18_right_eq box11663_10_gram19_checked box11663_10_gram20_checked

private def box11663_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram17_right.bind (run row11663Orientation.signs 3 0x81b361b3b130))).map Grid.toRows)
private def box11663_10_gram21_run0 : Option (Grid 12) := box11663_10_gram21_run0Rows.map Grid.ofRows
private theorem box11663_10_gram21_run0_eq : (box11663_10_gram17_right.bind (run row11663Orientation.signs 3 0x81b361b3b130)) = box11663_10_gram21_run0 := by decide +kernel

private theorem box11663_10_gram21_run : box11663_10_gram17_right.bind (run row11663Orientation.signs 3 0x81b361b3b130) = box11663_10_gram21_run0 :=
  box11663_10_gram21_run0_eq

private def box11663_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram21_run0 0 0 8 11 (-91106647594752) false).map Grid.toRows)
private def box11663_10_gram21_left : Option (Grid 12) := box11663_10_gram21_leftRows.map Grid.ofRows
private theorem box11663_10_gram21_left_eq : splitChild? row11663Orientation.signs box11663_10_gram21_run0 0 0 8 11 (-91106647594752) false = box11663_10_gram21_left := by decide +kernel

private def box11663_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram21_run0 0 0 8 11 (-91106647594752) true).map Grid.toRows)
private def box11663_10_gram21_right : Option (Grid 12) := box11663_10_gram21_rightRows.map Grid.ofRows
private theorem box11663_10_gram21_right_eq : splitChild? row11663Orientation.signs box11663_10_gram21_run0 0 0 8 11 (-91106647594752) true = box11663_10_gram21_right := by decide +kernel

private def box11663_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram21_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891839380813090b880b3))).map Grid.toRows)
private def box11663_10_gram22_run0 : Option (Grid 12) := box11663_10_gram22_run0Rows.map Grid.ofRows
private theorem box11663_10_gram22_run0_eq : (box11663_10_gram21_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891839380813090b880b3)) = box11663_10_gram22_run0 := by decide +kernel

private theorem box11663_10_gram22_run : box11663_10_gram21_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891839380813090b880b3) = box11663_10_gram22_run0 :=
  box11663_10_gram22_run0_eq

def box11663_10_gram22 : Tree 12 := .close 8 0x81b991b8b19891839380813090b880b3
private theorem box11663_10_gram22_checked : box11663_10_gram22.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram22_run (by decide +kernel)

private def box11663_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram21_right.bind (run row11663Orientation.signs 16 0x81b991b8b19881b991309031938091b6903161989183938096b893b890b880b3))).map Grid.toRows)
private def box11663_10_gram23_run0 : Option (Grid 12) := box11663_10_gram23_run0Rows.map Grid.ofRows
private theorem box11663_10_gram23_run0_eq : (box11663_10_gram21_right.bind (run row11663Orientation.signs 16 0x81b991b8b19881b991309031938091b6903161989183938096b893b890b880b3)) = box11663_10_gram23_run0 := by decide +kernel

private theorem box11663_10_gram23_run : box11663_10_gram21_right.bind (run row11663Orientation.signs 16 0x81b991b8b19881b991309031938091b6903161989183938096b893b890b880b3) = box11663_10_gram23_run0 :=
  box11663_10_gram23_run0_eq

def box11663_10_gram23 : Tree 12 := .close 16 0x81b991b8b19881b991309031938091b6903161989183938096b893b890b880b3
private theorem box11663_10_gram23_checked : box11663_10_gram23.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram23_run (by decide +kernel)

def box11663_10_gram21 : Tree 12 := .split 3 0x81b361b3b130 8 11 (-91106647594752) box11663_10_gram22 box11663_10_gram23
private theorem box11663_10_gram21_checked : box11663_10_gram21.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram21_run box11663_10_gram21_left_eq box11663_10_gram21_right_eq box11663_10_gram22_checked box11663_10_gram23_checked

def box11663_10_gram17 : Tree 12 := .split 1 0x90b6 3 11 (56054200753613) box11663_10_gram18 box11663_10_gram21
private theorem box11663_10_gram17_checked : box11663_10_gram17.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram17_run box11663_10_gram17_left_eq box11663_10_gram17_right_eq box11663_10_gram18_checked box11663_10_gram21_checked

def box11663_10_gram11 : Tree 12 := .split 1 0x96b8 0 11 (29295762609791) box11663_10_gram12 box11663_10_gram17
private theorem box11663_10_gram11_checked : box11663_10_gram11.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram11_run box11663_10_gram11_left_eq box11663_10_gram11_right_eq box11663_10_gram12_checked box11663_10_gram17_checked

private def box11663_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram10_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8))).map Grid.toRows)
private def box11663_10_gram24_run0 : Option (Grid 12) := box11663_10_gram24_run0Rows.map Grid.ofRows
private theorem box11663_10_gram24_run0_eq : (box11663_10_gram10_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8)) = box11663_10_gram24_run0 := by decide +kernel

private theorem box11663_10_gram24_run : box11663_10_gram10_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8) = box11663_10_gram24_run0 :=
  box11663_10_gram24_run0_eq

def box11663_10_gram24 : Tree 12 := .close 4 0x86b996b8b89696b8
private theorem box11663_10_gram24_checked : box11663_10_gram24.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram24_run (by decide +kernel)

def box11663_10_gram10 : Tree 12 := .split 0 0x0 8 11 (-68873004684585) box11663_10_gram11 box11663_10_gram24
private theorem box11663_10_gram10_checked : box11663_10_gram10.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram10_run box11663_10_gram10_left_eq box11663_10_gram10_right_eq box11663_10_gram11_checked box11663_10_gram24_checked

private def box11663_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram9_right.bind (run row11663Orientation.signs 4 0xb830b13096b8b083))).map Grid.toRows)
private def box11663_10_gram25_run0 : Option (Grid 12) := box11663_10_gram25_run0Rows.map Grid.ofRows
private theorem box11663_10_gram25_run0_eq : (box11663_10_gram9_right.bind (run row11663Orientation.signs 4 0xb830b13096b8b083)) = box11663_10_gram25_run0 := by decide +kernel

private theorem box11663_10_gram25_run : box11663_10_gram9_right.bind (run row11663Orientation.signs 4 0xb830b13096b8b083) = box11663_10_gram25_run0 :=
  box11663_10_gram25_run0_eq

private def box11663_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram25_run0 0 0 8 11 (-58704442833803) false).map Grid.toRows)
private def box11663_10_gram25_left : Option (Grid 12) := box11663_10_gram25_leftRows.map Grid.ofRows
private theorem box11663_10_gram25_left_eq : splitChild? row11663Orientation.signs box11663_10_gram25_run0 0 0 8 11 (-58704442833803) false = box11663_10_gram25_left := by decide +kernel

private def box11663_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram25_run0 0 0 8 11 (-58704442833803) true).map Grid.toRows)
private def box11663_10_gram25_right : Option (Grid 12) := box11663_10_gram25_rightRows.map Grid.ofRows
private theorem box11663_10_gram25_right_eq : splitChild? row11663Orientation.signs box11663_10_gram25_run0 0 0 8 11 (-58704442833803) true = box11663_10_gram25_right := by decide +kernel

private def box11663_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram25_left.bind (run row11663Orientation.signs 32 0x61b9b19891b6b1969186918393806170b830b130813096b860b8619890b680b370b360b391837183708387b076b0b3809380b830813060b890b681b380b370b360b3b083b380))).map Grid.toRows)
private def box11663_10_gram26_run0 : Option (Grid 12) := box11663_10_gram26_run0Rows.map Grid.ofRows
private theorem box11663_10_gram26_run0_eq : (box11663_10_gram25_left.bind (run row11663Orientation.signs 32 0x61b9b19891b6b1969186918393806170b830b130813096b860b8619890b680b370b360b391837183708387b076b0b3809380b830813060b890b681b380b370b360b3b083b380)) = box11663_10_gram26_run0 := by decide +kernel

private def box11663_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram26_run0.bind (run row11663Orientation.signs 3 0x61b9b19891b6))).map Grid.toRows)
private def box11663_10_gram26_run32 : Option (Grid 12) := box11663_10_gram26_run32Rows.map Grid.ofRows
private theorem box11663_10_gram26_run32_eq : (box11663_10_gram26_run0.bind (run row11663Orientation.signs 3 0x61b9b19891b6)) = box11663_10_gram26_run32 := by decide +kernel

private theorem box11663_10_gram26_run : box11663_10_gram25_left.bind (run row11663Orientation.signs 35 0x61b9b19891b6b1969186918393806170b830b130813096b860b8619890b680b370b360b391837183708387b076b0b3809380b830813060b890b681b380b370b360b3b083b380) = box11663_10_gram26_run32 :=
  run_from_eq row11663Orientation.signs 32 3 0x61b9b19891b6b1969186918393806170b830b130813096b860b8619890b680b370b360b391837183708387b076b0b3809380b830813060b890b681b380b370b360b3b083b380 box11663_10_gram26_run0_eq (box11663_10_gram26_run32_eq)

def box11663_10_gram26 : Tree 12 := .close 35 0x61b9b19891b6b1969186918393806170b830b130813096b860b8619890b680b370b360b391837183708387b076b0b3809380b830813060b890b681b380b370b360b3b083b380
private theorem box11663_10_gram26_checked : box11663_10_gram26.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram26_run (by decide +kernel)

private def box11663_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram25_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_10_gram27_run0 : Option (Grid 12) := box11663_10_gram27_run0Rows.map Grid.ofRows
private theorem box11663_10_gram27_run0_eq : (box11663_10_gram25_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_10_gram27_run0 := by decide +kernel

private theorem box11663_10_gram27_run : box11663_10_gram25_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_10_gram27_run0 :=
  box11663_10_gram27_run0_eq

def box11663_10_gram27 : Tree 12 := .close 1 0xb986
private theorem box11663_10_gram27_checked : box11663_10_gram27.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram27_run (by decide +kernel)

def box11663_10_gram25 : Tree 12 := .split 4 0xb830b13096b8b083 8 11 (-58704442833803) box11663_10_gram26 box11663_10_gram27
private theorem box11663_10_gram25_checked : box11663_10_gram25.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram25_run box11663_10_gram25_left_eq box11663_10_gram25_right_eq box11663_10_gram26_checked box11663_10_gram27_checked

def box11663_10_gram9 : Tree 12 := .split 1 0xb380 3 11 (87702682642977) box11663_10_gram10 box11663_10_gram25
private theorem box11663_10_gram9_checked : box11663_10_gram9.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram9_run box11663_10_gram9_left_eq box11663_10_gram9_right_eq box11663_10_gram10_checked box11663_10_gram25_checked

def box11663_10_gram5 : Tree 12 := .split 0 0x0 0 11 (-6415420491205) box11663_10_gram6 box11663_10_gram9
private theorem box11663_10_gram5_checked : box11663_10_gram5.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram5_run box11663_10_gram5_left_eq box11663_10_gram5_right_eq box11663_10_gram6_checked box11663_10_gram9_checked

def box11663_10_gram1 : Tree 12 := .split 0 0x0 8 11 (-113340290504919) box11663_10_gram2 box11663_10_gram5
theorem box11663_10_gram1_checked : box11663_10_gram1.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram1_run box11663_10_gram1_left_eq box11663_10_gram1_right_eq box11663_10_gram2_checked box11663_10_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

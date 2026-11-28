module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box13.Bounds

/-! # Gram checks for row 11394 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11394_13_gram12_run : box11394_13_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_13_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_13_gram0_right

private def box11394_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram0_right 0 0 5 10 (98040979569368) false).map Grid.toRows)
private def box11394_13_gram12_left : Option (Grid 12) := box11394_13_gram12_leftRows.map Grid.ofRows
private theorem box11394_13_gram12_left_eq : splitChild? row11394Orientation.signs box11394_13_gram0_right 0 0 5 10 (98040979569368) false = box11394_13_gram12_left := by decide +kernel

private def box11394_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram0_right 0 0 5 10 (98040979569368) true).map Grid.toRows)
private def box11394_13_gram12_right : Option (Grid 12) := box11394_13_gram12_rightRows.map Grid.ofRows
private theorem box11394_13_gram12_right_eq : splitChild? row11394Orientation.signs box11394_13_gram0_right 0 0 5 10 (98040979569368) true = box11394_13_gram12_right := by decide +kernel

private theorem box11394_13_gram13_run : box11394_13_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_13_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_13_gram12_left

private def box11394_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram12_left 0 0 5 11 (-62988567398446) false).map Grid.toRows)
private def box11394_13_gram13_left : Option (Grid 12) := box11394_13_gram13_leftRows.map Grid.ofRows
private theorem box11394_13_gram13_left_eq : splitChild? row11394Orientation.signs box11394_13_gram12_left 0 0 5 11 (-62988567398446) false = box11394_13_gram13_left := by decide +kernel

private def box11394_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram12_left 0 0 5 11 (-62988567398446) true).map Grid.toRows)
private def box11394_13_gram13_right : Option (Grid 12) := box11394_13_gram13_rightRows.map Grid.ofRows
private theorem box11394_13_gram13_right_eq : splitChild? row11394Orientation.signs box11394_13_gram12_left 0 0 5 11 (-62988567398446) true = box11394_13_gram13_right := by decide +kernel

private theorem box11394_13_gram14_run : box11394_13_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_13_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_13_gram13_left

private def box11394_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram13_left 0 0 5 10 (62861635835848) false).map Grid.toRows)
private def box11394_13_gram14_left : Option (Grid 12) := box11394_13_gram14_leftRows.map Grid.ofRows
private theorem box11394_13_gram14_left_eq : splitChild? row11394Orientation.signs box11394_13_gram13_left 0 0 5 10 (62861635835848) false = box11394_13_gram14_left := by decide +kernel

private def box11394_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram13_left 0 0 5 10 (62861635835848) true).map Grid.toRows)
private def box11394_13_gram14_right : Option (Grid 12) := box11394_13_gram14_rightRows.map Grid.ofRows
private theorem box11394_13_gram14_right_eq : splitChild? row11394Orientation.signs box11394_13_gram13_left 0 0 5 10 (62861635835848) true = box11394_13_gram14_right := by decide +kernel

private theorem box11394_13_gram15_run : box11394_13_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_13_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_13_gram14_left

private def box11394_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram14_left 0 0 5 11 (-80641705046505) false).map Grid.toRows)
private def box11394_13_gram15_left : Option (Grid 12) := box11394_13_gram15_leftRows.map Grid.ofRows
private theorem box11394_13_gram15_left_eq : splitChild? row11394Orientation.signs box11394_13_gram14_left 0 0 5 11 (-80641705046505) false = box11394_13_gram15_left := by decide +kernel

private def box11394_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram14_left 0 0 5 11 (-80641705046505) true).map Grid.toRows)
private def box11394_13_gram15_right : Option (Grid 12) := box11394_13_gram15_rightRows.map Grid.ofRows
private theorem box11394_13_gram15_right_eq : splitChild? row11394Orientation.signs box11394_13_gram14_left 0 0 5 11 (-80641705046505) true = box11394_13_gram15_right := by decide +kernel

private theorem box11394_13_gram16_run : box11394_13_gram15_left.bind (run row11394Orientation.signs 0 0x0) = box11394_13_gram15_left :=
  run_from_zero row11394Orientation.signs 0 box11394_13_gram15_left

private def box11394_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram15_left 0 0 5 10 (45271963969088) false).map Grid.toRows)
private def box11394_13_gram16_left : Option (Grid 12) := box11394_13_gram16_leftRows.map Grid.ofRows
private theorem box11394_13_gram16_left_eq : splitChild? row11394Orientation.signs box11394_13_gram15_left 0 0 5 10 (45271963969088) false = box11394_13_gram16_left := by decide +kernel

private def box11394_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram15_left 0 0 5 10 (45271963969088) true).map Grid.toRows)
private def box11394_13_gram16_right : Option (Grid 12) := box11394_13_gram16_rightRows.map Grid.ofRows
private theorem box11394_13_gram16_right_eq : splitChild? row11394Orientation.signs box11394_13_gram15_left 0 0 5 10 (45271963969088) true = box11394_13_gram16_right := by decide +kernel

private def box11394_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram16_left.bind (run row11394Orientation.signs 32 0xb2a9b2a892a8a2968296927676a572859875a265659498649764956492548273769286526452873264baa4b942a78296928697b5a4b574b564b598a586a576a572a532a5b495a26592548273425395ba65ba53a8a7b587a574a582a5))).map Grid.toRows)
private def box11394_13_gram17_run0 : Option (Grid 12) := box11394_13_gram17_run0Rows.map Grid.ofRows
private theorem box11394_13_gram17_run0_eq : (box11394_13_gram16_left.bind (run row11394Orientation.signs 32 0xb2a9b2a892a8a2968296927676a572859875a265659498649764956492548273769286526452873264baa4b942a78296928697b5a4b574b564b598a586a576a572a532a5b495a26592548273425395ba65ba53a8a7b587a574a582a5)) = box11394_13_gram17_run0 := by decide +kernel

private def box11394_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram17_run0.bind (run row11394Orientation.signs 14 0xb2a9b2a892a8a2968296927676a572859875a2656594986497649564))).map Grid.toRows)
private def box11394_13_gram17_run32 : Option (Grid 12) := box11394_13_gram17_run32Rows.map Grid.ofRows
private theorem box11394_13_gram17_run32_eq : (box11394_13_gram17_run0.bind (run row11394Orientation.signs 14 0xb2a9b2a892a8a2968296927676a572859875a2656594986497649564)) = box11394_13_gram17_run32 := by decide +kernel

private theorem box11394_13_gram17_run : box11394_13_gram16_left.bind (run row11394Orientation.signs 46 0xb2a9b2a892a8a2968296927676a572859875a265659498649764956492548273769286526452873264baa4b942a78296928697b5a4b574b564b598a586a576a572a532a5b495a26592548273425395ba65ba53a8a7b587a574a582a5) = box11394_13_gram17_run32 :=
  run_from_eq row11394Orientation.signs 32 14 0xb2a9b2a892a8a2968296927676a572859875a265659498649764956492548273769286526452873264baa4b942a78296928697b5a4b574b564b598a586a576a572a532a5b495a26592548273425395ba65ba53a8a7b587a574a582a5 box11394_13_gram17_run0_eq (box11394_13_gram17_run32_eq)

def box11394_13_gram17 : Tree 12 := .close 46 0xb2a9b2a892a8a2968296927676a572859875a265659498649764956492548273769286526452873264baa4b942a78296928697b5a4b574b564b598a586a576a572a532a5b495a26592548273425395ba65ba53a8a7b587a574a582a5
private theorem box11394_13_gram17_checked : box11394_13_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_13_gram17_run (by decide +kernel)

private def box11394_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram16_right.bind (run row11394Orientation.signs 9 0xa475647574b576a5b495a26595ba65baa7b5))).map Grid.toRows)
private def box11394_13_gram18_run0 : Option (Grid 12) := box11394_13_gram18_run0Rows.map Grid.ofRows
private theorem box11394_13_gram18_run0_eq : (box11394_13_gram16_right.bind (run row11394Orientation.signs 9 0xa475647574b576a5b495a26595ba65baa7b5)) = box11394_13_gram18_run0 := by decide +kernel

private theorem box11394_13_gram18_run : box11394_13_gram16_right.bind (run row11394Orientation.signs 9 0xa475647574b576a5b495a26595ba65baa7b5) = box11394_13_gram18_run0 :=
  box11394_13_gram18_run0_eq

private def box11394_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram18_run0 0 0 5 11 (-89468273870535) false).map Grid.toRows)
private def box11394_13_gram18_left : Option (Grid 12) := box11394_13_gram18_leftRows.map Grid.ofRows
private theorem box11394_13_gram18_left_eq : splitChild? row11394Orientation.signs box11394_13_gram18_run0 0 0 5 11 (-89468273870535) false = box11394_13_gram18_left := by decide +kernel

private def box11394_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram18_run0 0 0 5 11 (-89468273870535) true).map Grid.toRows)
private def box11394_13_gram18_right : Option (Grid 12) := box11394_13_gram18_rightRows.map Grid.ofRows
private theorem box11394_13_gram18_right_eq : splitChild? row11394Orientation.signs box11394_13_gram18_run0 0 0 5 11 (-89468273870535) true = box11394_13_gram18_right := by decide +kernel

private def box11394_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram18_left.bind (run row11394Orientation.signs 13 0x7065769465949564645295ba65ba64ba64a742a7a7b597b574b5))).map Grid.toRows)
private def box11394_13_gram19_run0 : Option (Grid 12) := box11394_13_gram19_run0Rows.map Grid.ofRows
private theorem box11394_13_gram19_run0_eq : (box11394_13_gram18_left.bind (run row11394Orientation.signs 13 0x7065769465949564645295ba65ba64ba64a742a7a7b597b574b5)) = box11394_13_gram19_run0 := by decide +kernel

private theorem box11394_13_gram19_run : box11394_13_gram18_left.bind (run row11394Orientation.signs 13 0x7065769465949564645295ba65ba64ba64a742a7a7b597b574b5) = box11394_13_gram19_run0 :=
  box11394_13_gram19_run0_eq

def box11394_13_gram19 : Tree 12 := .close 13 0x7065769465949564645295ba65ba64ba64a742a7a7b597b574b5
private theorem box11394_13_gram19_checked : box11394_13_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box11394_13_gram19_run (by decide +kernel)

private def box11394_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram18_right.bind (run row11394Orientation.signs 13 0x7065769465949564645295ba65ba64ba64a742a797b574b5b495))).map Grid.toRows)
private def box11394_13_gram20_run0 : Option (Grid 12) := box11394_13_gram20_run0Rows.map Grid.ofRows
private theorem box11394_13_gram20_run0_eq : (box11394_13_gram18_right.bind (run row11394Orientation.signs 13 0x7065769465949564645295ba65ba64ba64a742a797b574b5b495)) = box11394_13_gram20_run0 := by decide +kernel

private theorem box11394_13_gram20_run : box11394_13_gram18_right.bind (run row11394Orientation.signs 13 0x7065769465949564645295ba65ba64ba64a742a797b574b5b495) = box11394_13_gram20_run0 :=
  box11394_13_gram20_run0_eq

def box11394_13_gram20 : Tree 12 := .close 13 0x7065769465949564645295ba65ba64ba64a742a797b574b5b495
private theorem box11394_13_gram20_checked : box11394_13_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box11394_13_gram20_run (by decide +kernel)

def box11394_13_gram18 : Tree 12 := .split 9 0xa475647574b576a5b495a26595ba65baa7b5 5 11 (-89468273870535) box11394_13_gram19 box11394_13_gram20
private theorem box11394_13_gram18_checked : box11394_13_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box11394_13_gram18_run box11394_13_gram18_left_eq box11394_13_gram18_right_eq box11394_13_gram19_checked box11394_13_gram20_checked

def box11394_13_gram16 : Tree 12 := .split 0 0x0 5 10 (45271963969088) box11394_13_gram17 box11394_13_gram18
private theorem box11394_13_gram16_checked : box11394_13_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_13_gram16_run box11394_13_gram16_left_eq box11394_13_gram16_right_eq box11394_13_gram17_checked box11394_13_gram18_checked

private def box11394_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram15_right.bind (run row11394Orientation.signs 4 0x6072708195ba87b5))).map Grid.toRows)
private def box11394_13_gram21_run0 : Option (Grid 12) := box11394_13_gram21_run0Rows.map Grid.ofRows
private theorem box11394_13_gram21_run0_eq : (box11394_13_gram15_right.bind (run row11394Orientation.signs 4 0x6072708195ba87b5)) = box11394_13_gram21_run0 := by decide +kernel

private theorem box11394_13_gram21_run : box11394_13_gram15_right.bind (run row11394Orientation.signs 4 0x6072708195ba87b5) = box11394_13_gram21_run0 :=
  box11394_13_gram21_run0_eq

private def box11394_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram21_run0 0 0 5 10 (45271963969088) false).map Grid.toRows)
private def box11394_13_gram21_left : Option (Grid 12) := box11394_13_gram21_leftRows.map Grid.ofRows
private theorem box11394_13_gram21_left_eq : splitChild? row11394Orientation.signs box11394_13_gram21_run0 0 0 5 10 (45271963969088) false = box11394_13_gram21_left := by decide +kernel

private def box11394_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram21_run0 0 0 5 10 (45271963969088) true).map Grid.toRows)
private def box11394_13_gram21_right : Option (Grid 12) := box11394_13_gram21_rightRows.map Grid.ofRows
private theorem box11394_13_gram21_right_eq : splitChild? row11394Orientation.signs box11394_13_gram21_run0 0 0 5 10 (45271963969088) true = box11394_13_gram21_right := by decide +kernel

private def box11394_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram21_left.bind (run row11394Orientation.signs 21 0x982092bab2a8a2968296928686a5a2659254905482734253506298ba95ba65ba53a8b8a598a587a582a5))).map Grid.toRows)
private def box11394_13_gram22_run0 : Option (Grid 12) := box11394_13_gram22_run0Rows.map Grid.ofRows
private theorem box11394_13_gram22_run0_eq : (box11394_13_gram21_left.bind (run row11394Orientation.signs 21 0x982092bab2a8a2968296928686a5a2659254905482734253506298ba95ba65ba53a8b8a598a587a582a5)) = box11394_13_gram22_run0 := by decide +kernel

private theorem box11394_13_gram22_run : box11394_13_gram21_left.bind (run row11394Orientation.signs 21 0x982092bab2a8a2968296928686a5a2659254905482734253506298ba95ba65ba53a8b8a598a587a582a5) = box11394_13_gram22_run0 :=
  box11394_13_gram22_run0_eq

def box11394_13_gram22 : Tree 12 := .close 21 0x982092bab2a8a2968296928686a5a2659254905482734253506298ba95ba65ba53a8b8a598a587a582a5
private theorem box11394_13_gram22_checked : box11394_13_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box11394_13_gram22_run (by decide +kernel)

private def box11394_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram21_right.bind (run row11394Orientation.signs 31 0x765476926592645264ba92ba42baa4b9b4a9a4b6b2a6b496a29697649254645264ba92ba42a7b27697b5a4b574b564b576a592a5b495a26595ba65baa7b5))).map Grid.toRows)
private def box11394_13_gram23_run0 : Option (Grid 12) := box11394_13_gram23_run0Rows.map Grid.ofRows
private theorem box11394_13_gram23_run0_eq : (box11394_13_gram21_right.bind (run row11394Orientation.signs 31 0x765476926592645264ba92ba42baa4b9b4a9a4b6b2a6b496a29697649254645264ba92ba42a7b27697b5a4b574b564b576a592a5b495a26595ba65baa7b5)) = box11394_13_gram23_run0 := by decide +kernel

private theorem box11394_13_gram23_run : box11394_13_gram21_right.bind (run row11394Orientation.signs 31 0x765476926592645264ba92ba42baa4b9b4a9a4b6b2a6b496a29697649254645264ba92ba42a7b27697b5a4b574b564b576a592a5b495a26595ba65baa7b5) = box11394_13_gram23_run0 :=
  box11394_13_gram23_run0_eq

def box11394_13_gram23 : Tree 12 := .close 31 0x765476926592645264ba92ba42baa4b9b4a9a4b6b2a6b496a29697649254645264ba92ba42a7b27697b5a4b574b564b576a592a5b495a26595ba65baa7b5
private theorem box11394_13_gram23_checked : box11394_13_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box11394_13_gram23_run (by decide +kernel)

def box11394_13_gram21 : Tree 12 := .split 4 0x6072708195ba87b5 5 10 (45271963969088) box11394_13_gram22 box11394_13_gram23
private theorem box11394_13_gram21_checked : box11394_13_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_13_gram21_run box11394_13_gram21_left_eq box11394_13_gram21_right_eq box11394_13_gram22_checked box11394_13_gram23_checked

def box11394_13_gram15 : Tree 12 := .split 0 0x0 5 11 (-80641705046505) box11394_13_gram16 box11394_13_gram21
private theorem box11394_13_gram15_checked : box11394_13_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_13_gram15_run box11394_13_gram15_left_eq box11394_13_gram15_right_eq box11394_13_gram16_checked box11394_13_gram21_checked

private def box11394_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram14_right.bind (run row11394Orientation.signs 4 0x21303270708174a5))).map Grid.toRows)
private def box11394_13_gram24_run0 : Option (Grid 12) := box11394_13_gram24_run0Rows.map Grid.ofRows
private theorem box11394_13_gram24_run0_eq : (box11394_13_gram14_right.bind (run row11394Orientation.signs 4 0x21303270708174a5)) = box11394_13_gram24_run0 := by decide +kernel

private theorem box11394_13_gram24_run : box11394_13_gram14_right.bind (run row11394Orientation.signs 4 0x21303270708174a5) = box11394_13_gram24_run0 :=
  box11394_13_gram24_run0_eq

private def box11394_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram24_run0 0 0 5 11 (-80641705046505) false).map Grid.toRows)
private def box11394_13_gram24_left : Option (Grid 12) := box11394_13_gram24_leftRows.map Grid.ofRows
private theorem box11394_13_gram24_left_eq : splitChild? row11394Orientation.signs box11394_13_gram24_run0 0 0 5 11 (-80641705046505) false = box11394_13_gram24_left := by decide +kernel

private def box11394_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram24_run0 0 0 5 11 (-80641705046505) true).map Grid.toRows)
private def box11394_13_gram24_right : Option (Grid 12) := box11394_13_gram24_rightRows.map Grid.ofRows
private theorem box11394_13_gram24_right_eq : splitChild? row11394Orientation.signs box11394_13_gram24_run0 0 0 5 11 (-80641705046505) true = box11394_13_gram24_right := by decide +kernel

private def box11394_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram24_left.bind (run row11394Orientation.signs 32 0xba94a472b452b4323241213043204210a4b942b8a2b6b2a6b384a274b482a47232414031213043204210a4b974b53241403121304320b4a942a774b582a53241403121304320a4b9b4a942a7a2b6b2a674b53241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_13_gram25_run0 : Option (Grid 12) := box11394_13_gram25_run0Rows.map Grid.ofRows
private theorem box11394_13_gram25_run0_eq : (box11394_13_gram24_left.bind (run row11394Orientation.signs 32 0xba94a472b452b4323241213043204210a4b942b8a2b6b2a6b384a274b482a47232414031213043204210a4b974b53241403121304320b4a942a774b582a53241403121304320a4b9b4a942a7a2b6b2a674b53241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5)) = box11394_13_gram25_run0 := by decide +kernel

private def box11394_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram25_run0.bind (run row11394Orientation.signs 32 0xba94a472b452b4323241213043204210a4b942b8a2b6b2a6b384a274b482a47232414031213043204210a4b974b53241403121304320b4a942a774b582a53241403121304320a4b9))).map Grid.toRows)
private def box11394_13_gram25_run32 : Option (Grid 12) := box11394_13_gram25_run32Rows.map Grid.ofRows
private theorem box11394_13_gram25_run32_eq : (box11394_13_gram25_run0.bind (run row11394Orientation.signs 32 0xba94a472b452b4323241213043204210a4b942b8a2b6b2a6b384a274b482a47232414031213043204210a4b974b53241403121304320b4a942a774b582a53241403121304320a4b9)) = box11394_13_gram25_run32 := by decide +kernel

private def box11394_13_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram25_run32.bind (run row11394Orientation.signs 4 0xba94a472b452b432))).map Grid.toRows)
private def box11394_13_gram25_run64 : Option (Grid 12) := box11394_13_gram25_run64Rows.map Grid.ofRows
private theorem box11394_13_gram25_run64_eq : (box11394_13_gram25_run32.bind (run row11394Orientation.signs 4 0xba94a472b452b432)) = box11394_13_gram25_run64 := by decide +kernel

private theorem box11394_13_gram25_run : box11394_13_gram24_left.bind (run row11394Orientation.signs 68 0xba94a472b452b4323241213043204210a4b942b8a2b6b2a6b384a274b482a47232414031213043204210a4b974b53241403121304320b4a942a774b582a53241403121304320a4b9b4a942a7a2b6b2a674b53241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5) = box11394_13_gram25_run64 :=
  run_from_eq row11394Orientation.signs 32 36 0xba94a472b452b4323241213043204210a4b942b8a2b6b2a6b384a274b482a47232414031213043204210a4b974b53241403121304320b4a942a774b582a53241403121304320a4b9b4a942a7a2b6b2a674b53241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5 box11394_13_gram25_run0_eq (run_from_eq row11394Orientation.signs 32 4 0xba94a472b452b4323241213043204210a4b942b8a2b6b2a6b384a274b482a47232414031213043204210a4b974b53241403121304320b4a942a774b582a53241403121304320a4b9 box11394_13_gram25_run32_eq (box11394_13_gram25_run64_eq))

def box11394_13_gram25 : Tree 12 := .close 68 0xba94a472b452b4323241213043204210a4b942b8a2b6b2a6b384a274b482a47232414031213043204210a4b974b53241403121304320b4a942a774b582a53241403121304320a4b9b4a942a7a2b6b2a674b53241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5
private theorem box11394_13_gram25_checked : box11394_13_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box11394_13_gram25_run (by decide +kernel)

private def box11394_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram24_right.bind (run row11394Orientation.signs 3 0xb4a9a47574b5))).map Grid.toRows)
private def box11394_13_gram26_run0 : Option (Grid 12) := box11394_13_gram26_run0Rows.map Grid.ofRows
private theorem box11394_13_gram26_run0_eq : (box11394_13_gram24_right.bind (run row11394Orientation.signs 3 0xb4a9a47574b5)) = box11394_13_gram26_run0 := by decide +kernel

private theorem box11394_13_gram26_run : box11394_13_gram24_right.bind (run row11394Orientation.signs 3 0xb4a9a47574b5) = box11394_13_gram26_run0 :=
  box11394_13_gram26_run0_eq

private def box11394_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram26_run0 0 0 5 10 (80451307702608) false).map Grid.toRows)
private def box11394_13_gram26_left : Option (Grid 12) := box11394_13_gram26_leftRows.map Grid.ofRows
private theorem box11394_13_gram26_left_eq : splitChild? row11394Orientation.signs box11394_13_gram26_run0 0 0 5 10 (80451307702608) false = box11394_13_gram26_left := by decide +kernel

private def box11394_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram26_run0 0 0 5 10 (80451307702608) true).map Grid.toRows)
private def box11394_13_gram26_right : Option (Grid 12) := box11394_13_gram26_rightRows.map Grid.ofRows
private theorem box11394_13_gram26_right_eq : splitChild? row11394Orientation.signs box11394_13_gram26_run0 0 0 5 10 (80451307702608) true = box11394_13_gram26_right := by decide +kernel

private def box11394_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram26_left.bind (run row11394Orientation.signs 12 0x925442a79285a47574b586a582a5b495a26595ba65baa7b5))).map Grid.toRows)
private def box11394_13_gram27_run0 : Option (Grid 12) := box11394_13_gram27_run0Rows.map Grid.ofRows
private theorem box11394_13_gram27_run0_eq : (box11394_13_gram26_left.bind (run row11394Orientation.signs 12 0x925442a79285a47574b586a582a5b495a26595ba65baa7b5)) = box11394_13_gram27_run0 := by decide +kernel

private theorem box11394_13_gram27_run : box11394_13_gram26_left.bind (run row11394Orientation.signs 12 0x925442a79285a47574b586a582a5b495a26595ba65baa7b5) = box11394_13_gram27_run0 :=
  box11394_13_gram27_run0_eq

private def box11394_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram27_run0 0 0 5 11 (-71815136222476) false).map Grid.toRows)
private def box11394_13_gram27_left : Option (Grid 12) := box11394_13_gram27_leftRows.map Grid.ofRows
private theorem box11394_13_gram27_left_eq : splitChild? row11394Orientation.signs box11394_13_gram27_run0 0 0 5 11 (-71815136222476) false = box11394_13_gram27_left := by decide +kernel

private def box11394_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram27_run0 0 0 5 11 (-71815136222476) true).map Grid.toRows)
private def box11394_13_gram27_right : Option (Grid 12) := box11394_13_gram27_rightRows.map Grid.ofRows
private theorem box11394_13_gram27_right_eq : splitChild? row11394Orientation.signs box11394_13_gram27_run0 0 0 5 11 (-71815136222476) true = box11394_13_gram27_right := by decide +kernel

private def box11394_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram27_left.bind (run row11394Orientation.signs 16 0x76949764645265ba64ba42b8829698b597b576b574b564b582b5b8a5b495b285))).map Grid.toRows)
private def box11394_13_gram28_run0 : Option (Grid 12) := box11394_13_gram28_run0Rows.map Grid.ofRows
private theorem box11394_13_gram28_run0_eq : (box11394_13_gram27_left.bind (run row11394Orientation.signs 16 0x76949764645265ba64ba42b8829698b597b576b574b564b582b5b8a5b495b285)) = box11394_13_gram28_run0 := by decide +kernel

private theorem box11394_13_gram28_run : box11394_13_gram27_left.bind (run row11394Orientation.signs 16 0x76949764645265ba64ba42b8829698b597b576b574b564b582b5b8a5b495b285) = box11394_13_gram28_run0 :=
  box11394_13_gram28_run0_eq

def box11394_13_gram28 : Tree 12 := .close 16 0x76949764645265ba64ba42b8829698b597b576b574b564b582b5b8a5b495b285
private theorem box11394_13_gram28_checked : box11394_13_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box11394_13_gram28_run (by decide +kernel)

private def box11394_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram27_right.bind (run row11394Orientation.signs 21 0x749697b576b574b5b495647576946594645295ba65ba64ba64a742a7a7b597b576b5a4b574b564b5b495))).map Grid.toRows)
private def box11394_13_gram29_run0 : Option (Grid 12) := box11394_13_gram29_run0Rows.map Grid.ofRows
private theorem box11394_13_gram29_run0_eq : (box11394_13_gram27_right.bind (run row11394Orientation.signs 21 0x749697b576b574b5b495647576946594645295ba65ba64ba64a742a7a7b597b576b5a4b574b564b5b495)) = box11394_13_gram29_run0 := by decide +kernel

private theorem box11394_13_gram29_run : box11394_13_gram27_right.bind (run row11394Orientation.signs 21 0x749697b576b574b5b495647576946594645295ba65ba64ba64a742a7a7b597b576b5a4b574b564b5b495) = box11394_13_gram29_run0 :=
  box11394_13_gram29_run0_eq

def box11394_13_gram29 : Tree 12 := .close 21 0x749697b576b574b5b495647576946594645295ba65ba64ba64a742a7a7b597b576b5a4b574b564b5b495
private theorem box11394_13_gram29_checked : box11394_13_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box11394_13_gram29_run (by decide +kernel)

def box11394_13_gram27 : Tree 12 := .split 12 0x925442a79285a47574b586a582a5b495a26595ba65baa7b5 5 11 (-71815136222476) box11394_13_gram28 box11394_13_gram29
private theorem box11394_13_gram27_checked : box11394_13_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box11394_13_gram27_run box11394_13_gram27_left_eq box11394_13_gram27_right_eq box11394_13_gram28_checked box11394_13_gram29_checked

private def box11394_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram26_right.bind (run row11394Orientation.signs 21 0x52969265659495649254645295ba65ba64ba92baa4b9b4a964a942b892b6b2a6a2b5b8a5b4a582a5a475))).map Grid.toRows)
private def box11394_13_gram30_run0 : Option (Grid 12) := box11394_13_gram30_run0Rows.map Grid.ofRows
private theorem box11394_13_gram30_run0_eq : (box11394_13_gram26_right.bind (run row11394Orientation.signs 21 0x52969265659495649254645295ba65ba64ba92baa4b9b4a964a942b892b6b2a6a2b5b8a5b4a582a5a475)) = box11394_13_gram30_run0 := by decide +kernel

private theorem box11394_13_gram30_run : box11394_13_gram26_right.bind (run row11394Orientation.signs 21 0x52969265659495649254645295ba65ba64ba92baa4b9b4a964a942b892b6b2a6a2b5b8a5b4a582a5a475) = box11394_13_gram30_run0 :=
  box11394_13_gram30_run0_eq

def box11394_13_gram30 : Tree 12 := .close 21 0x52969265659495649254645295ba65ba64ba92baa4b9b4a964a942b892b6b2a6a2b5b8a5b4a582a5a475
private theorem box11394_13_gram30_checked : box11394_13_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_13_gram30_run (by decide +kernel)

def box11394_13_gram26 : Tree 12 := .split 3 0xb4a9a47574b5 5 10 (80451307702608) box11394_13_gram27 box11394_13_gram30
private theorem box11394_13_gram26_checked : box11394_13_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box11394_13_gram26_run box11394_13_gram26_left_eq box11394_13_gram26_right_eq box11394_13_gram27_checked box11394_13_gram30_checked

def box11394_13_gram24 : Tree 12 := .split 4 0x21303270708174a5 5 11 (-80641705046505) box11394_13_gram25 box11394_13_gram26
private theorem box11394_13_gram24_checked : box11394_13_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_13_gram24_run box11394_13_gram24_left_eq box11394_13_gram24_right_eq box11394_13_gram25_checked box11394_13_gram26_checked

def box11394_13_gram14 : Tree 12 := .split 0 0x0 5 10 (62861635835848) box11394_13_gram15 box11394_13_gram24
private theorem box11394_13_gram14_checked : box11394_13_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_13_gram14_run box11394_13_gram14_left_eq box11394_13_gram14_right_eq box11394_13_gram15_checked box11394_13_gram24_checked

private theorem box11394_13_gram31_run : box11394_13_gram13_right.bind (run row11394Orientation.signs 0 0x0) = box11394_13_gram13_right :=
  run_from_zero row11394Orientation.signs 0 box11394_13_gram13_right

private def box11394_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram13_right 0 0 5 10 (62861635835848) false).map Grid.toRows)
private def box11394_13_gram31_left : Option (Grid 12) := box11394_13_gram31_leftRows.map Grid.ofRows
private theorem box11394_13_gram31_left_eq : splitChild? row11394Orientation.signs box11394_13_gram13_right 0 0 5 10 (62861635835848) false = box11394_13_gram31_left := by decide +kernel

private def box11394_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram13_right 0 0 5 10 (62861635835848) true).map Grid.toRows)
private def box11394_13_gram31_right : Option (Grid 12) := box11394_13_gram31_rightRows.map Grid.ofRows
private theorem box11394_13_gram31_right_eq : splitChild? row11394Orientation.signs box11394_13_gram13_right 0 0 5 10 (62861635835848) true = box11394_13_gram31_right := by decide +kernel

private def box11394_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram31_left.bind (run row11394Orientation.signs 6 0xb27676a5873295ba65ba82a5))).map Grid.toRows)
private def box11394_13_gram32_run0 : Option (Grid 12) := box11394_13_gram32_run0Rows.map Grid.ofRows
private theorem box11394_13_gram32_run0_eq : (box11394_13_gram31_left.bind (run row11394Orientation.signs 6 0xb27676a5873295ba65ba82a5)) = box11394_13_gram32_run0 := by decide +kernel

private theorem box11394_13_gram32_run : box11394_13_gram31_left.bind (run row11394Orientation.signs 6 0xb27676a5873295ba65ba82a5) = box11394_13_gram32_run0 :=
  box11394_13_gram32_run0_eq

private def box11394_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram32_run0 0 0 5 11 (-45335429750387) false).map Grid.toRows)
private def box11394_13_gram32_left : Option (Grid 12) := box11394_13_gram32_leftRows.map Grid.ofRows
private theorem box11394_13_gram32_left_eq : splitChild? row11394Orientation.signs box11394_13_gram32_run0 0 0 5 11 (-45335429750387) false = box11394_13_gram32_left := by decide +kernel

private def box11394_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram32_run0 0 0 5 11 (-45335429750387) true).map Grid.toRows)
private def box11394_13_gram32_right : Option (Grid 12) := box11394_13_gram32_rightRows.map Grid.ofRows
private theorem box11394_13_gram32_right_eq : splitChild? row11394Orientation.signs box11394_13_gram32_run0 0 0 5 11 (-45335429750387) true = box11394_13_gram32_right := by decide +kernel

private def box11394_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram32_left.bind (run row11394Orientation.signs 17 0xb2768273327076b9a4b997b5b4957032958032709850905450626072708195ba87b5))).map Grid.toRows)
private def box11394_13_gram33_run0 : Option (Grid 12) := box11394_13_gram33_run0Rows.map Grid.ofRows
private theorem box11394_13_gram33_run0_eq : (box11394_13_gram32_left.bind (run row11394Orientation.signs 17 0xb2768273327076b9a4b997b5b4957032958032709850905450626072708195ba87b5)) = box11394_13_gram33_run0 := by decide +kernel

private theorem box11394_13_gram33_run : box11394_13_gram32_left.bind (run row11394Orientation.signs 17 0xb2768273327076b9a4b997b5b4957032958032709850905450626072708195ba87b5) = box11394_13_gram33_run0 :=
  box11394_13_gram33_run0_eq

private def box11394_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram33_run0 0 0 5 10 (45271963969088) false).map Grid.toRows)
private def box11394_13_gram33_left : Option (Grid 12) := box11394_13_gram33_leftRows.map Grid.ofRows
private theorem box11394_13_gram33_left_eq : splitChild? row11394Orientation.signs box11394_13_gram33_run0 0 0 5 10 (45271963969088) false = box11394_13_gram33_left := by decide +kernel

private def box11394_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram33_run0 0 0 5 10 (45271963969088) true).map Grid.toRows)
private def box11394_13_gram33_right : Option (Grid 12) := box11394_13_gram33_rightRows.map Grid.ofRows
private theorem box11394_13_gram33_right_eq : splitChild? row11394Orientation.signs box11394_13_gram33_run0 0 0 5 10 (45271963969088) true = box11394_13_gram33_right := by decide +kernel

private def box11394_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram33_left.bind (run row11394Orientation.signs 18 0x96849864645298ba86ba65ba64baa4b964b9b4a942b8b49898a6a4b5b8a586a582a565a2))).map Grid.toRows)
private def box11394_13_gram34_run0 : Option (Grid 12) := box11394_13_gram34_run0Rows.map Grid.ofRows
private theorem box11394_13_gram34_run0_eq : (box11394_13_gram33_left.bind (run row11394Orientation.signs 18 0x96849864645298ba86ba65ba64baa4b964b9b4a942b8b49898a6a4b5b8a586a582a565a2)) = box11394_13_gram34_run0 := by decide +kernel

private theorem box11394_13_gram34_run : box11394_13_gram33_left.bind (run row11394Orientation.signs 18 0x96849864645298ba86ba65ba64baa4b964b9b4a942b8b49898a6a4b5b8a586a582a565a2) = box11394_13_gram34_run0 :=
  box11394_13_gram34_run0_eq

def box11394_13_gram34 : Tree 12 := .close 18 0x96849864645298ba86ba65ba64baa4b964b9b4a942b8b49898a6a4b5b8a586a582a565a2
private theorem box11394_13_gram34_checked : box11394_13_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box11394_13_gram34_run (by decide +kernel)

private def box11394_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram33_right.bind (run row11394Orientation.signs 23 0x7065769497647692645264ba92ba42b8b2a6a296928674b564b586a592a582a5b495a2659254425395ba65ba53a8))).map Grid.toRows)
private def box11394_13_gram35_run0 : Option (Grid 12) := box11394_13_gram35_run0Rows.map Grid.ofRows
private theorem box11394_13_gram35_run0_eq : (box11394_13_gram33_right.bind (run row11394Orientation.signs 23 0x7065769497647692645264ba92ba42b8b2a6a296928674b564b586a592a582a5b495a2659254425395ba65ba53a8)) = box11394_13_gram35_run0 := by decide +kernel

private theorem box11394_13_gram35_run : box11394_13_gram33_right.bind (run row11394Orientation.signs 23 0x7065769497647692645264ba92ba42b8b2a6a296928674b564b586a592a582a5b495a2659254425395ba65ba53a8) = box11394_13_gram35_run0 :=
  box11394_13_gram35_run0_eq

def box11394_13_gram35 : Tree 12 := .close 23 0x7065769497647692645264ba92ba42b8b2a6a296928674b564b586a592a582a5b495a2659254425395ba65ba53a8
private theorem box11394_13_gram35_checked : box11394_13_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box11394_13_gram35_run (by decide +kernel)

def box11394_13_gram33 : Tree 12 := .split 17 0xb2768273327076b9a4b997b5b4957032958032709850905450626072708195ba87b5 5 10 (45271963969088) box11394_13_gram34 box11394_13_gram35
private theorem box11394_13_gram33_checked : box11394_13_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box11394_13_gram33_run box11394_13_gram33_left_eq box11394_13_gram33_right_eq box11394_13_gram34_checked box11394_13_gram35_checked

private def box11394_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram32_right.bind (run row11394Orientation.signs 26 0x706576926592976292bab2a6a29672969286a27698b582b586a5928592548273425376ba95ba65ba95b753b798b5a7b597b587b5))).map Grid.toRows)
private def box11394_13_gram36_run0 : Option (Grid 12) := box11394_13_gram36_run0Rows.map Grid.ofRows
private theorem box11394_13_gram36_run0_eq : (box11394_13_gram32_right.bind (run row11394Orientation.signs 26 0x706576926592976292bab2a6a29672969286a27698b582b586a5928592548273425376ba95ba65ba95b753b798b5a7b597b587b5)) = box11394_13_gram36_run0 := by decide +kernel

private theorem box11394_13_gram36_run : box11394_13_gram32_right.bind (run row11394Orientation.signs 26 0x706576926592976292bab2a6a29672969286a27698b582b586a5928592548273425376ba95ba65ba95b753b798b5a7b597b587b5) = box11394_13_gram36_run0 :=
  box11394_13_gram36_run0_eq

def box11394_13_gram36 : Tree 12 := .close 26 0x706576926592976292bab2a6a29672969286a27698b582b586a5928592548273425376ba95ba65ba95b753b798b5a7b597b587b5
private theorem box11394_13_gram36_checked : box11394_13_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box11394_13_gram36_run (by decide +kernel)

def box11394_13_gram32 : Tree 12 := .split 6 0xb27676a5873295ba65ba82a5 5 11 (-45335429750387) box11394_13_gram33 box11394_13_gram36
private theorem box11394_13_gram32_checked : box11394_13_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box11394_13_gram32_run box11394_13_gram32_left_eq box11394_13_gram32_right_eq box11394_13_gram33_checked box11394_13_gram36_checked

private def box11394_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram31_right.bind (run row11394Orientation.signs 3 0x425353a72130))).map Grid.toRows)
private def box11394_13_gram37_run0 : Option (Grid 12) := box11394_13_gram37_run0Rows.map Grid.ofRows
private theorem box11394_13_gram37_run0_eq : (box11394_13_gram31_right.bind (run row11394Orientation.signs 3 0x425353a72130)) = box11394_13_gram37_run0 := by decide +kernel

private theorem box11394_13_gram37_run : box11394_13_gram31_right.bind (run row11394Orientation.signs 3 0x425353a72130) = box11394_13_gram37_run0 :=
  box11394_13_gram37_run0_eq

private def box11394_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram37_run0 0 0 5 11 (-45335429750387) false).map Grid.toRows)
private def box11394_13_gram37_left : Option (Grid 12) := box11394_13_gram37_leftRows.map Grid.ofRows
private theorem box11394_13_gram37_left_eq : splitChild? row11394Orientation.signs box11394_13_gram37_run0 0 0 5 11 (-45335429750387) false = box11394_13_gram37_left := by decide +kernel

private def box11394_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram37_run0 0 0 5 11 (-45335429750387) true).map Grid.toRows)
private def box11394_13_gram37_right : Option (Grid 12) := box11394_13_gram37_rightRows.map Grid.ofRows
private theorem box11394_13_gram37_right_eq : splitChild? row11394Orientation.signs box11394_13_gram37_run0 0 0 5 11 (-45335429750387) true = box11394_13_gram37_right := by decide +kernel

private def box11394_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram37_left.bind (run row11394Orientation.signs 13 0x327087507032708132708750a2b6b27676b5708165ba87b582b5))).map Grid.toRows)
private def box11394_13_gram38_run0 : Option (Grid 12) := box11394_13_gram38_run0Rows.map Grid.ofRows
private theorem box11394_13_gram38_run0_eq : (box11394_13_gram37_left.bind (run row11394Orientation.signs 13 0x327087507032708132708750a2b6b27676b5708165ba87b582b5)) = box11394_13_gram38_run0 := by decide +kernel

private theorem box11394_13_gram38_run : box11394_13_gram37_left.bind (run row11394Orientation.signs 13 0x327087507032708132708750a2b6b27676b5708165ba87b582b5) = box11394_13_gram38_run0 :=
  box11394_13_gram38_run0_eq

private def box11394_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram38_run0 0 0 5 10 (80451307702608) false).map Grid.toRows)
private def box11394_13_gram38_left : Option (Grid 12) := box11394_13_gram38_leftRows.map Grid.ofRows
private theorem box11394_13_gram38_left_eq : splitChild? row11394Orientation.signs box11394_13_gram38_run0 0 0 5 10 (80451307702608) false = box11394_13_gram38_left := by decide +kernel

private def box11394_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram38_run0 0 0 5 10 (80451307702608) true).map Grid.toRows)
private def box11394_13_gram38_right : Option (Grid 12) := box11394_13_gram38_rightRows.map Grid.ofRows
private theorem box11394_13_gram38_right_eq : splitChild? row11394Orientation.signs box11394_13_gram38_run0 0 0 5 10 (80451307702608) true = box11394_13_gram38_right := by decide +kernel

private def box11394_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram38_left.bind (run row11394Orientation.signs 17 0x70657692659292baa2969286b27698b597b576b586a592a582a5a265925495ba65ba))).map Grid.toRows)
private def box11394_13_gram39_run0 : Option (Grid 12) := box11394_13_gram39_run0Rows.map Grid.ofRows
private theorem box11394_13_gram39_run0_eq : (box11394_13_gram38_left.bind (run row11394Orientation.signs 17 0x70657692659292baa2969286b27698b597b576b586a592a582a5a265925495ba65ba)) = box11394_13_gram39_run0 := by decide +kernel

private theorem box11394_13_gram39_run : box11394_13_gram38_left.bind (run row11394Orientation.signs 17 0x70657692659292baa2969286b27698b597b576b586a592a582a5a265925495ba65ba) = box11394_13_gram39_run0 :=
  box11394_13_gram39_run0_eq

def box11394_13_gram39 : Tree 12 := .close 17 0x70657692659292baa2969286b27698b597b576b586a592a582a5a265925495ba65ba
private theorem box11394_13_gram39_checked : box11394_13_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box11394_13_gram39_run (by decide +kernel)

private def box11394_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram38_right.bind (run row11394Orientation.signs 32 0x92656592956292869254827187502130321042b821b8b1969186b17581438172615243817081827187502130321051a721878143a172817243817081875021303210218792858143817243817081213032102187b27698b576b586a582a5b4956175a265817295ba65baa7b5b8a582a52130))).map Grid.toRows)
private def box11394_13_gram40_run0 : Option (Grid 12) := box11394_13_gram40_run0Rows.map Grid.ofRows
private theorem box11394_13_gram40_run0_eq : (box11394_13_gram38_right.bind (run row11394Orientation.signs 32 0x92656592956292869254827187502130321042b821b8b1969186b17581438172615243817081827187502130321051a721878143a172817243817081875021303210218792858143817243817081213032102187b27698b576b586a582a5b4956175a265817295ba65baa7b5b8a582a52130)) = box11394_13_gram40_run0 := by decide +kernel

private def box11394_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram40_run0.bind (run row11394Orientation.signs 25 0x92656592956292869254827187502130321042b821b8b1969186b17581438172615243817081827187502130321051a72187))).map Grid.toRows)
private def box11394_13_gram40_run32 : Option (Grid 12) := box11394_13_gram40_run32Rows.map Grid.ofRows
private theorem box11394_13_gram40_run32_eq : (box11394_13_gram40_run0.bind (run row11394Orientation.signs 25 0x92656592956292869254827187502130321042b821b8b1969186b17581438172615243817081827187502130321051a72187)) = box11394_13_gram40_run32 := by decide +kernel

private theorem box11394_13_gram40_run : box11394_13_gram38_right.bind (run row11394Orientation.signs 57 0x92656592956292869254827187502130321042b821b8b1969186b17581438172615243817081827187502130321051a721878143a172817243817081875021303210218792858143817243817081213032102187b27698b576b586a582a5b4956175a265817295ba65baa7b5b8a582a52130) = box11394_13_gram40_run32 :=
  run_from_eq row11394Orientation.signs 32 25 0x92656592956292869254827187502130321042b821b8b1969186b17581438172615243817081827187502130321051a721878143a172817243817081875021303210218792858143817243817081213032102187b27698b576b586a582a5b4956175a265817295ba65baa7b5b8a582a52130 box11394_13_gram40_run0_eq (box11394_13_gram40_run32_eq)

def box11394_13_gram40 : Tree 12 := .close 57 0x92656592956292869254827187502130321042b821b8b1969186b17581438172615243817081827187502130321051a721878143a172817243817081875021303210218792858143817243817081213032102187b27698b576b586a582a5b4956175a265817295ba65baa7b5b8a582a52130
private theorem box11394_13_gram40_checked : box11394_13_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box11394_13_gram40_run (by decide +kernel)

def box11394_13_gram38 : Tree 12 := .split 13 0x327087507032708132708750a2b6b27676b5708165ba87b582b5 5 10 (80451307702608) box11394_13_gram39 box11394_13_gram40
private theorem box11394_13_gram38_checked : box11394_13_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box11394_13_gram38_run box11394_13_gram38_left_eq box11394_13_gram38_right_eq box11394_13_gram39_checked box11394_13_gram40_checked

private def box11394_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram37_right.bind (run row11394Orientation.signs 32 0x51a7a176615265713241213051a7a1768143615265713241213051a7a17661526571324151a7a17643b5615265712130531051a7a17661523241213051a7a176506261523241213051a7a1766152327076b951a7a2b6b27697b576b57085617581734253a17260725062708195ba65ba53b787b5))).map Grid.toRows)
private def box11394_13_gram41_run0 : Option (Grid 12) := box11394_13_gram41_run0Rows.map Grid.ofRows
private theorem box11394_13_gram41_run0_eq : (box11394_13_gram37_right.bind (run row11394Orientation.signs 32 0x51a7a176615265713241213051a7a1768143615265713241213051a7a17661526571324151a7a17643b5615265712130531051a7a17661523241213051a7a176506261523241213051a7a1766152327076b951a7a2b6b27697b576b57085617581734253a17260725062708195ba65ba53b787b5)) = box11394_13_gram41_run0 := by decide +kernel

private def box11394_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram41_run0.bind (run row11394Orientation.signs 26 0x51a7a176615265713241213051a7a1768143615265713241213051a7a17661526571324151a7a17643b5615265712130531051a7))).map Grid.toRows)
private def box11394_13_gram41_run32 : Option (Grid 12) := box11394_13_gram41_run32Rows.map Grid.ofRows
private theorem box11394_13_gram41_run32_eq : (box11394_13_gram41_run0.bind (run row11394Orientation.signs 26 0x51a7a176615265713241213051a7a1768143615265713241213051a7a17661526571324151a7a17643b5615265712130531051a7)) = box11394_13_gram41_run32 := by decide +kernel

private theorem box11394_13_gram41_run : box11394_13_gram37_right.bind (run row11394Orientation.signs 58 0x51a7a176615265713241213051a7a1768143615265713241213051a7a17661526571324151a7a17643b5615265712130531051a7a17661523241213051a7a176506261523241213051a7a1766152327076b951a7a2b6b27697b576b57085617581734253a17260725062708195ba65ba53b787b5) = box11394_13_gram41_run32 :=
  run_from_eq row11394Orientation.signs 32 26 0x51a7a176615265713241213051a7a1768143615265713241213051a7a17661526571324151a7a17643b5615265712130531051a7a17661523241213051a7a176506261523241213051a7a1766152327076b951a7a2b6b27697b576b57085617581734253a17260725062708195ba65ba53b787b5 box11394_13_gram41_run0_eq (box11394_13_gram41_run32_eq)

private def box11394_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram41_run32 0 0 5 10 (80451307702608) false).map Grid.toRows)
private def box11394_13_gram41_left : Option (Grid 12) := box11394_13_gram41_leftRows.map Grid.ofRows
private theorem box11394_13_gram41_left_eq : splitChild? row11394Orientation.signs box11394_13_gram41_run32 0 0 5 10 (80451307702608) false = box11394_13_gram41_left := by decide +kernel

private def box11394_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram41_run32 0 0 5 10 (80451307702608) true).map Grid.toRows)
private def box11394_13_gram41_right : Option (Grid 12) := box11394_13_gram41_rightRows.map Grid.ofRows
private theorem box11394_13_gram41_right_eq : splitChild? row11394Orientation.signs box11394_13_gram41_run32 0 0 5 10 (80451307702608) true = box11394_13_gram41_right := by decide +kernel

private def box11394_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram41_left.bind (run row11394Orientation.signs 13 0xb2a992b7b296a296928698b586a592a582a5a265925495ba65ba))).map Grid.toRows)
private def box11394_13_gram42_run0 : Option (Grid 12) := box11394_13_gram42_run0Rows.map Grid.ofRows
private theorem box11394_13_gram42_run0_eq : (box11394_13_gram41_left.bind (run row11394Orientation.signs 13 0xb2a992b7b296a296928698b586a592a582a5a265925495ba65ba)) = box11394_13_gram42_run0 := by decide +kernel

private theorem box11394_13_gram42_run : box11394_13_gram41_left.bind (run row11394Orientation.signs 13 0xb2a992b7b296a296928698b586a592a582a5a265925495ba65ba) = box11394_13_gram42_run0 :=
  box11394_13_gram42_run0_eq

def box11394_13_gram42 : Tree 12 := .close 13 0xb2a992b7b296a296928698b586a592a582a5a265925495ba65ba
private theorem box11394_13_gram42_checked : box11394_13_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box11394_13_gram42_run (by decide +kernel)

private def box11394_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram41_right.bind (run row11394Orientation.signs 27 0xb196b186918686a5b17561758172865261526571827187212130321065ba21b851a7a17698b5b8a582a5b1a5b1756152827187502130))).map Grid.toRows)
private def box11394_13_gram43_run0 : Option (Grid 12) := box11394_13_gram43_run0Rows.map Grid.ofRows
private theorem box11394_13_gram43_run0_eq : (box11394_13_gram41_right.bind (run row11394Orientation.signs 27 0xb196b186918686a5b17561758172865261526571827187212130321065ba21b851a7a17698b5b8a582a5b1a5b1756152827187502130)) = box11394_13_gram43_run0 := by decide +kernel

private theorem box11394_13_gram43_run : box11394_13_gram41_right.bind (run row11394Orientation.signs 27 0xb196b186918686a5b17561758172865261526571827187212130321065ba21b851a7a17698b5b8a582a5b1a5b1756152827187502130) = box11394_13_gram43_run0 :=
  box11394_13_gram43_run0_eq

def box11394_13_gram43 : Tree 12 := .close 27 0xb196b186918686a5b17561758172865261526571827187212130321065ba21b851a7a17698b5b8a582a5b1a5b1756152827187502130
private theorem box11394_13_gram43_checked : box11394_13_gram43.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box11394_13_gram43_run (by decide +kernel)

def box11394_13_gram41 : Tree 12 := .split 58 0x51a7a176615265713241213051a7a1768143615265713241213051a7a17661526571324151a7a17643b5615265712130531051a7a17661523241213051a7a176506261523241213051a7a1766152327076b951a7a2b6b27697b576b57085617581734253a17260725062708195ba65ba53b787b5 5 10 (80451307702608) box11394_13_gram42 box11394_13_gram43
private theorem box11394_13_gram41_checked : box11394_13_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box11394_13_gram41_run box11394_13_gram41_left_eq box11394_13_gram41_right_eq box11394_13_gram42_checked box11394_13_gram43_checked

def box11394_13_gram37 : Tree 12 := .split 3 0x425353a72130 5 11 (-45335429750387) box11394_13_gram38 box11394_13_gram41
private theorem box11394_13_gram37_checked : box11394_13_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box11394_13_gram37_run box11394_13_gram37_left_eq box11394_13_gram37_right_eq box11394_13_gram38_checked box11394_13_gram41_checked

def box11394_13_gram31 : Tree 12 := .split 0 0x0 5 10 (62861635835848) box11394_13_gram32 box11394_13_gram37
private theorem box11394_13_gram31_checked : box11394_13_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_13_gram31_run box11394_13_gram31_left_eq box11394_13_gram31_right_eq box11394_13_gram32_checked box11394_13_gram37_checked

def box11394_13_gram13 : Tree 12 := .split 0 0x0 5 11 (-62988567398446) box11394_13_gram14 box11394_13_gram31
private theorem box11394_13_gram13_checked : box11394_13_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_13_gram13_run box11394_13_gram13_left_eq box11394_13_gram13_right_eq box11394_13_gram14_checked box11394_13_gram31_checked

private def box11394_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram12_right.bind (run row11394Orientation.signs 32 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320a1723241403121304320403143208753425353a853a7a175))).map Grid.toRows)
private def box11394_13_gram44_run0 : Option (Grid 12) := box11394_13_gram44_run0Rows.map Grid.ofRows
private theorem box11394_13_gram44_run0_eq : (box11394_13_gram12_right.bind (run row11394Orientation.signs 32 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320a1723241403121304320403143208753425353a853a7a175)) = box11394_13_gram44_run0 := by decide +kernel

private def box11394_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram44_run0.bind (run row11394Orientation.signs 4 0x3241403121304320))).map Grid.toRows)
private def box11394_13_gram44_run32 : Option (Grid 12) := box11394_13_gram44_run32Rows.map Grid.ofRows
private theorem box11394_13_gram44_run32_eq : (box11394_13_gram44_run0.bind (run row11394Orientation.signs 4 0x3241403121304320)) = box11394_13_gram44_run32 := by decide +kernel

private theorem box11394_13_gram44_run : box11394_13_gram12_right.bind (run row11394Orientation.signs 36 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320a1723241403121304320403143208753425353a853a7a175) = box11394_13_gram44_run32 :=
  run_from_eq row11394Orientation.signs 32 4 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320a1723241403121304320403143208753425353a853a7a175 box11394_13_gram44_run0_eq (box11394_13_gram44_run32_eq)

private def box11394_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram44_run32 0 0 5 11 (-62988567398446) false).map Grid.toRows)
private def box11394_13_gram44_left : Option (Grid 12) := box11394_13_gram44_leftRows.map Grid.ofRows
private theorem box11394_13_gram44_left_eq : splitChild? row11394Orientation.signs box11394_13_gram44_run32 0 0 5 11 (-62988567398446) false = box11394_13_gram44_left := by decide +kernel

private def box11394_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram44_run32 0 0 5 11 (-62988567398446) true).map Grid.toRows)
private def box11394_13_gram44_right : Option (Grid 12) := box11394_13_gram44_rightRows.map Grid.ofRows
private theorem box11394_13_gram44_right_eq : splitChild? row11394Orientation.signs box11394_13_gram44_run32 0 0 5 11 (-62988567398446) true = box11394_13_gram44_right := by decide +kernel

private def box11394_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram44_left.bind (run row11394Orientation.signs 29 0x312021b8b2a682a5b1948143a5b2b172915221304320321095ba92ba42baa4b9b4a951a721a7a2b692b6b2a6a4b5a2b582b5b4a5b1a5a172a571))).map Grid.toRows)
private def box11394_13_gram45_run0 : Option (Grid 12) := box11394_13_gram45_run0Rows.map Grid.ofRows
private theorem box11394_13_gram45_run0_eq : (box11394_13_gram44_left.bind (run row11394Orientation.signs 29 0x312021b8b2a682a5b1948143a5b2b172915221304320321095ba92ba42baa4b9b4a951a721a7a2b692b6b2a6a4b5a2b582b5b4a5b1a5a172a571)) = box11394_13_gram45_run0 := by decide +kernel

private theorem box11394_13_gram45_run : box11394_13_gram44_left.bind (run row11394Orientation.signs 29 0x312021b8b2a682a5b1948143a5b2b172915221304320321095ba92ba42baa4b9b4a951a721a7a2b692b6b2a6a4b5a2b582b5b4a5b1a5a172a571) = box11394_13_gram45_run0 :=
  box11394_13_gram45_run0_eq

def box11394_13_gram45 : Tree 12 := .close 29 0x312021b8b2a682a5b1948143a5b2b172915221304320321095ba92ba42baa4b9b4a951a721a7a2b692b6b2a6a4b5a2b582b5b4a5b1a5a172a571
private theorem box11394_13_gram45_checked : box11394_13_gram45.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box11394_13_gram45_run (by decide +kernel)

private def box11394_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram44_right.bind (run row11394Orientation.signs 32 0x312021b8b2a682a5a285b175814381b251b2b152b132a571827121304320321042b821b8a2b6b2a682a5b1a5a285b175814381b2a172a57182714031213043203210b4a942b821b851a7a2b6b2a6a4b582a5b1a5a285b175a1728172a57182712130b4a951a7a2b6b2a6a4b582a5a2858143a172a5718271324121304320b4a9a2b6b2a6a4b5a2858271324140312130432087b58143a172a5713241403121304320))).map Grid.toRows)
private def box11394_13_gram46_run0 : Option (Grid 12) := box11394_13_gram46_run0Rows.map Grid.ofRows
private theorem box11394_13_gram46_run0_eq : (box11394_13_gram44_right.bind (run row11394Orientation.signs 32 0x312021b8b2a682a5a285b175814381b251b2b152b132a571827121304320321042b821b8a2b6b2a682a5b1a5a285b175814381b2a172a57182714031213043203210b4a942b821b851a7a2b6b2a6a4b582a5b1a5a285b175a1728172a57182712130b4a951a7a2b6b2a6a4b582a5a2858143a172a5718271324121304320b4a9a2b6b2a6a4b5a2858271324140312130432087b58143a172a5713241403121304320)) = box11394_13_gram46_run0 := by decide +kernel

private def box11394_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram46_run0.bind (run row11394Orientation.signs 32 0x312021b8b2a682a5a285b175814381b251b2b152b132a571827121304320321042b821b8a2b6b2a682a5b1a5a285b175814381b2a172a57182714031213043203210b4a942b821b851a7a2b6b2a6a4b582a5b1a5a285b175a1728172a57182712130))).map Grid.toRows)
private def box11394_13_gram46_run32 : Option (Grid 12) := box11394_13_gram46_run32Rows.map Grid.ofRows
private theorem box11394_13_gram46_run32_eq : (box11394_13_gram46_run0.bind (run row11394Orientation.signs 32 0x312021b8b2a682a5a285b175814381b251b2b152b132a571827121304320321042b821b8a2b6b2a682a5b1a5a285b175814381b2a172a57182714031213043203210b4a942b821b851a7a2b6b2a6a4b582a5b1a5a285b175a1728172a57182712130)) = box11394_13_gram46_run32 := by decide +kernel

private def box11394_13_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_gram46_run32.bind (run row11394Orientation.signs 17 0x312021b8b2a682a5a285b175814381b251b2b152b132a571827121304320321042b8))).map Grid.toRows)
private def box11394_13_gram46_run64 : Option (Grid 12) := box11394_13_gram46_run64Rows.map Grid.ofRows
private theorem box11394_13_gram46_run64_eq : (box11394_13_gram46_run32.bind (run row11394Orientation.signs 17 0x312021b8b2a682a5a285b175814381b251b2b152b132a571827121304320321042b8)) = box11394_13_gram46_run64 := by decide +kernel

private theorem box11394_13_gram46_run : box11394_13_gram44_right.bind (run row11394Orientation.signs 81 0x312021b8b2a682a5a285b175814381b251b2b152b132a571827121304320321042b821b8a2b6b2a682a5b1a5a285b175814381b2a172a57182714031213043203210b4a942b821b851a7a2b6b2a6a4b582a5b1a5a285b175a1728172a57182712130b4a951a7a2b6b2a6a4b582a5a2858143a172a5718271324121304320b4a9a2b6b2a6a4b5a2858271324140312130432087b58143a172a5713241403121304320) = box11394_13_gram46_run64 :=
  run_from_eq row11394Orientation.signs 32 49 0x312021b8b2a682a5a285b175814381b251b2b152b132a571827121304320321042b821b8a2b6b2a682a5b1a5a285b175814381b2a172a57182714031213043203210b4a942b821b851a7a2b6b2a6a4b582a5b1a5a285b175a1728172a57182712130b4a951a7a2b6b2a6a4b582a5a2858143a172a5718271324121304320b4a9a2b6b2a6a4b5a2858271324140312130432087b58143a172a5713241403121304320 box11394_13_gram46_run0_eq (run_from_eq row11394Orientation.signs 32 17 0x312021b8b2a682a5a285b175814381b251b2b152b132a571827121304320321042b821b8a2b6b2a682a5b1a5a285b175814381b2a172a57182714031213043203210b4a942b821b851a7a2b6b2a6a4b582a5b1a5a285b175a1728172a57182712130 box11394_13_gram46_run32_eq (box11394_13_gram46_run64_eq))

def box11394_13_gram46 : Tree 12 := .close 81 0x312021b8b2a682a5a285b175814381b251b2b152b132a571827121304320321042b821b8a2b6b2a682a5b1a5a285b175814381b2a172a57182714031213043203210b4a942b821b851a7a2b6b2a6a4b582a5b1a5a285b175a1728172a57182712130b4a951a7a2b6b2a6a4b582a5a2858143a172a5718271324121304320b4a9a2b6b2a6a4b5a2858271324140312130432087b58143a172a5713241403121304320
private theorem box11394_13_gram46_checked : box11394_13_gram46.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box11394_13_gram46_run (by decide +kernel)

def box11394_13_gram44 : Tree 12 := .split 36 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320a1723241403121304320403143208753425353a853a7a175 5 11 (-62988567398446) box11394_13_gram45 box11394_13_gram46
private theorem box11394_13_gram44_checked : box11394_13_gram44.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_13_gram44_run box11394_13_gram44_left_eq box11394_13_gram44_right_eq box11394_13_gram45_checked box11394_13_gram46_checked

def box11394_13_gram12 : Tree 12 := .split 0 0x0 5 10 (98040979569368) box11394_13_gram13 box11394_13_gram44
theorem box11394_13_gram12_checked : box11394_13_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_13_gram12_run box11394_13_gram12_left_eq box11394_13_gram12_right_eq box11394_13_gram13_checked box11394_13_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

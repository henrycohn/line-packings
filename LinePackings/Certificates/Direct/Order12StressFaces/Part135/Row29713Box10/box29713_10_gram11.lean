module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box10.Bounds

/-! # Gram checks for row 29713 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29713_10_gram11_run : box29713_10_gram1_right.bind (run row29713Orientation.signs 0 0x0) = box29713_10_gram1_right :=
  run_from_zero row29713Orientation.signs 0 box29713_10_gram1_right

private def box29713_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram1_right 0 0 1 10 (72108931745805) false).map Grid.toRows)
private def box29713_10_gram11_left : Option (Grid 12) := box29713_10_gram11_leftRows.map Grid.ofRows
private theorem box29713_10_gram11_left_eq : splitChild? row29713Orientation.signs box29713_10_gram1_right 0 0 1 10 (72108931745805) false = box29713_10_gram11_left := by decide +kernel

private def box29713_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram1_right 0 0 1 10 (72108931745805) true).map Grid.toRows)
private def box29713_10_gram11_right : Option (Grid 12) := box29713_10_gram11_rightRows.map Grid.ofRows
private theorem box29713_10_gram11_right_eq : splitChild? row29713Orientation.signs box29713_10_gram1_right 0 0 1 10 (72108931745805) true = box29713_10_gram11_right := by decide +kernel

private def box29713_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram11_left.bind (run row29713Orientation.signs 18 0xa470a41040a7a093708287a180a140a1a891a451a931a031903171a091a3a193a9b190a1))).map Grid.toRows)
private def box29713_10_gram12_run0 : Option (Grid 12) := box29713_10_gram12_run0Rows.map Grid.ofRows
private theorem box29713_10_gram12_run0_eq : (box29713_10_gram11_left.bind (run row29713Orientation.signs 18 0xa470a41040a7a093708287a180a140a1a891a451a931a031903171a091a3a193a9b190a1)) = box29713_10_gram12_run0 := by decide +kernel

private theorem box29713_10_gram12_run : box29713_10_gram11_left.bind (run row29713Orientation.signs 18 0xa470a41040a7a093708287a180a140a1a891a451a931a031903171a091a3a193a9b190a1) = box29713_10_gram12_run0 :=
  box29713_10_gram12_run0_eq

def box29713_10_gram12 : Tree 12 := .close 18 0xa470a41040a7a093708287a180a140a1a891a451a931a031903171a091a3a193a9b190a1
private theorem box29713_10_gram12_checked : box29713_10_gram12.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box29713_10_gram12_run (by decide +kernel)

private theorem box29713_10_gram13_run : box29713_10_gram11_right.bind (run row29713Orientation.signs 0 0x0) = box29713_10_gram11_right :=
  run_from_zero row29713Orientation.signs 0 box29713_10_gram11_right

private def box29713_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram11_right 0 0 5 10 (-61038322784906) false).map Grid.toRows)
private def box29713_10_gram13_left : Option (Grid 12) := box29713_10_gram13_leftRows.map Grid.ofRows
private theorem box29713_10_gram13_left_eq : splitChild? row29713Orientation.signs box29713_10_gram11_right 0 0 5 10 (-61038322784906) false = box29713_10_gram13_left := by decide +kernel

private def box29713_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram11_right 0 0 5 10 (-61038322784906) true).map Grid.toRows)
private def box29713_10_gram13_right : Option (Grid 12) := box29713_10_gram13_rightRows.map Grid.ofRows
private theorem box29713_10_gram13_right_eq : splitChild? row29713Orientation.signs box29713_10_gram11_right 0 0 5 10 (-61038322784906) true = box29713_10_gram13_right := by decide +kernel

private theorem box29713_10_gram14_run : box29713_10_gram13_left.bind (run row29713Orientation.signs 0 0x0) = box29713_10_gram13_left :=
  run_from_zero row29713Orientation.signs 0 box29713_10_gram13_left

private def box29713_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram13_left 0 0 1 10 (93864307418536) false).map Grid.toRows)
private def box29713_10_gram14_left : Option (Grid 12) := box29713_10_gram14_leftRows.map Grid.ofRows
private theorem box29713_10_gram14_left_eq : splitChild? row29713Orientation.signs box29713_10_gram13_left 0 0 1 10 (93864307418536) false = box29713_10_gram14_left := by decide +kernel

private def box29713_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram13_left 0 0 1 10 (93864307418536) true).map Grid.toRows)
private def box29713_10_gram14_right : Option (Grid 12) := box29713_10_gram14_rightRows.map Grid.ofRows
private theorem box29713_10_gram14_right_eq : splitChild? row29713Orientation.signs box29713_10_gram13_left 0 0 1 10 (93864307418536) true = box29713_10_gram14_right := by decide +kernel

private def box29713_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram14_left.bind (run row29713Orientation.signs 24 0x80a1a541a470b6a5a87440a1a470b07587b197a190a150a140a1504171a0a47097a391a3a9b1a8b140a1a451a931a031))).map Grid.toRows)
private def box29713_10_gram15_run0 : Option (Grid 12) := box29713_10_gram15_run0Rows.map Grid.ofRows
private theorem box29713_10_gram15_run0_eq : (box29713_10_gram14_left.bind (run row29713Orientation.signs 24 0x80a1a541a470b6a5a87440a1a470b07587b197a190a150a140a1504171a0a47097a391a3a9b1a8b140a1a451a931a031)) = box29713_10_gram15_run0 := by decide +kernel

private theorem box29713_10_gram15_run : box29713_10_gram14_left.bind (run row29713Orientation.signs 24 0x80a1a541a470b6a5a87440a1a470b07587b197a190a150a140a1504171a0a47097a391a3a9b1a8b140a1a451a931a031) = box29713_10_gram15_run0 :=
  box29713_10_gram15_run0_eq

private def box29713_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram15_run0 0 0 5 10 (-82075552410287) false).map Grid.toRows)
private def box29713_10_gram15_left : Option (Grid 12) := box29713_10_gram15_leftRows.map Grid.ofRows
private theorem box29713_10_gram15_left_eq : splitChild? row29713Orientation.signs box29713_10_gram15_run0 0 0 5 10 (-82075552410287) false = box29713_10_gram15_left := by decide +kernel

private def box29713_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram15_run0 0 0 5 10 (-82075552410287) true).map Grid.toRows)
private def box29713_10_gram15_right : Option (Grid 12) := box29713_10_gram15_rightRows.map Grid.ofRows
private theorem box29713_10_gram15_right_eq : splitChild? row29713Orientation.signs box29713_10_gram15_run0 0 0 5 10 (-82075552410287) true = box29713_10_gram15_right := by decide +kernel

private def box29713_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram15_left.bind (run row29713Orientation.signs 32 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470754060ba95b7b097948664b576a5b165978450438672706294a143a140a1b7a097a0b4a0a470754060bab097948664b576a5b4a561a5b0a5978450437082867294a143a180a140a1b7a097a0b4a0a470754061a8b097948664b576a5b4a5b0a581a49784a87450437082a8b194a143a180a140a1b891b7a097a0a47096ba948676b564b581a480a4a874708290a180a140a19681a931b7a0b4a0a47096ba80a4a87491a3b0937082a9b1a8b187b1b891b6a5b3a5b1a561a5b0a5b36553a150a1))).map Grid.toRows)
private def box29713_10_gram16_run0 : Option (Grid 12) := box29713_10_gram16_run0Rows.map Grid.ofRows
private theorem box29713_10_gram16_run0_eq : (box29713_10_gram15_left.bind (run row29713Orientation.signs 32 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470754060ba95b7b097948664b576a5b165978450438672706294a143a140a1b7a097a0b4a0a470754060bab097948664b576a5b4a561a5b0a5978450437082867294a143a180a140a1b7a097a0b4a0a470754061a8b097948664b576a5b4a5b0a581a49784a87450437082a8b194a143a180a140a1b891b7a097a0a47096ba948676b564b581a480a4a874708290a180a140a19681a931b7a0b4a0a47096ba80a4a87491a3b0937082a9b1a8b187b1b891b6a5b3a5b1a561a5b0a5b36553a150a1)) = box29713_10_gram16_run0 := by decide +kernel

private def box29713_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram16_run0.bind (run row29713Orientation.signs 32 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470754060ba95b7b097948664b576a5b165978450438672706294a143a140a1b7a097a0b4a0a470754060bab097948664b576a5b4a561a5b0a5978450437082867294a143a180a140a1b7a097a0b4a0a470754061a8b097948664b576a5b4a5b0a581a49784a87450437082a8b194a143a180a140a1b891b7a097a0a47096ba9486))).map Grid.toRows)
private def box29713_10_gram16_run32 : Option (Grid 12) := box29713_10_gram16_run32Rows.map Grid.ofRows
private theorem box29713_10_gram16_run32_eq : (box29713_10_gram16_run0.bind (run row29713Orientation.signs 32 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470754060ba95b7b097948664b576a5b165978450438672706294a143a140a1b7a097a0b4a0a470754060bab097948664b576a5b4a561a5b0a5978450437082867294a143a180a140a1b7a097a0b4a0a470754061a8b097948664b576a5b4a5b0a581a49784a87450437082a8b194a143a180a140a1b891b7a097a0a47096ba9486)) = box29713_10_gram16_run32 := by decide +kernel

private def box29713_10_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram16_run32.bind (run row29713Orientation.signs 32 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470754060ba95b7b097948664b576a5b165978450438672706294a143a140a1b7a097a0b4a0a470754060bab097948664b576a5b4a561a5b0a59784504370828672))).map Grid.toRows)
private def box29713_10_gram16_run64 : Option (Grid 12) := box29713_10_gram16_run64Rows.map Grid.ofRows
private theorem box29713_10_gram16_run64_eq : (box29713_10_gram16_run32.bind (run row29713Orientation.signs 32 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470754060ba95b7b097948664b576a5b165978450438672706294a143a140a1b7a097a0b4a0a470754060bab097948664b576a5b4a561a5b0a59784504370828672)) = box29713_10_gram16_run64 := by decide +kernel

private def box29713_10_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram16_run64.bind (run row29713Orientation.signs 32 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470))).map Grid.toRows)
private def box29713_10_gram16_run96 : Option (Grid 12) := box29713_10_gram16_run96Rows.map Grid.ofRows
private theorem box29713_10_gram16_run96_eq : (box29713_10_gram16_run64.bind (run row29713Orientation.signs 32 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470)) = box29713_10_gram16_run96 := by decide +kernel

private def box29713_10_gram16_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram16_run96.bind (run row29713Orientation.signs 6 0x9451954195b7948696b564b5))).map Grid.toRows)
private def box29713_10_gram16_run128 : Option (Grid 12) := box29713_10_gram16_run128Rows.map Grid.ofRows
private theorem box29713_10_gram16_run128_eq : (box29713_10_gram16_run96.bind (run row29713Orientation.signs 6 0x9451954195b7948696b564b5)) = box29713_10_gram16_run128 := by decide +kernel

private theorem box29713_10_gram16_run : box29713_10_gram15_left.bind (run row29713Orientation.signs 134 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470754060ba95b7b097948664b576a5b165978450438672706294a143a140a1b7a097a0b4a0a470754060bab097948664b576a5b4a561a5b0a5978450437082867294a143a180a140a1b7a097a0b4a0a470754061a8b097948664b576a5b4a5b0a581a49784a87450437082a8b194a143a180a140a1b891b7a097a0a47096ba948676b564b581a480a4a874708290a180a140a19681a931b7a0b4a0a47096ba80a4a87491a3b0937082a9b1a8b187b1b891b6a5b3a5b1a561a5b0a5b36553a150a1) = box29713_10_gram16_run128 :=
  run_from_eq row29713Orientation.signs 32 102 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470754060ba95b7b097948664b576a5b165978450438672706294a143a140a1b7a097a0b4a0a470754060bab097948664b576a5b4a561a5b0a5978450437082867294a143a180a140a1b7a097a0b4a0a470754061a8b097948664b576a5b4a5b0a581a49784a87450437082a8b194a143a180a140a1b891b7a097a0a47096ba948676b564b581a480a4a874708290a180a140a19681a931b7a0b4a0a47096ba80a4a87491a3b0937082a9b1a8b187b1b891b6a5b3a5b1a561a5b0a5b36553a150a1 box29713_10_gram16_run0_eq (run_from_eq row29713Orientation.signs 32 70 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470754060ba95b7b097948664b576a5b165978450438672706294a143a140a1b7a097a0b4a0a470754060bab097948664b576a5b4a561a5b0a5978450437082867294a143a180a140a1b7a097a0b4a0a470754061a8b097948664b576a5b4a5b0a581a49784a87450437082a8b194a143a180a140a1b891b7a097a0a47096ba9486 box29713_10_gram16_run32_eq (run_from_eq row29713Orientation.signs 32 38 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470754060ba95b7b097948664b576a5b165978450438672706294a143a140a1b7a097a0b4a0a470754060bab097948664b576a5b4a561a5b0a59784504370828672 box29713_10_gram16_run64_eq (run_from_eq row29713Orientation.signs 32 6 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470 box29713_10_gram16_run96_eq (box29713_10_gram16_run128_eq))))

def box29713_10_gram16 : Tree 12 := .close 134 0x9451954195b7948696b564b5b495759497849154867294a19541a931b7a097a0b4a0a47095b7b097948664b576a5b495978491a386727062a9b197b194a1b0a140a19541b7a0b4a071a0a470754060ba95b7b097948664b576a5b165978450438672706294a143a140a1b7a097a0b4a0a470754060bab097948664b576a5b4a561a5b0a5978450437082867294a143a180a140a1b7a097a0b4a0a470754061a8b097948664b576a5b4a5b0a581a49784a87450437082a8b194a143a180a140a1b891b7a097a0a47096ba948676b564b581a480a4a874708290a180a140a19681a931b7a0b4a0a47096ba80a4a87491a3b0937082a9b1a8b187b1b891b6a5b3a5b1a561a5b0a5b36553a150a1
private theorem box29713_10_gram16_checked : box29713_10_gram16.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box29713_10_gram16_run (by decide +kernel)

private def box29713_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram15_right.bind (run row29713Orientation.signs 8 0xa19881a4a874a9b1a8b1b891b1a5a451))).map Grid.toRows)
private def box29713_10_gram17_run0 : Option (Grid 12) := box29713_10_gram17_run0Rows.map Grid.ofRows
private theorem box29713_10_gram17_run0_eq : (box29713_10_gram15_right.bind (run row29713Orientation.signs 8 0xa19881a4a874a9b1a8b1b891b1a5a451)) = box29713_10_gram17_run0 := by decide +kernel

private theorem box29713_10_gram17_run : box29713_10_gram15_right.bind (run row29713Orientation.signs 8 0xa19881a4a874a9b1a8b1b891b1a5a451) = box29713_10_gram17_run0 :=
  box29713_10_gram17_run0_eq

def box29713_10_gram17 : Tree 12 := .close 8 0xa19881a4a874a9b1a8b1b891b1a5a451
private theorem box29713_10_gram17_checked : box29713_10_gram17.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box29713_10_gram17_run (by decide +kernel)

def box29713_10_gram15 : Tree 12 := .split 24 0x80a1a541a470b6a5a87440a1a470b07587b197a190a150a140a1504171a0a47097a391a3a9b1a8b140a1a451a931a031 5 10 (-82075552410287) box29713_10_gram16 box29713_10_gram17
private theorem box29713_10_gram15_checked : box29713_10_gram15.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box29713_10_gram15_run box29713_10_gram15_left_eq box29713_10_gram15_right_eq box29713_10_gram16_checked box29713_10_gram17_checked

private def box29713_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram14_right.bind (run row29713Orientation.signs 6 0x5041a47040a1a470a931a031))).map Grid.toRows)
private def box29713_10_gram18_run0 : Option (Grid 12) := box29713_10_gram18_run0Rows.map Grid.ofRows
private theorem box29713_10_gram18_run0_eq : (box29713_10_gram14_right.bind (run row29713Orientation.signs 6 0x5041a47040a1a470a931a031)) = box29713_10_gram18_run0 := by decide +kernel

private theorem box29713_10_gram18_run : box29713_10_gram14_right.bind (run row29713Orientation.signs 6 0x5041a47040a1a470a931a031) = box29713_10_gram18_run0 :=
  box29713_10_gram18_run0_eq

private def box29713_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram18_run0 0 0 5 10 (-79354624745234) false).map Grid.toRows)
private def box29713_10_gram18_left : Option (Grid 12) := box29713_10_gram18_leftRows.map Grid.ofRows
private theorem box29713_10_gram18_left_eq : splitChild? row29713Orientation.signs box29713_10_gram18_run0 0 0 5 10 (-79354624745234) false = box29713_10_gram18_left := by decide +kernel

private def box29713_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram18_run0 0 0 5 10 (-79354624745234) true).map Grid.toRows)
private def box29713_10_gram18_right : Option (Grid 12) := box29713_10_gram18_rightRows.map Grid.ofRows
private theorem box29713_10_gram18_right_eq : splitChild? row29713Orientation.signs box29713_10_gram18_run0 0 0 5 10 (-79354624745234) true = box29713_10_gram18_right := by decide +kernel

private def box29713_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram18_left.bind (run row29713Orientation.signs 3 0xb36596bab6a5))).map Grid.toRows)
private def box29713_10_gram19_run0 : Option (Grid 12) := box29713_10_gram19_run0Rows.map Grid.ofRows
private theorem box29713_10_gram19_run0_eq : (box29713_10_gram18_left.bind (run row29713Orientation.signs 3 0xb36596bab6a5)) = box29713_10_gram19_run0 := by decide +kernel

private theorem box29713_10_gram19_run : box29713_10_gram18_left.bind (run row29713Orientation.signs 3 0xb36596bab6a5) = box29713_10_gram19_run0 :=
  box29713_10_gram19_run0_eq

private def box29713_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram19_run0 0 0 1 10 (104741995254902) false).map Grid.toRows)
private def box29713_10_gram19_left : Option (Grid 12) := box29713_10_gram19_leftRows.map Grid.ofRows
private theorem box29713_10_gram19_left_eq : splitChild? row29713Orientation.signs box29713_10_gram19_run0 0 0 1 10 (104741995254902) false = box29713_10_gram19_left := by decide +kernel

private def box29713_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram19_run0 0 0 1 10 (104741995254902) true).map Grid.toRows)
private def box29713_10_gram19_right : Option (Grid 12) := box29713_10_gram19_rightRows.map Grid.ofRows
private theorem box29713_10_gram19_right_eq : splitChild? row29713Orientation.signs box29713_10_gram19_run0 0 0 1 10 (104741995254902) true = box29713_10_gram19_right := by decide +kernel

private def box29713_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram19_left.bind (run row29713Orientation.signs 32 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a8646043504386727062a8b187a143a1b8917541b4a071a0a47064b576a5b0a58174a8646043504386727062a8b187a143a1b8917541b4a071a0a470b8a664b576a5b0a58174a864604350437062a8b187a143a1b8917541b4a071a0a47060bab8a685a68174a864604386727062a8b187b164b576a5b0a56043504343a1b8917541b7a0b4a071a0a47064b5b0a5817450437062604387b143a1b7a0b4a071a0a47064b57062b4a060ba76a5b0a5a874504176a0a47060baa9b1b0a150a140a1a031))).map Grid.toRows)
private def box29713_10_gram20_run0 : Option (Grid 12) := box29713_10_gram20_run0Rows.map Grid.ofRows
private theorem box29713_10_gram20_run0_eq : (box29713_10_gram19_left.bind (run row29713Orientation.signs 32 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a8646043504386727062a8b187a143a1b8917541b4a071a0a47064b576a5b0a58174a8646043504386727062a8b187a143a1b8917541b4a071a0a470b8a664b576a5b0a58174a864604350437062a8b187a143a1b8917541b4a071a0a47060bab8a685a68174a864604386727062a8b187b164b576a5b0a56043504343a1b8917541b7a0b4a071a0a47064b5b0a5817450437062604387b143a1b7a0b4a071a0a47064b57062b4a060ba76a5b0a5a874504176a0a47060baa9b1b0a150a140a1a031)) = box29713_10_gram20_run0 := by decide +kernel

private def box29713_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram20_run0.bind (run row29713Orientation.signs 32 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a8646043504386727062a8b187a143a1b8917541b4a071a0a47064b576a5b0a58174a8646043504386727062a8b187a143a1b8917541b4a071a0a470b8a664b576a5b0a58174a864604350437062a8b187a143a1b8917541b4a071a0a47060bab8a685a68174a864604386727062a8b187b164b576a5b0a56043504343a1b8917541))).map Grid.toRows)
private def box29713_10_gram20_run32 : Option (Grid 12) := box29713_10_gram20_run32Rows.map Grid.ofRows
private theorem box29713_10_gram20_run32_eq : (box29713_10_gram20_run0.bind (run row29713Orientation.signs 32 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a8646043504386727062a8b187a143a1b8917541b4a071a0a47064b576a5b0a58174a8646043504386727062a8b187a143a1b8917541b4a071a0a470b8a664b576a5b0a58174a864604350437062a8b187a143a1b8917541b4a071a0a47060bab8a685a68174a864604386727062a8b187b164b576a5b0a56043504343a1b8917541)) = box29713_10_gram20_run32 := by decide +kernel

private def box29713_10_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram20_run32.bind (run row29713Orientation.signs 32 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a8646043504386727062a8b187a143a1b8917541b4a071a0a47064b576a5b0a58174a8646043504386727062a8b187a143a1b8917541b4a071a0a470b8a664b576a5))).map Grid.toRows)
private def box29713_10_gram20_run64 : Option (Grid 12) := box29713_10_gram20_run64Rows.map Grid.ofRows
private theorem box29713_10_gram20_run64_eq : (box29713_10_gram20_run32.bind (run row29713Orientation.signs 32 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a8646043504386727062a8b187a143a1b8917541b4a071a0a47064b576a5b0a58174a8646043504386727062a8b187a143a1b8917541b4a071a0a470b8a664b576a5)) = box29713_10_gram20_run64 := by decide +kernel

private def box29713_10_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram20_run64.bind (run row29713Orientation.signs 32 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a864))).map Grid.toRows)
private def box29713_10_gram20_run96 : Option (Grid 12) := box29713_10_gram20_run96Rows.map Grid.ofRows
private theorem box29713_10_gram20_run96_eq : (box29713_10_gram20_run64.bind (run row29713Orientation.signs 32 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a864)) = box29713_10_gram20_run96 := by decide +kernel

private def box29713_10_gram20_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram20_run96.bind (run row29713Orientation.signs 18 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a9819681))).map Grid.toRows)
private def box29713_10_gram20_run128 : Option (Grid 12) := box29713_10_gram20_run128Rows.map Grid.ofRows
private theorem box29713_10_gram20_run128_eq : (box29713_10_gram20_run96.bind (run row29713Orientation.signs 18 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a9819681)) = box29713_10_gram20_run128 := by decide +kernel

private theorem box29713_10_gram20_run : box29713_10_gram19_left.bind (run row29713Orientation.signs 146 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a8646043504386727062a8b187a143a1b8917541b4a071a0a47064b576a5b0a58174a8646043504386727062a8b187a143a1b8917541b4a071a0a470b8a664b576a5b0a58174a864604350437062a8b187a143a1b8917541b4a071a0a47060bab8a685a68174a864604386727062a8b187b164b576a5b0a56043504343a1b8917541b7a0b4a071a0a47064b5b0a5817450437062604387b143a1b7a0b4a071a0a47064b57062b4a060ba76a5b0a5a874504176a0a47060baa9b1b0a150a140a1a031) = box29713_10_gram20_run128 :=
  run_from_eq row29713Orientation.signs 32 114 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a8646043504386727062a8b187a143a1b8917541b4a071a0a47064b576a5b0a58174a8646043504386727062a8b187a143a1b8917541b4a071a0a470b8a664b576a5b0a58174a864604350437062a8b187a143a1b8917541b4a071a0a47060bab8a685a68174a864604386727062a8b187b164b576a5b0a56043504343a1b8917541b7a0b4a071a0a47064b5b0a5817450437062604387b143a1b7a0b4a071a0a47064b57062b4a060ba76a5b0a5a874504176a0a47060baa9b1b0a150a140a1a031 box29713_10_gram20_run0_eq (run_from_eq row29713Orientation.signs 32 82 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a8646043504386727062a8b187a143a1b8917541b4a071a0a47064b576a5b0a58174a8646043504386727062a8b187a143a1b8917541b4a071a0a470b8a664b576a5b0a58174a864604350437062a8b187a143a1b8917541b4a071a0a47060bab8a685a68174a864604386727062a8b187b164b576a5b0a56043504343a1b8917541 box29713_10_gram20_run32_eq (run_from_eq row29713Orientation.signs 32 50 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a8646043504386727062a8b187a143a1b8917541b4a071a0a47064b576a5b0a58174a8646043504386727062a8b187a143a1b8917541b4a071a0a470b8a664b576a5 box29713_10_gram20_run64_eq (run_from_eq row29713Orientation.signs 32 18 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a864 box29713_10_gram20_run96_eq (box29713_10_gram20_run128_eq))))

private def box29713_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram20_run128 0 0 5 10 (-88512775725398) false).map Grid.toRows)
private def box29713_10_gram20_left : Option (Grid 12) := box29713_10_gram20_leftRows.map Grid.ofRows
private theorem box29713_10_gram20_left_eq : splitChild? row29713Orientation.signs box29713_10_gram20_run128 0 0 5 10 (-88512775725398) false = box29713_10_gram20_left := by decide +kernel

private def box29713_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram20_run128 0 0 5 10 (-88512775725398) true).map Grid.toRows)
private def box29713_10_gram20_right : Option (Grid 12) := box29713_10_gram20_rightRows.map Grid.ofRows
private theorem box29713_10_gram20_right_eq : splitChild? row29713Orientation.signs box29713_10_gram20_run128 0 0 5 10 (-88512775725398) true = box29713_10_gram20_right := by decide +kernel

private def box29713_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram20_left.bind (run row29713Orientation.signs 20 0x61b991b881b6b8a6b186a8b586b5b6a561a58174a8648543867287a183a143a1b891968171a0a470))).map Grid.toRows)
private def box29713_10_gram21_run0 : Option (Grid 12) := box29713_10_gram21_run0Rows.map Grid.ofRows
private theorem box29713_10_gram21_run0_eq : (box29713_10_gram20_left.bind (run row29713Orientation.signs 20 0x61b991b881b6b8a6b186a8b586b5b6a561a58174a8648543867287a183a143a1b891968171a0a470)) = box29713_10_gram21_run0 := by decide +kernel

private theorem box29713_10_gram21_run : box29713_10_gram20_left.bind (run row29713Orientation.signs 20 0x61b991b881b6b8a6b186a8b586b5b6a561a58174a8648543867287a183a143a1b891968171a0a470) = box29713_10_gram21_run0 :=
  box29713_10_gram21_run0_eq

def box29713_10_gram21 : Tree 12 := .close 20 0x61b991b881b6b8a6b186a8b586b5b6a561a58174a8648543867287a183a143a1b891968171a0a470
private theorem box29713_10_gram21_checked : box29713_10_gram21.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box29713_10_gram21_run (by decide +kernel)

private def box29713_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram20_right.bind (run row29713Orientation.signs 6 0x806286b180a1b891b6a5b1a5))).map Grid.toRows)
private def box29713_10_gram22_run0 : Option (Grid 12) := box29713_10_gram22_run0Rows.map Grid.ofRows
private theorem box29713_10_gram22_run0_eq : (box29713_10_gram20_right.bind (run row29713Orientation.signs 6 0x806286b180a1b891b6a5b1a5)) = box29713_10_gram22_run0 := by decide +kernel

private theorem box29713_10_gram22_run : box29713_10_gram20_right.bind (run row29713Orientation.signs 6 0x806286b180a1b891b6a5b1a5) = box29713_10_gram22_run0 :=
  box29713_10_gram22_run0_eq

def box29713_10_gram22 : Tree 12 := .close 6 0x806286b180a1b891b6a5b1a5
private theorem box29713_10_gram22_checked : box29713_10_gram22.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box29713_10_gram22_run (by decide +kernel)

def box29713_10_gram20 : Tree 12 := .split 146 0x96ba61a8b8a685a6839664b576a563a48174a86486727062a8b187a143a1b891a98196817541b4a071a0a47096ba61a8b8a664b576a5b0a58174a8646043504386727062a8b187a143a1b891a9817541b4a071a0a470b8a664b576a5b0a585a48174a8646043504386727062a8b187a143a1b8917541b4a071a0a47064b576a5b0a58174a8646043504386727062a8b187a143a1b8917541b4a071a0a470b8a664b576a5b0a58174a864604350437062a8b187a143a1b8917541b4a071a0a47060bab8a685a68174a864604386727062a8b187b164b576a5b0a56043504343a1b8917541b7a0b4a071a0a47064b5b0a5817450437062604387b143a1b7a0b4a071a0a47064b57062b4a060ba76a5b0a5a874504176a0a47060baa9b1b0a150a140a1a031 5 10 (-88512775725398) box29713_10_gram21 box29713_10_gram22
private theorem box29713_10_gram20_checked : box29713_10_gram20.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box29713_10_gram20_run box29713_10_gram20_left_eq box29713_10_gram20_right_eq box29713_10_gram21_checked box29713_10_gram22_checked

private def box29713_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram19_right.bind (run row29713Orientation.signs 32 0x8174706287b1b891b861b7a071a081746043706287b1b891b7a064b58174604387b143a1b4a071a0a4707062604364b576a576a0b4a060bab0a5b0a1b06596b1504161a5604343a150a140a1a451a031))).map Grid.toRows)
private def box29713_10_gram23_run0 : Option (Grid 12) := box29713_10_gram23_run0Rows.map Grid.ofRows
private theorem box29713_10_gram23_run0_eq : (box29713_10_gram19_right.bind (run row29713Orientation.signs 32 0x8174706287b1b891b861b7a071a081746043706287b1b891b7a064b58174604387b143a1b4a071a0a4707062604364b576a576a0b4a060bab0a5b0a1b06596b1504161a5604343a150a140a1a451a031)) = box29713_10_gram23_run0 := by decide +kernel

private def box29713_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram23_run0.bind (run row29713Orientation.signs 8 0x8174706287b1b891b861b7a071a08174))).map Grid.toRows)
private def box29713_10_gram23_run32 : Option (Grid 12) := box29713_10_gram23_run32Rows.map Grid.ofRows
private theorem box29713_10_gram23_run32_eq : (box29713_10_gram23_run0.bind (run row29713Orientation.signs 8 0x8174706287b1b891b861b7a071a08174)) = box29713_10_gram23_run32 := by decide +kernel

private theorem box29713_10_gram23_run : box29713_10_gram19_right.bind (run row29713Orientation.signs 40 0x8174706287b1b891b861b7a071a081746043706287b1b891b7a064b58174604387b143a1b4a071a0a4707062604364b576a576a0b4a060bab0a5b0a1b06596b1504161a5604343a150a140a1a451a031) = box29713_10_gram23_run32 :=
  run_from_eq row29713Orientation.signs 32 8 0x8174706287b1b891b861b7a071a081746043706287b1b891b7a064b58174604387b143a1b4a071a0a4707062604364b576a576a0b4a060bab0a5b0a1b06596b1504161a5604343a150a140a1a451a031 box29713_10_gram23_run0_eq (box29713_10_gram23_run32_eq)

private def box29713_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram23_run32 0 0 5 10 (-88512775725398) false).map Grid.toRows)
private def box29713_10_gram23_left : Option (Grid 12) := box29713_10_gram23_leftRows.map Grid.ofRows
private theorem box29713_10_gram23_left_eq : splitChild? row29713Orientation.signs box29713_10_gram23_run32 0 0 5 10 (-88512775725398) false = box29713_10_gram23_left := by decide +kernel

private def box29713_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram23_run32 0 0 5 10 (-88512775725398) true).map Grid.toRows)
private def box29713_10_gram23_right : Option (Grid 12) := box29713_10_gram23_rightRows.map Grid.ofRows
private theorem box29713_10_gram23_right_eq : splitChild? row29713Orientation.signs box29713_10_gram23_run32 0 0 5 10 (-88512775725398) true = box29713_10_gram23_right := by decide +kernel

private def box29713_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram23_left.bind (run row29713Orientation.signs 9 0x61b961b8b186b6a561a5817487b1b8919681))).map Grid.toRows)
private def box29713_10_gram24_run0 : Option (Grid 12) := box29713_10_gram24_run0Rows.map Grid.ofRows
private theorem box29713_10_gram24_run0_eq : (box29713_10_gram23_left.bind (run row29713Orientation.signs 9 0x61b961b8b186b6a561a5817487b1b8919681)) = box29713_10_gram24_run0 := by decide +kernel

private theorem box29713_10_gram24_run : box29713_10_gram23_left.bind (run row29713Orientation.signs 9 0x61b961b8b186b6a561a5817487b1b8919681) = box29713_10_gram24_run0 :=
  box29713_10_gram24_run0_eq

def box29713_10_gram24 : Tree 12 := .close 9 0x61b961b8b186b6a561a5817487b1b8919681
private theorem box29713_10_gram24_checked : box29713_10_gram24.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box29713_10_gram24_run (by decide +kernel)

private def box29713_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram23_right.bind (run row29713Orientation.signs 32 0x61b961b8b8a6b186918686b596848174a864856394638543867296b187a185a143a1b8919681a83163ba83b964b5b6a576a5b4a5b3a561a5a874817487b1b89171a0a470))).map Grid.toRows)
private def box29713_10_gram25_run0 : Option (Grid 12) := box29713_10_gram25_run0Rows.map Grid.ofRows
private theorem box29713_10_gram25_run0_eq : (box29713_10_gram23_right.bind (run row29713Orientation.signs 32 0x61b961b8b8a6b186918686b596848174a864856394638543867296b187a185a143a1b8919681a83163ba83b964b5b6a576a5b4a5b3a561a5a874817487b1b89171a0a470)) = box29713_10_gram25_run0 := by decide +kernel

private def box29713_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram25_run0.bind (run row29713Orientation.signs 2 0x61b961b8))).map Grid.toRows)
private def box29713_10_gram25_run32 : Option (Grid 12) := box29713_10_gram25_run32Rows.map Grid.ofRows
private theorem box29713_10_gram25_run32_eq : (box29713_10_gram25_run0.bind (run row29713Orientation.signs 2 0x61b961b8)) = box29713_10_gram25_run32 := by decide +kernel

private theorem box29713_10_gram25_run : box29713_10_gram23_right.bind (run row29713Orientation.signs 34 0x61b961b8b8a6b186918686b596848174a864856394638543867296b187a185a143a1b8919681a83163ba83b964b5b6a576a5b4a5b3a561a5a874817487b1b89171a0a470) = box29713_10_gram25_run32 :=
  run_from_eq row29713Orientation.signs 32 2 0x61b961b8b8a6b186918686b596848174a864856394638543867296b187a185a143a1b8919681a83163ba83b964b5b6a576a5b4a5b3a561a5a874817487b1b89171a0a470 box29713_10_gram25_run0_eq (box29713_10_gram25_run32_eq)

def box29713_10_gram25 : Tree 12 := .close 34 0x61b961b8b8a6b186918686b596848174a864856394638543867296b187a185a143a1b8919681a83163ba83b964b5b6a576a5b4a5b3a561a5a874817487b1b89171a0a470
private theorem box29713_10_gram25_checked : box29713_10_gram25.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box29713_10_gram25_run (by decide +kernel)

def box29713_10_gram23 : Tree 12 := .split 40 0x8174706287b1b891b861b7a071a081746043706287b1b891b7a064b58174604387b143a1b4a071a0a4707062604364b576a576a0b4a060bab0a5b0a1b06596b1504161a5604343a150a140a1a451a031 5 10 (-88512775725398) box29713_10_gram24 box29713_10_gram25
private theorem box29713_10_gram23_checked : box29713_10_gram23.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box29713_10_gram23_run box29713_10_gram23_left_eq box29713_10_gram23_right_eq box29713_10_gram24_checked box29713_10_gram25_checked

def box29713_10_gram19 : Tree 12 := .split 3 0xb36596bab6a5 1 10 (104741995254902) box29713_10_gram20 box29713_10_gram23
private theorem box29713_10_gram19_checked : box29713_10_gram19.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box29713_10_gram19_run box29713_10_gram19_left_eq box29713_10_gram19_right_eq box29713_10_gram20_checked box29713_10_gram23_checked

private def box29713_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram18_right.bind (run row29713Orientation.signs 11 0x63bab3a5b365a47076b5b6a5b07553a150a140a1a451))).map Grid.toRows)
private def box29713_10_gram26_run0 : Option (Grid 12) := box29713_10_gram26_run0Rows.map Grid.ofRows
private theorem box29713_10_gram26_run0_eq : (box29713_10_gram18_right.bind (run row29713Orientation.signs 11 0x63bab3a5b365a47076b5b6a5b07553a150a140a1a451)) = box29713_10_gram26_run0 := by decide +kernel

private theorem box29713_10_gram26_run : box29713_10_gram18_right.bind (run row29713Orientation.signs 11 0x63bab3a5b365a47076b5b6a5b07553a150a140a1a451) = box29713_10_gram26_run0 :=
  box29713_10_gram26_run0_eq

private def box29713_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram26_run0 0 0 1 10 (104741995254902) false).map Grid.toRows)
private def box29713_10_gram26_left : Option (Grid 12) := box29713_10_gram26_leftRows.map Grid.ofRows
private theorem box29713_10_gram26_left_eq : splitChild? row29713Orientation.signs box29713_10_gram26_run0 0 0 1 10 (104741995254902) false = box29713_10_gram26_left := by decide +kernel

private def box29713_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram26_run0 0 0 1 10 (104741995254902) true).map Grid.toRows)
private def box29713_10_gram26_right : Option (Grid 12) := box29713_10_gram26_rightRows.map Grid.ofRows
private theorem box29713_10_gram26_right_eq : splitChild? row29713Orientation.signs box29713_10_gram26_run0 0 0 1 10 (104741995254902) true = box29713_10_gram26_right := by decide +kernel

private def box29713_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram26_left.bind (run row29713Orientation.signs 32 0x60546483506340636453608286728072607287b186b183a153a143a180a1b891b871a541b7a0a47063ba61ba60ba83b961a8b8a6b6a576a5b3a5b1a5b0a575a481a471a470a4a874a8646453504387b153a143a1b0a150a140a1a451a541a03171a0))).map Grid.toRows)
private def box29713_10_gram27_run0 : Option (Grid 12) := box29713_10_gram27_run0Rows.map Grid.ofRows
private theorem box29713_10_gram27_run0_eq : (box29713_10_gram26_left.bind (run row29713Orientation.signs 32 0x60546483506340636453608286728072607287b186b183a153a143a180a1b891b871a541b7a0a47063ba61ba60ba83b961a8b8a6b6a576a5b3a5b1a5b0a575a481a471a470a4a874a8646453504387b153a143a1b0a150a140a1a451a541a03171a0)) = box29713_10_gram27_run0 := by decide +kernel

private def box29713_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram27_run0.bind (run row29713Orientation.signs 17 0x60546483506340636453608286728072607287b186b183a153a143a180a1b891b871))).map Grid.toRows)
private def box29713_10_gram27_run32 : Option (Grid 12) := box29713_10_gram27_run32Rows.map Grid.ofRows
private theorem box29713_10_gram27_run32_eq : (box29713_10_gram27_run0.bind (run row29713Orientation.signs 17 0x60546483506340636453608286728072607287b186b183a153a143a180a1b891b871)) = box29713_10_gram27_run32 := by decide +kernel

private theorem box29713_10_gram27_run : box29713_10_gram26_left.bind (run row29713Orientation.signs 49 0x60546483506340636453608286728072607287b186b183a153a143a180a1b891b871a541b7a0a47063ba61ba60ba83b961a8b8a6b6a576a5b3a5b1a5b0a575a481a471a470a4a874a8646453504387b153a143a1b0a150a140a1a451a541a03171a0) = box29713_10_gram27_run32 :=
  run_from_eq row29713Orientation.signs 32 17 0x60546483506340636453608286728072607287b186b183a153a143a180a1b891b871a541b7a0a47063ba61ba60ba83b961a8b8a6b6a576a5b3a5b1a5b0a575a481a471a470a4a874a8646453504387b153a143a1b0a150a140a1a451a541a03171a0 box29713_10_gram27_run0_eq (box29713_10_gram27_run32_eq)

def box29713_10_gram27 : Tree 12 := .close 49 0x60546483506340636453608286728072607287b186b183a153a143a180a1b891b871a541b7a0a47063ba61ba60ba83b961a8b8a6b6a576a5b3a5b1a5b0a575a481a471a470a4a874a8646453504387b153a143a1b0a150a140a1a451a541a03171a0
private theorem box29713_10_gram27_checked : box29713_10_gram27.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box29713_10_gram27_run (by decide +kernel)

private def box29713_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram26_right.bind (run row29713Orientation.signs 32 0x8643867243a1a47063ba83b9b398b8a664b576a5b4a5b3a5a8748364a85385438672706287b153a143a1a541b7a071a0a47083b964b576a5b3a585b4706253a1b86176a0b4a0a47060ba61a5b0a5b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_10_gram28_run0 : Option (Grid 12) := box29713_10_gram28_run0Rows.map Grid.ofRows
private theorem box29713_10_gram28_run0_eq : (box29713_10_gram26_right.bind (run row29713Orientation.signs 32 0x8643867243a1a47063ba83b9b398b8a664b576a5b4a5b3a5a8748364a85385438672706287b153a143a1a541b7a071a0a47083b964b576a5b3a585b4706253a1b86176a0b4a0a47060ba61a5b0a5b0a150a140a1a451a031)) = box29713_10_gram28_run0 := by decide +kernel

private def box29713_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram28_run0.bind (run row29713Orientation.signs 12 0x8643867243a1a47063ba83b9b398b8a664b576a5b4a5b3a5))).map Grid.toRows)
private def box29713_10_gram28_run32 : Option (Grid 12) := box29713_10_gram28_run32Rows.map Grid.ofRows
private theorem box29713_10_gram28_run32_eq : (box29713_10_gram28_run0.bind (run row29713Orientation.signs 12 0x8643867243a1a47063ba83b9b398b8a664b576a5b4a5b3a5)) = box29713_10_gram28_run32 := by decide +kernel

private theorem box29713_10_gram28_run : box29713_10_gram26_right.bind (run row29713Orientation.signs 44 0x8643867243a1a47063ba83b9b398b8a664b576a5b4a5b3a5a8748364a85385438672706287b153a143a1a541b7a071a0a47083b964b576a5b3a585b4706253a1b86176a0b4a0a47060ba61a5b0a5b0a150a140a1a451a031) = box29713_10_gram28_run32 :=
  run_from_eq row29713Orientation.signs 32 12 0x8643867243a1a47063ba83b9b398b8a664b576a5b4a5b3a5a8748364a85385438672706287b153a143a1a541b7a071a0a47083b964b576a5b3a585b4706253a1b86176a0b4a0a47060ba61a5b0a5b0a150a140a1a451a031 box29713_10_gram28_run0_eq (box29713_10_gram28_run32_eq)

def box29713_10_gram28 : Tree 12 := .close 44 0x8643867243a1a47063ba83b9b398b8a664b576a5b4a5b3a5a8748364a85385438672706287b153a143a1a541b7a071a0a47083b964b576a5b3a585b4706253a1b86176a0b4a0a47060ba61a5b0a5b0a150a140a1a451a031
private theorem box29713_10_gram28_checked : box29713_10_gram28.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box29713_10_gram28_run (by decide +kernel)

def box29713_10_gram26 : Tree 12 := .split 11 0x63bab3a5b365a47076b5b6a5b07553a150a140a1a451 1 10 (104741995254902) box29713_10_gram27 box29713_10_gram28
private theorem box29713_10_gram26_checked : box29713_10_gram26.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box29713_10_gram26_run box29713_10_gram26_left_eq box29713_10_gram26_right_eq box29713_10_gram27_checked box29713_10_gram28_checked

def box29713_10_gram18 : Tree 12 := .split 6 0x5041a47040a1a470a931a031 5 10 (-79354624745234) box29713_10_gram19 box29713_10_gram26
private theorem box29713_10_gram18_checked : box29713_10_gram18.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box29713_10_gram18_run box29713_10_gram18_left_eq box29713_10_gram18_right_eq box29713_10_gram19_checked box29713_10_gram26_checked

def box29713_10_gram14 : Tree 12 := .split 0 0x0 1 10 (93864307418536) box29713_10_gram15 box29713_10_gram18
private theorem box29713_10_gram14_checked : box29713_10_gram14.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box29713_10_gram14_run box29713_10_gram14_left_eq box29713_10_gram14_right_eq box29713_10_gram15_checked box29713_10_gram18_checked

private def box29713_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram13_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_10_gram29_run0 : Option (Grid 12) := box29713_10_gram29_run0Rows.map Grid.ofRows
private theorem box29713_10_gram29_run0_eq : (box29713_10_gram13_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_10_gram29_run0 := by decide +kernel

private theorem box29713_10_gram29_run : box29713_10_gram13_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_10_gram29_run0 :=
  box29713_10_gram29_run0_eq

def box29713_10_gram29 : Tree 12 := .close 1 0xb6a5
private theorem box29713_10_gram29_checked : box29713_10_gram29.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box29713_10_gram29_run (by decide +kernel)

def box29713_10_gram13 : Tree 12 := .split 0 0x0 5 10 (-61038322784906) box29713_10_gram14 box29713_10_gram29
private theorem box29713_10_gram13_checked : box29713_10_gram13.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box29713_10_gram13_run box29713_10_gram13_left_eq box29713_10_gram13_right_eq box29713_10_gram14_checked box29713_10_gram29_checked

def box29713_10_gram11 : Tree 12 := .split 0 0x0 1 10 (72108931745805) box29713_10_gram12 box29713_10_gram13
theorem box29713_10_gram11_checked : box29713_10_gram11.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box29713_10_gram11_run box29713_10_gram11_left_eq box29713_10_gram11_right_eq box29713_10_gram12_checked box29713_10_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

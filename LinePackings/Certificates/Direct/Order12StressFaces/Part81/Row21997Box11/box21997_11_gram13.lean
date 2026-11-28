module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.Bounds

/-! # Gram checks for row 21997 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21997_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram12_left.bind (run row21997Orientation.signs 20 0x4091946040919460409194604091946040919460409194604091946063b94091a6b0b69061909460))).map Grid.toRows)
private def box21997_11_gram13_run0 : Option (Grid 12) := box21997_11_gram13_run0Rows.map Grid.ofRows
private theorem box21997_11_gram13_run0_eq : (box21997_11_gram12_left.bind (run row21997Orientation.signs 20 0x4091946040919460409194604091946040919460409194604091946063b94091a6b0b69061909460)) = box21997_11_gram13_run0 := by decide +kernel

private theorem box21997_11_gram13_run : box21997_11_gram12_left.bind (run row21997Orientation.signs 20 0x4091946040919460409194604091946040919460409194604091946063b94091a6b0b69061909460) = box21997_11_gram13_run0 :=
  box21997_11_gram13_run0_eq

private def box21997_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram13_run0 0 0 4 7 (-141392741669437) false).map Grid.toRows)
private def box21997_11_gram13_left : Option (Grid 12) := box21997_11_gram13_leftRows.map Grid.ofRows
private theorem box21997_11_gram13_left_eq : splitChild? row21997Orientation.signs box21997_11_gram13_run0 0 0 4 7 (-141392741669437) false = box21997_11_gram13_left := by decide +kernel

private def box21997_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram13_run0 0 0 4 7 (-141392741669437) true).map Grid.toRows)
private def box21997_11_gram13_right : Option (Grid 12) := box21997_11_gram13_rightRows.map Grid.ofRows
private theorem box21997_11_gram13_right_eq : splitChild? row21997Orientation.signs box21997_11_gram13_run0 0 0 4 7 (-141392741669437) true = box21997_11_gram13_right := by decide +kernel

private def box21997_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram13_left.bind (run row21997Orientation.signs 13 0xa841b46084b18491409194604091b4a094604091946040919460))).map Grid.toRows)
private def box21997_11_gram14_run0 : Option (Grid 12) := box21997_11_gram14_run0Rows.map Grid.ofRows
private theorem box21997_11_gram14_run0_eq : (box21997_11_gram13_left.bind (run row21997Orientation.signs 13 0xa841b46084b18491409194604091b4a094604091946040919460)) = box21997_11_gram14_run0 := by decide +kernel

private theorem box21997_11_gram14_run : box21997_11_gram13_left.bind (run row21997Orientation.signs 13 0xa841b46084b18491409194604091b4a094604091946040919460) = box21997_11_gram14_run0 :=
  box21997_11_gram14_run0_eq

private def box21997_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram14_run0 0 0 8 10 (-144948618994643) false).map Grid.toRows)
private def box21997_11_gram14_left : Option (Grid 12) := box21997_11_gram14_leftRows.map Grid.ofRows
private theorem box21997_11_gram14_left_eq : splitChild? row21997Orientation.signs box21997_11_gram14_run0 0 0 8 10 (-144948618994643) false = box21997_11_gram14_left := by decide +kernel

private def box21997_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram14_run0 0 0 8 10 (-144948618994643) true).map Grid.toRows)
private def box21997_11_gram14_right : Option (Grid 12) := box21997_11_gram14_rightRows.map Grid.ofRows
private theorem box21997_11_gram14_right_eq : splitChild? row21997Orientation.signs box21997_11_gram14_run0 0 0 8 10 (-144948618994643) true = box21997_11_gram14_right := by decide +kernel

private def box21997_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram14_left.bind (run row21997Orientation.signs 8 0x869161a4a6b0a190a1b5a5b3a0b3a3b8))).map Grid.toRows)
private def box21997_11_gram15_run0 : Option (Grid 12) := box21997_11_gram15_run0Rows.map Grid.ofRows
private theorem box21997_11_gram15_run0_eq : (box21997_11_gram14_left.bind (run row21997Orientation.signs 8 0x869161a4a6b0a190a1b5a5b3a0b3a3b8)) = box21997_11_gram15_run0 := by decide +kernel

private theorem box21997_11_gram15_run : box21997_11_gram14_left.bind (run row21997Orientation.signs 8 0x869161a4a6b0a190a1b5a5b3a0b3a3b8) = box21997_11_gram15_run0 :=
  box21997_11_gram15_run0_eq

private def box21997_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram15_run0 0 0 7 11 (-122676812799333) false).map Grid.toRows)
private def box21997_11_gram15_left : Option (Grid 12) := box21997_11_gram15_leftRows.map Grid.ofRows
private theorem box21997_11_gram15_left_eq : splitChild? row21997Orientation.signs box21997_11_gram15_run0 0 0 7 11 (-122676812799333) false = box21997_11_gram15_left := by decide +kernel

private def box21997_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram15_run0 0 0 7 11 (-122676812799333) true).map Grid.toRows)
private def box21997_11_gram15_right : Option (Grid 12) := box21997_11_gram15_rightRows.map Grid.ofRows
private theorem box21997_11_gram15_right_eq : splitChild? row21997Orientation.signs box21997_11_gram15_run0 0 0 7 11 (-122676812799333) true = box21997_11_gram15_right := by decide +kernel

private def box21997_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram15_left.bind (run row21997Orientation.signs 22 0x63ba63a9a9b8a6b8a3b8b6986398a8b7b6a786a776a4a674b7a37693637274ba73ba97b876b873b8b7a8a8b7))).map Grid.toRows)
private def box21997_11_gram16_run0 : Option (Grid 12) := box21997_11_gram16_run0Rows.map Grid.ofRows
private theorem box21997_11_gram16_run0_eq : (box21997_11_gram15_left.bind (run row21997Orientation.signs 22 0x63ba63a9a9b8a6b8a3b8b6986398a8b7b6a786a776a4a674b7a37693637274ba73ba97b876b873b8b7a8a8b7)) = box21997_11_gram16_run0 := by decide +kernel

private theorem box21997_11_gram16_run : box21997_11_gram15_left.bind (run row21997Orientation.signs 22 0x63ba63a9a9b8a6b8a3b8b6986398a8b7b6a786a776a4a674b7a37693637274ba73ba97b876b873b8b7a8a8b7) = box21997_11_gram16_run0 :=
  box21997_11_gram16_run0_eq

def box21997_11_gram16 : Tree 12 := .close 22 0x63ba63a9a9b8a6b8a3b8b6986398a8b7b6a786a776a4a674b7a37693637274ba73ba97b876b873b8b7a8a8b7
private theorem box21997_11_gram16_checked : box21997_11_gram16.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box21997_11_gram16_run (by decide +kernel)

private def box21997_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram15_right.bind (run row21997Orientation.signs 32 0x7496947676a474b19781a6b094b0b4a09460719661a4a164a064607240b14091a6b0b4a0b6909460a1976197a09776a46072a6b0719097b8a09776a47083b732a6b097b873b871b8a09770b3))).map Grid.toRows)
private def box21997_11_gram17_run0 : Option (Grid 12) := box21997_11_gram17_run0Rows.map Grid.ofRows
private theorem box21997_11_gram17_run0_eq : (box21997_11_gram15_right.bind (run row21997Orientation.signs 32 0x7496947676a474b19781a6b094b0b4a09460719661a4a164a064607240b14091a6b0b4a0b6909460a1976197a09776a46072a6b0719097b8a09776a47083b732a6b097b873b871b8a09770b3)) = box21997_11_gram17_run0 := by decide +kernel

private def box21997_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram17_run0.bind (run row21997Orientation.signs 6 0x7496947676a474b19781a6b0))).map Grid.toRows)
private def box21997_11_gram17_run32 : Option (Grid 12) := box21997_11_gram17_run32Rows.map Grid.ofRows
private theorem box21997_11_gram17_run32_eq : (box21997_11_gram17_run0.bind (run row21997Orientation.signs 6 0x7496947676a474b19781a6b0)) = box21997_11_gram17_run32 := by decide +kernel

private theorem box21997_11_gram17_run : box21997_11_gram15_right.bind (run row21997Orientation.signs 38 0x7496947676a474b19781a6b094b0b4a09460719661a4a164a064607240b14091a6b0b4a0b6909460a1976197a09776a46072a6b0719097b8a09776a47083b732a6b097b873b871b8a09770b3) = box21997_11_gram17_run32 :=
  run_from_eq row21997Orientation.signs 32 6 0x7496947676a474b19781a6b094b0b4a09460719661a4a164a064607240b14091a6b0b4a0b6909460a1976197a09776a46072a6b0719097b8a09776a47083b732a6b097b873b871b8a09770b3 box21997_11_gram17_run0_eq (box21997_11_gram17_run32_eq)

def box21997_11_gram17 : Tree 12 := .close 38 0x7496947676a474b19781a6b094b0b4a09460719661a4a164a064607240b14091a6b0b4a0b6909460a1976197a09776a46072a6b0719097b8a09776a47083b732a6b097b873b871b8a09770b3
private theorem box21997_11_gram17_checked : box21997_11_gram17.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box21997_11_gram17_run (by decide +kernel)

def box21997_11_gram15 : Tree 12 := .split 8 0x869161a4a6b0a190a1b5a5b3a0b3a3b8 7 11 (-122676812799333) box21997_11_gram16 box21997_11_gram17
private theorem box21997_11_gram15_checked : box21997_11_gram15.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box21997_11_gram15_run box21997_11_gram15_left_eq box21997_11_gram15_right_eq box21997_11_gram16_checked box21997_11_gram17_checked

private def box21997_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram14_right.bind (run row21997Orientation.signs 31 0x619886a76197917671a4a6846184a674a1b386917691a841a6b097b8a3b8b7a884a561a4a674a8b3a5b3a0b3b78354b1a3b1a3b873b8b7a8a398a198a587))).map Grid.toRows)
private def box21997_11_gram18_run0 : Option (Grid 12) := box21997_11_gram18_run0Rows.map Grid.ofRows
private theorem box21997_11_gram18_run0_eq : (box21997_11_gram14_right.bind (run row21997Orientation.signs 31 0x619886a76197917671a4a6846184a674a1b386917691a841a6b097b8a3b8b7a884a561a4a674a8b3a5b3a0b3b78354b1a3b1a3b873b8b7a8a398a198a587)) = box21997_11_gram18_run0 := by decide +kernel

private theorem box21997_11_gram18_run : box21997_11_gram14_right.bind (run row21997Orientation.signs 31 0x619886a76197917671a4a6846184a674a1b386917691a841a6b097b8a3b8b7a884a561a4a674a8b3a5b3a0b3b78354b1a3b1a3b873b8b7a8a398a198a587) = box21997_11_gram18_run0 :=
  box21997_11_gram18_run0_eq

def box21997_11_gram18 : Tree 12 := .close 31 0x619886a76197917671a4a6846184a674a1b386917691a841a6b097b8a3b8b7a884a561a4a674a8b3a5b3a0b3b78354b1a3b1a3b873b8b7a8a398a198a587
private theorem box21997_11_gram18_checked : box21997_11_gram18.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box21997_11_gram18_run (by decide +kernel)

def box21997_11_gram14 : Tree 12 := .split 13 0xa841b46084b18491409194604091b4a094604091946040919460 8 10 (-144948618994643) box21997_11_gram15 box21997_11_gram18
private theorem box21997_11_gram14_checked : box21997_11_gram14.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box21997_11_gram14_run box21997_11_gram14_left_eq box21997_11_gram14_right_eq box21997_11_gram15_checked box21997_11_gram18_checked

private def box21997_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram13_right.bind (run row21997Orientation.signs 2 0x8491b460))).map Grid.toRows)
private def box21997_11_gram19_run0 : Option (Grid 12) := box21997_11_gram19_run0Rows.map Grid.ofRows
private theorem box21997_11_gram19_run0_eq : (box21997_11_gram13_right.bind (run row21997Orientation.signs 2 0x8491b460)) = box21997_11_gram19_run0 := by decide +kernel

private theorem box21997_11_gram19_run : box21997_11_gram13_right.bind (run row21997Orientation.signs 2 0x8491b460) = box21997_11_gram19_run0 :=
  box21997_11_gram19_run0_eq

private def box21997_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram19_run0 0 0 3 10 (30052053191623) false).map Grid.toRows)
private def box21997_11_gram19_left : Option (Grid 12) := box21997_11_gram19_leftRows.map Grid.ofRows
private theorem box21997_11_gram19_left_eq : splitChild? row21997Orientation.signs box21997_11_gram19_run0 0 0 3 10 (30052053191623) false = box21997_11_gram19_left := by decide +kernel

private def box21997_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram19_run0 0 0 3 10 (30052053191623) true).map Grid.toRows)
private def box21997_11_gram19_right : Option (Grid 12) := box21997_11_gram19_rightRows.map Grid.ofRows
private theorem box21997_11_gram19_right_eq : splitChild? row21997Orientation.signs box21997_11_gram19_run0 0 0 3 10 (30052053191623) true = box21997_11_gram19_right := by decide +kernel

private def box21997_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram19_left.bind (run row21997Orientation.signs 32 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a69071906190b460946070a9a097847561a465846582605254b18691849140919781b4a0b690a69071906190b4609460847561a465846582605254b1869184914091b4a0a190b4609460847561a46584658254b1869184914091b4a0b690a6906190b460946082a7a0976052847561a46584a8b3658254b186919781a3b0b4a0a690a190719071a970a982a7a097847561a4a8b354b19781a3b0b4a0a690a190719071a970a9a0979781719071a970a9a097978171a970a9a1b5a5b3a2b3a0b3a893))).map Grid.toRows)
private def box21997_11_gram20_run0 : Option (Grid 12) := box21997_11_gram20_run0Rows.map Grid.ofRows
private theorem box21997_11_gram20_run0_eq : (box21997_11_gram19_left.bind (run row21997Orientation.signs 32 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a69071906190b460946070a9a097847561a465846582605254b18691849140919781b4a0b690a69071906190b4609460847561a465846582605254b1869184914091b4a0a190b4609460847561a46584658254b1869184914091b4a0b690a6906190b460946082a7a0976052847561a46584a8b3658254b186919781a3b0b4a0a690a190719071a970a982a7a097847561a4a8b354b19781a3b0b4a0a690a190719071a970a9a0979781719071a970a9a097978171a970a9a1b5a5b3a2b3a0b3a893)) = box21997_11_gram20_run0 := by decide +kernel

private def box21997_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram20_run0.bind (run row21997Orientation.signs 32 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a69071906190b460946070a9a097847561a465846582605254b18691849140919781b4a0b690a69071906190b4609460847561a465846582605254b1869184914091b4a0a190b4609460847561a46584658254b1869184914091b4a0b690a6906190b460946082a7a0976052847561a46584a8b3658254b186919781a3b0b4a0a690))).map Grid.toRows)
private def box21997_11_gram20_run32 : Option (Grid 12) := box21997_11_gram20_run32Rows.map Grid.ofRows
private theorem box21997_11_gram20_run32_eq : (box21997_11_gram20_run0.bind (run row21997Orientation.signs 32 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a69071906190b460946070a9a097847561a465846582605254b18691849140919781b4a0b690a69071906190b4609460847561a465846582605254b1869184914091b4a0a190b4609460847561a46584658254b1869184914091b4a0b690a6906190b460946082a7a0976052847561a46584a8b3658254b186919781a3b0b4a0a690)) = box21997_11_gram20_run32 := by decide +kernel

private def box21997_11_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram20_run32.bind (run row21997Orientation.signs 32 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a69071906190b460946070a9a097847561a465846582605254b18691849140919781b4a0b690a69071906190b4609460847561a465846582605254b1869184914091))).map Grid.toRows)
private def box21997_11_gram20_run64 : Option (Grid 12) := box21997_11_gram20_run64Rows.map Grid.ofRows
private theorem box21997_11_gram20_run64_eq : (box21997_11_gram20_run32.bind (run row21997Orientation.signs 32 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a69071906190b460946070a9a097847561a465846582605254b18691849140919781b4a0b690a69071906190b4609460847561a465846582605254b1869184914091)) = box21997_11_gram20_run64 := by decide +kernel

private def box21997_11_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram20_run64.bind (run row21997Orientation.signs 30 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a690))).map Grid.toRows)
private def box21997_11_gram20_run96 : Option (Grid 12) := box21997_11_gram20_run96Rows.map Grid.ofRows
private theorem box21997_11_gram20_run96_eq : (box21997_11_gram20_run64.bind (run row21997Orientation.signs 30 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a690)) = box21997_11_gram20_run96 := by decide +kernel

private theorem box21997_11_gram20_run : box21997_11_gram19_left.bind (run row21997Orientation.signs 126 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a69071906190b460946070a9a097847561a465846582605254b18691849140919781b4a0b690a69071906190b4609460847561a465846582605254b1869184914091b4a0a190b4609460847561a46584658254b1869184914091b4a0b690a6906190b460946082a7a0976052847561a46584a8b3658254b186919781a3b0b4a0a690a190719071a970a982a7a097847561a4a8b354b19781a3b0b4a0a690a190719071a970a9a0979781719071a970a9a097978171a970a9a1b5a5b3a2b3a0b3a893) = box21997_11_gram20_run96 :=
  run_from_eq row21997Orientation.signs 32 94 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a69071906190b460946070a9a097847561a465846582605254b18691849140919781b4a0b690a69071906190b4609460847561a465846582605254b1869184914091b4a0a190b4609460847561a46584658254b1869184914091b4a0b690a6906190b460946082a7a0976052847561a46584a8b3658254b186919781a3b0b4a0a690a190719071a970a982a7a097847561a4a8b354b19781a3b0b4a0a690a190719071a970a9a0979781719071a970a9a097978171a970a9a1b5a5b3a2b3a0b3a893 box21997_11_gram20_run0_eq (run_from_eq row21997Orientation.signs 32 62 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a69071906190b460946070a9a097847561a465846582605254b18691849140919781b4a0b690a69071906190b4609460847561a465846582605254b1869184914091b4a0a190b4609460847561a46584658254b1869184914091b4a0b690a6906190b460946082a7a0976052847561a46584a8b3658254b186919781a3b0b4a0a690 box21997_11_gram20_run32_eq (run_from_eq row21997Orientation.signs 32 30 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a69071906190b460946070a9a097847561a465846582605254b18691849140919781b4a0b690a69071906190b4609460847561a465846582605254b1869184914091 box21997_11_gram20_run64_eq (box21997_11_gram20_run96_eq)))

private def box21997_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram20_run96 0 0 1 7 (1594870468558) false).map Grid.toRows)
private def box21997_11_gram20_left : Option (Grid 12) := box21997_11_gram20_leftRows.map Grid.ofRows
private theorem box21997_11_gram20_left_eq : splitChild? row21997Orientation.signs box21997_11_gram20_run96 0 0 1 7 (1594870468558) false = box21997_11_gram20_left := by decide +kernel

private def box21997_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram20_run96 0 0 1 7 (1594870468558) true).map Grid.toRows)
private def box21997_11_gram20_right : Option (Grid 12) := box21997_11_gram20_rightRows.map Grid.ofRows
private theorem box21997_11_gram20_right_eq : splitChild? row21997Orientation.signs box21997_11_gram20_run96 0 0 1 7 (1594870468558) true = box21997_11_gram20_right := by decide +kernel

private def box21997_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram20_left.bind (run row21997Orientation.signs 6 0x917671a46174769174919781))).map Grid.toRows)
private def box21997_11_gram21_run0 : Option (Grid 12) := box21997_11_gram21_run0Rows.map Grid.ofRows
private theorem box21997_11_gram21_run0_eq : (box21997_11_gram20_left.bind (run row21997Orientation.signs 6 0x917671a46174769174919781)) = box21997_11_gram21_run0 := by decide +kernel

private theorem box21997_11_gram21_run : box21997_11_gram20_left.bind (run row21997Orientation.signs 6 0x917671a46174769174919781) = box21997_11_gram21_run0 :=
  box21997_11_gram21_run0_eq

def box21997_11_gram21 : Tree 12 := .close 6 0x917671a46174769174919781
private theorem box21997_11_gram21_checked : box21997_11_gram21.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box21997_11_gram21_run (by decide +kernel)

private def box21997_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram20_right.bind (run row21997Orientation.signs 32 0x76547562654254b142b1769197819761b461b4a0b69071902130321074a965976197a0976097429671962196947692769176907661a49283658276917491709140919781827194a0a69061909460))).map Grid.toRows)
private def box21997_11_gram22_run0 : Option (Grid 12) := box21997_11_gram22_run0Rows.map Grid.ofRows
private theorem box21997_11_gram22_run0_eq : (box21997_11_gram20_right.bind (run row21997Orientation.signs 32 0x76547562654254b142b1769197819761b461b4a0b69071902130321074a965976197a0976097429671962196947692769176907661a49283658276917491709140919781827194a0a69061909460)) = box21997_11_gram22_run0 := by decide +kernel

private def box21997_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram22_run0.bind (run row21997Orientation.signs 7 0x76547562654254b142b176919781))).map Grid.toRows)
private def box21997_11_gram22_run32 : Option (Grid 12) := box21997_11_gram22_run32Rows.map Grid.ofRows
private theorem box21997_11_gram22_run32_eq : (box21997_11_gram22_run0.bind (run row21997Orientation.signs 7 0x76547562654254b142b176919781)) = box21997_11_gram22_run32 := by decide +kernel

private theorem box21997_11_gram22_run : box21997_11_gram20_right.bind (run row21997Orientation.signs 39 0x76547562654254b142b1769197819761b461b4a0b69071902130321074a965976197a0976097429671962196947692769176907661a49283658276917491709140919781827194a0a69061909460) = box21997_11_gram22_run32 :=
  run_from_eq row21997Orientation.signs 32 7 0x76547562654254b142b1769197819761b461b4a0b69071902130321074a965976197a0976097429671962196947692769176907661a49283658276917491709140919781827194a0a69061909460 box21997_11_gram22_run0_eq (box21997_11_gram22_run32_eq)

def box21997_11_gram22 : Tree 12 := .close 39 0x76547562654254b142b1769197819761b461b4a0b69071902130321074a965976197a0976097429671962196947692769176907661a49283658276917491709140919781827194a0a69061909460
private theorem box21997_11_gram22_checked : box21997_11_gram22.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box21997_11_gram22_run (by decide +kernel)

def box21997_11_gram20 : Tree 12 := .split 126 0x61a4605240b14091b4a0a690946065846582605254b1869184914091b4a06190b4609460847561a465846582605254b1869184914091b4a0b690a69071906190b460946070a9a097847561a465846582605254b18691849140919781b4a0b690a69071906190b4609460847561a465846582605254b1869184914091b4a0a190b4609460847561a46584658254b1869184914091b4a0b690a6906190b460946082a7a0976052847561a46584a8b3658254b186919781a3b0b4a0a690a190719071a970a982a7a097847561a4a8b354b19781a3b0b4a0a690a190719071a970a9a0979781719071a970a9a097978171a970a9a1b5a5b3a2b3a0b3a893 1 7 (1594870468558) box21997_11_gram21 box21997_11_gram22
private theorem box21997_11_gram20_checked : box21997_11_gram20.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box21997_11_gram20_run box21997_11_gram20_left_eq box21997_11_gram20_right_eq box21997_11_gram21_checked box21997_11_gram22_checked

private def box21997_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram19_right.bind (run row21997Orientation.signs 32 0xa164a6b0b69061877194a064605286914091978176816581a6b0b690719061909460658761a465847184a064605254b1869184917091409176816581a6b094b0b4a0b6906190b46094607485847561a471946584a064605254b18691849140916581a6b094b0b4a0b6906190b4609460847561a46584605254b1849140916581a6b0b6906190b4609460658460b28691b640847561a454b140b1a6b0b4a0a640a1b3a0b3))).map Grid.toRows)
private def box21997_11_gram23_run0 : Option (Grid 12) := box21997_11_gram23_run0Rows.map Grid.ofRows
private theorem box21997_11_gram23_run0_eq : (box21997_11_gram19_right.bind (run row21997Orientation.signs 32 0xa164a6b0b69061877194a064605286914091978176816581a6b0b690719061909460658761a465847184a064605254b1869184917091409176816581a6b094b0b4a0b6906190b46094607485847561a471946584a064605254b18691849140916581a6b094b0b4a0b6906190b4609460847561a46584605254b1849140916581a6b0b6906190b4609460658460b28691b640847561a454b140b1a6b0b4a0a640a1b3a0b3)) = box21997_11_gram23_run0 := by decide +kernel

private def box21997_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram23_run0.bind (run row21997Orientation.signs 32 0xa164a6b0b69061877194a064605286914091978176816581a6b0b690719061909460658761a465847184a064605254b1869184917091409176816581a6b094b0b4a0b6906190b46094607485847561a471946584a064605254b18691849140916581a6b0))).map Grid.toRows)
private def box21997_11_gram23_run32 : Option (Grid 12) := box21997_11_gram23_run32Rows.map Grid.ofRows
private theorem box21997_11_gram23_run32_eq : (box21997_11_gram23_run0.bind (run row21997Orientation.signs 32 0xa164a6b0b69061877194a064605286914091978176816581a6b0b690719061909460658761a465847184a064605254b1869184917091409176816581a6b094b0b4a0b6906190b46094607485847561a471946584a064605254b18691849140916581a6b0)) = box21997_11_gram23_run32 := by decide +kernel

private def box21997_11_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram23_run32.bind (run row21997Orientation.signs 18 0xa164a6b0b69061877194a064605286914091978176816581a6b0b6907190619094606587))).map Grid.toRows)
private def box21997_11_gram23_run64 : Option (Grid 12) := box21997_11_gram23_run64Rows.map Grid.ofRows
private theorem box21997_11_gram23_run64_eq : (box21997_11_gram23_run32.bind (run row21997Orientation.signs 18 0xa164a6b0b69061877194a064605286914091978176816581a6b0b6907190619094606587)) = box21997_11_gram23_run64 := by decide +kernel

private theorem box21997_11_gram23_run : box21997_11_gram19_right.bind (run row21997Orientation.signs 82 0xa164a6b0b69061877194a064605286914091978176816581a6b0b690719061909460658761a465847184a064605254b1869184917091409176816581a6b094b0b4a0b6906190b46094607485847561a471946584a064605254b18691849140916581a6b094b0b4a0b6906190b4609460847561a46584605254b1849140916581a6b0b6906190b4609460658460b28691b640847561a454b140b1a6b0b4a0a640a1b3a0b3) = box21997_11_gram23_run64 :=
  run_from_eq row21997Orientation.signs 32 50 0xa164a6b0b69061877194a064605286914091978176816581a6b0b690719061909460658761a465847184a064605254b1869184917091409176816581a6b094b0b4a0b6906190b46094607485847561a471946584a064605254b18691849140916581a6b094b0b4a0b6906190b4609460847561a46584605254b1849140916581a6b0b6906190b4609460658460b28691b640847561a454b140b1a6b0b4a0a640a1b3a0b3 box21997_11_gram23_run0_eq (run_from_eq row21997Orientation.signs 32 18 0xa164a6b0b69061877194a064605286914091978176816581a6b0b690719061909460658761a465847184a064605254b1869184917091409176816581a6b094b0b4a0b6906190b46094607485847561a471946584a064605254b18691849140916581a6b0 box21997_11_gram23_run32_eq (box21997_11_gram23_run64_eq))

def box21997_11_gram23 : Tree 12 := .close 82 0xa164a6b0b69061877194a064605286914091978176816581a6b0b690719061909460658761a465847184a064605254b1869184917091409176816581a6b094b0b4a0b6906190b46094607485847561a471946584a064605254b18691849140916581a6b094b0b4a0b6906190b4609460847561a46584605254b1849140916581a6b0b6906190b4609460658460b28691b640847561a454b140b1a6b0b4a0a640a1b3a0b3
private theorem box21997_11_gram23_checked : box21997_11_gram23.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box21997_11_gram23_run (by decide +kernel)

def box21997_11_gram19 : Tree 12 := .split 2 0x8491b460 3 10 (30052053191623) box21997_11_gram20 box21997_11_gram23
private theorem box21997_11_gram19_checked : box21997_11_gram19.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box21997_11_gram19_run box21997_11_gram19_left_eq box21997_11_gram19_right_eq box21997_11_gram20_checked box21997_11_gram23_checked

def box21997_11_gram13 : Tree 12 := .split 20 0x4091946040919460409194604091946040919460409194604091946063b94091a6b0b69061909460 4 7 (-141392741669437) box21997_11_gram14 box21997_11_gram19
theorem box21997_11_gram13_checked : box21997_11_gram13.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box21997_11_gram13_run box21997_11_gram13_left_eq box21997_11_gram13_right_eq box21997_11_gram14_checked box21997_11_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

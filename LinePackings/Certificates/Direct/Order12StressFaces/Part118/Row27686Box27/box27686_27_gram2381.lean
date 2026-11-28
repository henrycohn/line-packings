module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram2381_run : box27686_27_gram2380_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2380_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2380_left

private def box27686_27_gram2381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2380_left 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram2381_left : Option (Grid 12) := box27686_27_gram2381_leftRows.map Grid.ofRows
private theorem box27686_27_gram2381_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2380_left 0 0 1 7 (-95348848973888) false = box27686_27_gram2381_left := by decide +kernel

private def box27686_27_gram2381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2380_left 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram2381_right : Option (Grid 12) := box27686_27_gram2381_rightRows.map Grid.ofRows
private theorem box27686_27_gram2381_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2380_left 0 0 1 7 (-95348848973888) true = box27686_27_gram2381_right := by decide +kernel

private def box27686_27_gram2382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2381_left.bind (run row27686Orientation.signs 16 0x703173212130321071a5705175312130321071a52173507375a1327175317031))).map Grid.toRows)
private def box27686_27_gram2382_run0 : Option (Grid 12) := box27686_27_gram2382_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2382_run0_eq : (box27686_27_gram2381_left.bind (run row27686Orientation.signs 16 0x703173212130321071a5705175312130321071a52173507375a1327175317031)) = box27686_27_gram2382_run0 := by decide +kernel

private theorem box27686_27_gram2382_run : box27686_27_gram2381_left.bind (run row27686Orientation.signs 16 0x703173212130321071a5705175312130321071a52173507375a1327175317031) = box27686_27_gram2382_run0 :=
  box27686_27_gram2382_run0_eq

def box27686_27_gram2382 : Tree 12 := .close 16 0x703173212130321071a5705175312130321071a52173507375a1327175317031
private theorem box27686_27_gram2382_checked : box27686_27_gram2382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2381_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2382_run (by decide +kernel)

private def box27686_27_gram2383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2381_right.bind (run row27686Orientation.signs 3 0x4351547175a1))).map Grid.toRows)
private def box27686_27_gram2383_run0 : Option (Grid 12) := box27686_27_gram2383_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2383_run0_eq : (box27686_27_gram2381_right.bind (run row27686Orientation.signs 3 0x4351547175a1)) = box27686_27_gram2383_run0 := by decide +kernel

private theorem box27686_27_gram2383_run : box27686_27_gram2381_right.bind (run row27686Orientation.signs 3 0x4351547175a1) = box27686_27_gram2383_run0 :=
  box27686_27_gram2383_run0_eq

private def box27686_27_gram2383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2383_run0 0 0 3 7 (79414942789378) false).map Grid.toRows)
private def box27686_27_gram2383_left : Option (Grid 12) := box27686_27_gram2383_leftRows.map Grid.ofRows
private theorem box27686_27_gram2383_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2383_run0 0 0 3 7 (79414942789378) false = box27686_27_gram2383_left := by decide +kernel

private def box27686_27_gram2383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2383_run0 0 0 3 7 (79414942789378) true).map Grid.toRows)
private def box27686_27_gram2383_right : Option (Grid 12) := box27686_27_gram2383_rightRows.map Grid.ofRows
private theorem box27686_27_gram2383_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2383_run0 0 0 3 7 (79414942789378) true = box27686_27_gram2383_right := by decide +kernel

private def box27686_27_gram2384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2383_left.bind (run row27686Orientation.signs 4 0x9741403191734371))).map Grid.toRows)
private def box27686_27_gram2384_run0 : Option (Grid 12) := box27686_27_gram2384_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2384_run0_eq : (box27686_27_gram2383_left.bind (run row27686Orientation.signs 4 0x9741403191734371)) = box27686_27_gram2384_run0 := by decide +kernel

private theorem box27686_27_gram2384_run : box27686_27_gram2383_left.bind (run row27686Orientation.signs 4 0x9741403191734371) = box27686_27_gram2384_run0 :=
  box27686_27_gram2384_run0_eq

private def box27686_27_gram2384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2384_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2384_left : Option (Grid 12) := box27686_27_gram2384_leftRows.map Grid.ofRows
private theorem box27686_27_gram2384_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2384_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2384_left := by decide +kernel

private def box27686_27_gram2384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2384_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2384_right : Option (Grid 12) := box27686_27_gram2384_rightRows.map Grid.ofRows
private theorem box27686_27_gram2384_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2384_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2384_right := by decide +kernel

private def box27686_27_gram2385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2384_left.bind (run row27686Orientation.signs 4 0xa051507353717051))).map Grid.toRows)
private def box27686_27_gram2385_run0 : Option (Grid 12) := box27686_27_gram2385_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2385_run0_eq : (box27686_27_gram2384_left.bind (run row27686Orientation.signs 4 0xa051507353717051)) = box27686_27_gram2385_run0 := by decide +kernel

private theorem box27686_27_gram2385_run : box27686_27_gram2384_left.bind (run row27686Orientation.signs 4 0xa051507353717051) = box27686_27_gram2385_run0 :=
  box27686_27_gram2385_run0_eq

private def box27686_27_gram2385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2385_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram2385_left : Option (Grid 12) := box27686_27_gram2385_leftRows.map Grid.ofRows
private theorem box27686_27_gram2385_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2385_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram2385_left := by decide +kernel

private def box27686_27_gram2385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2385_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram2385_right : Option (Grid 12) := box27686_27_gram2385_rightRows.map Grid.ofRows
private theorem box27686_27_gram2385_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2385_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram2385_right := by decide +kernel

private def box27686_27_gram2386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2385_left.bind (run row27686Orientation.signs 32 0x93a8a39898a0a980a94090a8a0848493807387a184a0a94087a38193a983a0738073a341403198a0a940984084a787a380a384939173a0739143a471a37143717031))).map Grid.toRows)
private def box27686_27_gram2386_run0 : Option (Grid 12) := box27686_27_gram2386_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2386_run0_eq : (box27686_27_gram2385_left.bind (run row27686Orientation.signs 32 0x93a8a39898a0a980a94090a8a0848493807387a184a0a94087a38193a983a0738073a341403198a0a940984084a787a380a384939173a0739143a471a37143717031)) = box27686_27_gram2386_run0 := by decide +kernel

private def box27686_27_gram2386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2386_run0.bind (run row27686Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box27686_27_gram2386_run32 : Option (Grid 12) := box27686_27_gram2386_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2386_run32_eq : (box27686_27_gram2386_run0.bind (run row27686Orientation.signs 1 0x93a8)) = box27686_27_gram2386_run32 := by decide +kernel

private theorem box27686_27_gram2386_run : box27686_27_gram2385_left.bind (run row27686Orientation.signs 33 0x93a8a39898a0a980a94090a8a0848493807387a184a0a94087a38193a983a0738073a341403198a0a940984084a787a380a384939173a0739143a471a37143717031) = box27686_27_gram2386_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x93a8a39898a0a980a94090a8a0848493807387a184a0a94087a38193a983a0738073a341403198a0a940984084a787a380a384939173a0739143a471a37143717031 box27686_27_gram2386_run0_eq (box27686_27_gram2386_run32_eq)

def box27686_27_gram2386 : Tree 12 := .close 33 0x93a8a39898a0a980a94090a8a0848493807387a184a0a94087a38193a983a0738073a341403198a0a940984084a787a380a384939173a0739143a471a37143717031
private theorem box27686_27_gram2386_checked : box27686_27_gram2386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2385_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2386_run (by decide +kernel)

private def box27686_27_gram2387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2385_right.bind (run row27686Orientation.signs 32 0x91739174978387a18741819391738471984091749783807387a1819391739174978387a1819391739174978387a1874184a08493819398a0a940807387a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_27_gram2387_run0 : Option (Grid 12) := box27686_27_gram2387_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2387_run0_eq : (box27686_27_gram2385_right.bind (run row27686Orientation.signs 32 0x91739174978387a18741819391738471984091749783807387a1819391739174978387a1819391739174978387a1874184a08493819398a0a940807387a3a0739143a471a37143717031)) = box27686_27_gram2387_run0 := by decide +kernel

private def box27686_27_gram2387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2387_run0.bind (run row27686Orientation.signs 5 0x91739174978387a18741))).map Grid.toRows)
private def box27686_27_gram2387_run32 : Option (Grid 12) := box27686_27_gram2387_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2387_run32_eq : (box27686_27_gram2387_run0.bind (run row27686Orientation.signs 5 0x91739174978387a18741)) = box27686_27_gram2387_run32 := by decide +kernel

private theorem box27686_27_gram2387_run : box27686_27_gram2385_right.bind (run row27686Orientation.signs 37 0x91739174978387a18741819391738471984091749783807387a1819391739174978387a1819391739174978387a1874184a08493819398a0a940807387a3a0739143a471a37143717031) = box27686_27_gram2387_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x91739174978387a18741819391738471984091749783807387a1819391739174978387a1819391739174978387a1874184a08493819398a0a940807387a3a0739143a471a37143717031 box27686_27_gram2387_run0_eq (box27686_27_gram2387_run32_eq)

def box27686_27_gram2387 : Tree 12 := .close 37 0x91739174978387a18741819391738471984091749783807387a1819391739174978387a1819391739174978387a1874184a08493819398a0a940807387a3a0739143a471a37143717031
private theorem box27686_27_gram2387_checked : box27686_27_gram2387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2385_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2387_run (by decide +kernel)

def box27686_27_gram2385 : Tree 12 := .split 4 0xa051507353717051 1 7 (-84162388267941) box27686_27_gram2386 box27686_27_gram2387
private theorem box27686_27_gram2385_checked : box27686_27_gram2385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2384_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2385_run box27686_27_gram2385_left_eq box27686_27_gram2385_right_eq box27686_27_gram2386_checked box27686_27_gram2387_checked

private def box27686_27_gram2388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2384_right.bind (run row27686Orientation.signs 3 0x5073705175a1))).map Grid.toRows)
private def box27686_27_gram2388_run0 : Option (Grid 12) := box27686_27_gram2388_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2388_run0_eq : (box27686_27_gram2384_right.bind (run row27686Orientation.signs 3 0x5073705175a1)) = box27686_27_gram2388_run0 := by decide +kernel

private theorem box27686_27_gram2388_run : box27686_27_gram2384_right.bind (run row27686Orientation.signs 3 0x5073705175a1) = box27686_27_gram2388_run0 :=
  box27686_27_gram2388_run0_eq

private def box27686_27_gram2388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2388_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram2388_left : Option (Grid 12) := box27686_27_gram2388_leftRows.map Grid.ofRows
private theorem box27686_27_gram2388_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2388_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram2388_left := by decide +kernel

private def box27686_27_gram2388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2388_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram2388_right : Option (Grid 12) := box27686_27_gram2388_rightRows.map Grid.ofRows
private theorem box27686_27_gram2388_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2388_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram2388_right := by decide +kernel

private def box27686_27_gram2389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2388_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b99675617596738273807398438741762187a084a0974061a596a38193a9839873807363524031a621213087a38493a2735273765395439143635261529571a351435198a03270a9409840974021305273807391436372547153714351a051705150314031327084a7a67587a375a1a4715471a3716371537143713271705175317031))).map Grid.toRows)
private def box27686_27_gram2389_run0 : Option (Grid 12) := box27686_27_gram2389_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2389_run0_eq : (box27686_27_gram2388_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b99675617596738273807398438741762187a084a0974061a596a38193a9839873807363524031a621213087a38493a2735273765395439143635261529571a351435198a03270a9409840974021305273807391436372547153714351a051705150314031327084a7a67587a375a1a4715471a3716371537143713271705175317031)) = box27686_27_gram2389_run0 := by decide +kernel

private def box27686_27_gram2389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2389_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b99675617596738273807398438741762187a084a0974061a596a38193a9839873807363524031a621213087a38493a2735273765395439143635261529571a3514351))).map Grid.toRows)
private def box27686_27_gram2389_run32 : Option (Grid 12) := box27686_27_gram2389_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2389_run32_eq : (box27686_27_gram2389_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a086b99675617596738273807398438741762187a084a0974061a596a38193a9839873807363524031a621213087a38493a2735273765395439143635261529571a3514351)) = box27686_27_gram2389_run32 := by decide +kernel

private def box27686_27_gram2389_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2389_run32.bind (run row27686Orientation.signs 11 0x86b996b898b6967598438621762184a082a086b99675))).map Grid.toRows)
private def box27686_27_gram2389_run64 : Option (Grid 12) := box27686_27_gram2389_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2389_run64_eq : (box27686_27_gram2389_run32.bind (run row27686Orientation.signs 11 0x86b996b898b6967598438621762184a082a086b99675)) = box27686_27_gram2389_run64 := by decide +kernel

private theorem box27686_27_gram2389_run : box27686_27_gram2388_left.bind (run row27686Orientation.signs 75 0x86b996b898b6967598438621762184a082a086b99675617596738273807398438741762187a084a0974061a596a38193a9839873807363524031a621213087a38493a2735273765395439143635261529571a351435198a03270a9409840974021305273807391436372547153714351a051705150314031327084a7a67587a375a1a4715471a3716371537143713271705175317031) = box27686_27_gram2389_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x86b996b898b6967598438621762184a082a086b99675617596738273807398438741762187a084a0974061a596a38193a9839873807363524031a621213087a38493a2735273765395439143635261529571a351435198a03270a9409840974021305273807391436372547153714351a051705150314031327084a7a67587a375a1a4715471a3716371537143713271705175317031 box27686_27_gram2389_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x86b996b898b6967598438621762184a082a086b99675617596738273807398438741762187a084a0974061a596a38193a9839873807363524031a621213087a38493a2735273765395439143635261529571a3514351 box27686_27_gram2389_run32_eq (box27686_27_gram2389_run64_eq))

def box27686_27_gram2389 : Tree 12 := .close 75 0x86b996b898b6967598438621762184a082a086b99675617596738273807398438741762187a084a0974061a596a38193a9839873807363524031a621213087a38493a2735273765395439143635261529571a351435198a03270a9409840974021305273807391436372547153714351a051705150314031327084a7a67587a375a1a4715471a3716371537143713271705175317031
private theorem box27686_27_gram2389_checked : box27686_27_gram2389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2388_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2389_run (by decide +kernel)

private def box27686_27_gram2390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2388_right.bind (run row27686Orientation.signs 17 0x765363727051503140313270984084a787a3807375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram2390_run0 : Option (Grid 12) := box27686_27_gram2390_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2390_run0_eq : (box27686_27_gram2388_right.bind (run row27686Orientation.signs 17 0x765363727051503140313270984084a787a3807375a1a471a3716371537143717031)) = box27686_27_gram2390_run0 := by decide +kernel

private theorem box27686_27_gram2390_run : box27686_27_gram2388_right.bind (run row27686Orientation.signs 17 0x765363727051503140313270984084a787a3807375a1a471a3716371537143717031) = box27686_27_gram2390_run0 :=
  box27686_27_gram2390_run0_eq

private def box27686_27_gram2390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2390_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2390_left : Option (Grid 12) := box27686_27_gram2390_leftRows.map Grid.ofRows
private theorem box27686_27_gram2390_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2390_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2390_left := by decide +kernel

private def box27686_27_gram2390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2390_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2390_right : Option (Grid 12) := box27686_27_gram2390_rightRows.map Grid.ofRows
private theorem box27686_27_gram2390_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2390_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2390_right := by decide +kernel

private def box27686_27_gram2391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2390_left.bind (run row27686Orientation.signs 16 0x8193987332709840974084a787a380a38493a07391436372a371537143717031))).map Grid.toRows)
private def box27686_27_gram2391_run0 : Option (Grid 12) := box27686_27_gram2391_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2391_run0_eq : (box27686_27_gram2390_left.bind (run row27686Orientation.signs 16 0x8193987332709840974084a787a380a38493a07391436372a371537143717031)) = box27686_27_gram2391_run0 := by decide +kernel

private theorem box27686_27_gram2391_run : box27686_27_gram2390_left.bind (run row27686Orientation.signs 16 0x8193987332709840974084a787a380a38493a07391436372a371537143717031) = box27686_27_gram2391_run0 :=
  box27686_27_gram2391_run0_eq

private def box27686_27_gram2391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2391_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2391_left : Option (Grid 12) := box27686_27_gram2391_leftRows.map Grid.ofRows
private theorem box27686_27_gram2391_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2391_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2391_left := by decide +kernel

private def box27686_27_gram2391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2391_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2391_right : Option (Grid 12) := box27686_27_gram2391_rightRows.map Grid.ofRows
private theorem box27686_27_gram2391_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2391_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2391_right := by decide +kernel

private def box27686_27_gram2392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2391_left.bind (run row27686Orientation.signs 32 0x862121a086b996b8967561759783827387a19571a05187415031862176219840974086b961a598a396a3849381939173a6537653954391439043635295715371403184a021a0a94043a7a675a98397839873a27382735273807387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2392_run0 : Option (Grid 12) := box27686_27_gram2392_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2392_run0_eq : (box27686_27_gram2391_left.bind (run row27686Orientation.signs 32 0x862121a086b996b8967561759783827387a19571a05187415031862176219840974086b961a598a396a3849381939173a6537653954391439043635295715371403184a021a0a94043a7a675a98397839873a27382735273807387a175a154a182a1a471a371a051)) = box27686_27_gram2392_run0 := by decide +kernel

private def box27686_27_gram2392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2392_run0.bind (run row27686Orientation.signs 20 0x862121a086b996b8967561759783827387a19571a05187415031862176219840974086b961a598a3))).map Grid.toRows)
private def box27686_27_gram2392_run32 : Option (Grid 12) := box27686_27_gram2392_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2392_run32_eq : (box27686_27_gram2392_run0.bind (run row27686Orientation.signs 20 0x862121a086b996b8967561759783827387a19571a05187415031862176219840974086b961a598a3)) = box27686_27_gram2392_run32 := by decide +kernel

private theorem box27686_27_gram2392_run : box27686_27_gram2391_left.bind (run row27686Orientation.signs 52 0x862121a086b996b8967561759783827387a19571a05187415031862176219840974086b961a598a396a3849381939173a6537653954391439043635295715371403184a021a0a94043a7a675a98397839873a27382735273807387a175a154a182a1a471a371a051) = box27686_27_gram2392_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x862121a086b996b8967561759783827387a19571a05187415031862176219840974086b961a598a396a3849381939173a6537653954391439043635295715371403184a021a0a94043a7a675a98397839873a27382735273807387a175a154a182a1a471a371a051 box27686_27_gram2392_run0_eq (box27686_27_gram2392_run32_eq)

def box27686_27_gram2392 : Tree 12 := .close 52 0x862121a086b996b8967561759783827387a19571a05187415031862176219840974086b961a598a396a3849381939173a6537653954391439043635295715371403184a021a0a94043a7a675a98397839873a27382735273807387a175a154a182a1a471a371a051
private theorem box27686_27_gram2392_checked : box27686_27_gram2392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2391_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2392_run (by decide +kernel)

private def box27686_27_gram2393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2391_right.bind (run row27686Orientation.signs 32 0x98b6967586217621984086b996b89675617596a380739843954387a18621762184a021a0a94061a584938193a2738273a0738073a65376539143635295715371a34143a7a67587a3527375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2393_run0 : Option (Grid 12) := box27686_27_gram2393_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2393_run0_eq : (box27686_27_gram2391_right.bind (run row27686Orientation.signs 32 0x98b6967586217621984086b996b89675617596a380739843954387a18621762184a021a0a94061a584938193a2738273a0738073a65376539143635295715371a34143a7a67587a3527375a154a182a1a471a371a051)) = box27686_27_gram2393_run0 := by decide +kernel

private def box27686_27_gram2393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2393_run0.bind (run row27686Orientation.signs 11 0x98b6967586217621984086b996b89675617596a38073))).map Grid.toRows)
private def box27686_27_gram2393_run32 : Option (Grid 12) := box27686_27_gram2393_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2393_run32_eq : (box27686_27_gram2393_run0.bind (run row27686Orientation.signs 11 0x98b6967586217621984086b996b89675617596a38073)) = box27686_27_gram2393_run32 := by decide +kernel

private theorem box27686_27_gram2393_run : box27686_27_gram2391_right.bind (run row27686Orientation.signs 43 0x98b6967586217621984086b996b89675617596a380739843954387a18621762184a021a0a94061a584938193a2738273a0738073a65376539143635295715371a34143a7a67587a3527375a154a182a1a471a371a051) = box27686_27_gram2393_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b6967586217621984086b996b89675617596a380739843954387a18621762184a021a0a94061a584938193a2738273a0738073a65376539143635295715371a34143a7a67587a3527375a154a182a1a471a371a051 box27686_27_gram2393_run0_eq (box27686_27_gram2393_run32_eq)

def box27686_27_gram2393 : Tree 12 := .close 43 0x98b6967586217621984086b996b89675617596a380739843954387a18621762184a021a0a94061a584938193a2738273a0738073a65376539143635295715371a34143a7a67587a3527375a154a182a1a471a371a051
private theorem box27686_27_gram2393_checked : box27686_27_gram2393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2391_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2393_run (by decide +kernel)

def box27686_27_gram2391 : Tree 12 := .split 16 0x8193987332709840974084a787a380a38493a07391436372a371537143717031 1 10 (135538463514766) box27686_27_gram2392 box27686_27_gram2393
private theorem box27686_27_gram2391_checked : box27686_27_gram2391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2390_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2391_run box27686_27_gram2391_left_eq box27686_27_gram2391_right_eq box27686_27_gram2392_checked box27686_27_gram2393_checked

private def box27686_27_gram2394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2390_right.bind (run row27686Orientation.signs 24 0x6352819398735273807332709840974084a787a380a38493a07391436372a37163715371437132717051753170313270))).map Grid.toRows)
private def box27686_27_gram2394_run0 : Option (Grid 12) := box27686_27_gram2394_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2394_run0_eq : (box27686_27_gram2390_right.bind (run row27686Orientation.signs 24 0x6352819398735273807332709840974084a787a380a38493a07391436372a37163715371437132717051753170313270)) = box27686_27_gram2394_run0 := by decide +kernel

private theorem box27686_27_gram2394_run : box27686_27_gram2390_right.bind (run row27686Orientation.signs 24 0x6352819398735273807332709840974084a787a380a38493a07391436372a37163715371437132717051753170313270) = box27686_27_gram2394_run0 :=
  box27686_27_gram2394_run0_eq

private def box27686_27_gram2394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2394_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram2394_left : Option (Grid 12) := box27686_27_gram2394_leftRows.map Grid.ofRows
private theorem box27686_27_gram2394_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2394_run0 0 0 1 10 (135538463514766) false = box27686_27_gram2394_left := by decide +kernel

private def box27686_27_gram2394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2394_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram2394_right : Option (Grid 12) := box27686_27_gram2394_rightRows.map Grid.ofRows
private theorem box27686_27_gram2394_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2394_run0 0 0 1 10 (135538463514766) true = box27686_27_gram2394_right := by decide +kernel

private def box27686_27_gram2395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2394_left.bind (run row27686Orientation.signs 32 0x98b69675978387a19571862176219840974086b996b861a596a390a384938193917376539843914363524031a621862184a082a021a0a980a94043a761a5a6759783a27352738073a65387a175a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2395_run0 : Option (Grid 12) := box27686_27_gram2395_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2395_run0_eq : (box27686_27_gram2394_left.bind (run row27686Orientation.signs 32 0x98b69675978387a19571862176219840974086b996b861a596a390a384938193917376539843914363524031a621862184a082a021a0a980a94043a761a5a6759783a27352738073a65387a175a1a471a371a051)) = box27686_27_gram2395_run0 := by decide +kernel

private def box27686_27_gram2395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2395_run0.bind (run row27686Orientation.signs 10 0x98b69675978387a19571862176219840974086b9))).map Grid.toRows)
private def box27686_27_gram2395_run32 : Option (Grid 12) := box27686_27_gram2395_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2395_run32_eq : (box27686_27_gram2395_run0.bind (run row27686Orientation.signs 10 0x98b69675978387a19571862176219840974086b9)) = box27686_27_gram2395_run32 := by decide +kernel

private theorem box27686_27_gram2395_run : box27686_27_gram2394_left.bind (run row27686Orientation.signs 42 0x98b69675978387a19571862176219840974086b996b861a596a390a384938193917376539843914363524031a621862184a082a021a0a980a94043a761a5a6759783a27352738073a65387a175a1a471a371a051) = box27686_27_gram2395_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b69675978387a19571862176219840974086b996b861a596a390a384938193917376539843914363524031a621862184a082a021a0a980a94043a761a5a6759783a27352738073a65387a175a1a471a371a051 box27686_27_gram2395_run0_eq (box27686_27_gram2395_run32_eq)

def box27686_27_gram2395 : Tree 12 := .close 42 0x98b69675978387a19571862176219840974086b996b861a596a390a384938193917376539843914363524031a621862184a082a021a0a980a94043a761a5a6759783a27352738073a65387a175a1a471a371a051
private theorem box27686_27_gram2395_checked : box27686_27_gram2395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2394_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2395_run (by decide +kernel)

private def box27686_27_gram2396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2394_right.bind (run row27686Orientation.signs 32 0x862182a021a086b996b898b6967561759783a2738073984387a19571a351a05150318621762184a082a03270974086b961a596a38193807376539843954391436352957153717051a62184a021a0a94043a761a5a67587a3a983a2735273a073a65375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2396_run0 : Option (Grid 12) := box27686_27_gram2396_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2396_run0_eq : (box27686_27_gram2394_right.bind (run row27686Orientation.signs 32 0x862182a021a086b996b898b6967561759783a2738073984387a19571a351a05150318621762184a082a03270974086b961a596a38193807376539843954391436352957153717051a62184a021a0a94043a761a5a67587a3a983a2735273a073a65375a154a182a1a471a371a051)) = box27686_27_gram2396_run0 := by decide +kernel

private def box27686_27_gram2396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2396_run0.bind (run row27686Orientation.signs 23 0x862182a021a086b996b898b6967561759783a2738073984387a19571a351a05150318621762184a082a032709740))).map Grid.toRows)
private def box27686_27_gram2396_run32 : Option (Grid 12) := box27686_27_gram2396_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2396_run32_eq : (box27686_27_gram2396_run0.bind (run row27686Orientation.signs 23 0x862182a021a086b996b898b6967561759783a2738073984387a19571a351a05150318621762184a082a032709740)) = box27686_27_gram2396_run32 := by decide +kernel

private theorem box27686_27_gram2396_run : box27686_27_gram2394_right.bind (run row27686Orientation.signs 55 0x862182a021a086b996b898b6967561759783a2738073984387a19571a351a05150318621762184a082a03270974086b961a596a38193807376539843954391436352957153717051a62184a021a0a94043a761a5a67587a3a983a2735273a073a65375a154a182a1a471a371a051) = box27686_27_gram2396_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x862182a021a086b996b898b6967561759783a2738073984387a19571a351a05150318621762184a082a03270974086b961a596a38193807376539843954391436352957153717051a62184a021a0a94043a761a5a67587a3a983a2735273a073a65375a154a182a1a471a371a051 box27686_27_gram2396_run0_eq (box27686_27_gram2396_run32_eq)

def box27686_27_gram2396 : Tree 12 := .close 55 0x862182a021a086b996b898b6967561759783a2738073984387a19571a351a05150318621762184a082a03270974086b961a596a38193807376539843954391436352957153717051a62184a021a0a94043a761a5a67587a3a983a2735273a073a65375a154a182a1a471a371a051
private theorem box27686_27_gram2396_checked : box27686_27_gram2396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2394_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2396_run (by decide +kernel)

def box27686_27_gram2394 : Tree 12 := .split 24 0x6352819398735273807332709840974084a787a380a38493a07391436372a37163715371437132717051753170313270 1 10 (135538463514766) box27686_27_gram2395 box27686_27_gram2396
private theorem box27686_27_gram2394_checked : box27686_27_gram2394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2390_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2394_run box27686_27_gram2394_left_eq box27686_27_gram2394_right_eq box27686_27_gram2395_checked box27686_27_gram2396_checked

def box27686_27_gram2390 : Tree 12 := .split 17 0x765363727051503140313270984084a787a3807375a1a471a3716371537143717031 3 7 (73526531741824) box27686_27_gram2391 box27686_27_gram2394
private theorem box27686_27_gram2390_checked : box27686_27_gram2390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2388_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2390_run box27686_27_gram2390_left_eq box27686_27_gram2390_right_eq box27686_27_gram2391_checked box27686_27_gram2394_checked

def box27686_27_gram2388 : Tree 12 := .split 3 0x5073705175a1 1 7 (-84162388267941) box27686_27_gram2389 box27686_27_gram2390
private theorem box27686_27_gram2388_checked : box27686_27_gram2388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2384_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2388_run box27686_27_gram2388_left_eq box27686_27_gram2388_right_eq box27686_27_gram2389_checked box27686_27_gram2390_checked

def box27686_27_gram2384 : Tree 12 := .split 4 0x9741403191734371 1 10 (129890654105473) box27686_27_gram2385 box27686_27_gram2388
private theorem box27686_27_gram2384_checked : box27686_27_gram2384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2383_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2384_run box27686_27_gram2384_left_eq box27686_27_gram2384_right_eq box27686_27_gram2385_checked box27686_27_gram2388_checked

private def box27686_27_gram2397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2383_right.bind (run row27686Orientation.signs 5 0x32102130327197317531))).map Grid.toRows)
private def box27686_27_gram2397_run0 : Option (Grid 12) := box27686_27_gram2397_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2397_run0_eq : (box27686_27_gram2383_right.bind (run row27686Orientation.signs 5 0x32102130327197317531)) = box27686_27_gram2397_run0 := by decide +kernel

private theorem box27686_27_gram2397_run : box27686_27_gram2383_right.bind (run row27686Orientation.signs 5 0x32102130327197317531) = box27686_27_gram2397_run0 :=
  box27686_27_gram2397_run0_eq

private def box27686_27_gram2397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2397_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2397_left : Option (Grid 12) := box27686_27_gram2397_leftRows.map Grid.ofRows
private theorem box27686_27_gram2397_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2397_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2397_left := by decide +kernel

private def box27686_27_gram2397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2397_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2397_right : Option (Grid 12) := box27686_27_gram2397_rightRows.map Grid.ofRows
private theorem box27686_27_gram2397_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2397_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2397_right := by decide +kernel

private def box27686_27_gram2398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2397_left.bind (run row27686Orientation.signs 4 0x5073705184a7a471))).map Grid.toRows)
private def box27686_27_gram2398_run0 : Option (Grid 12) := box27686_27_gram2398_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2398_run0_eq : (box27686_27_gram2397_left.bind (run row27686Orientation.signs 4 0x5073705184a7a471)) = box27686_27_gram2398_run0 := by decide +kernel

private theorem box27686_27_gram2398_run : box27686_27_gram2397_left.bind (run row27686Orientation.signs 4 0x5073705184a7a471) = box27686_27_gram2398_run0 :=
  box27686_27_gram2398_run0_eq

private def box27686_27_gram2398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2398_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram2398_left : Option (Grid 12) := box27686_27_gram2398_leftRows.map Grid.ofRows
private theorem box27686_27_gram2398_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2398_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram2398_left := by decide +kernel

private def box27686_27_gram2398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2398_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram2398_right : Option (Grid 12) := box27686_27_gram2398_rightRows.map Grid.ofRows
private theorem box27686_27_gram2398_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2398_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram2398_right := by decide +kernel

private def box27686_27_gram2399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2398_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_27_gram2399_run0 : Option (Grid 12) := box27686_27_gram2399_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2399_run0_eq : (box27686_27_gram2398_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_27_gram2399_run0 := by decide +kernel

private theorem box27686_27_gram2399_run : box27686_27_gram2398_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_27_gram2399_run0 :=
  box27686_27_gram2399_run0_eq

def box27686_27_gram2399 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_27_gram2399_checked : box27686_27_gram2399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2398_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2399_run (by decide +kernel)

private def box27686_27_gram2400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2398_right.bind (run row27686Orientation.signs 31 0x807387a0807387a080737653637287a084a0807387a0807387a0807387a080734351a05132705471537170515031403187a375a1a471a371537143717031))).map Grid.toRows)
private def box27686_27_gram2400_run0 : Option (Grid 12) := box27686_27_gram2400_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2400_run0_eq : (box27686_27_gram2398_right.bind (run row27686Orientation.signs 31 0x807387a0807387a080737653637287a084a0807387a0807387a0807387a080734351a05132705471537170515031403187a375a1a471a371537143717031)) = box27686_27_gram2400_run0 := by decide +kernel

private theorem box27686_27_gram2400_run : box27686_27_gram2398_right.bind (run row27686Orientation.signs 31 0x807387a0807387a080737653637287a084a0807387a0807387a0807387a080734351a05132705471537170515031403187a375a1a471a371537143717031) = box27686_27_gram2400_run0 :=
  box27686_27_gram2400_run0_eq

private def box27686_27_gram2400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2400_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram2400_left : Option (Grid 12) := box27686_27_gram2400_leftRows.map Grid.ofRows
private theorem box27686_27_gram2400_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2400_run0 0 0 3 7 (85303353836932) false = box27686_27_gram2400_left := by decide +kernel

private def box27686_27_gram2400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2400_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram2400_right : Option (Grid 12) := box27686_27_gram2400_rightRows.map Grid.ofRows
private theorem box27686_27_gram2400_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2400_run0 0 0 3 7 (85303353836932) true = box27686_27_gram2400_right := by decide +kernel

private def box27686_27_gram2401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2400_left.bind (run row27686Orientation.signs 32 0x98b69675867595749783857387a19571974187317621984096b861a58193917398439031a621862184a0213091749783a2738273807376536352615287a18741403184a032702130849381935273a07391436372a37153714371703132709840))).map Grid.toRows)
private def box27686_27_gram2401_run0 : Option (Grid 12) := box27686_27_gram2401_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2401_run0_eq : (box27686_27_gram2400_left.bind (run row27686Orientation.signs 32 0x98b69675867595749783857387a19571974187317621984096b861a58193917398439031a621862184a0213091749783a2738273807376536352615287a18741403184a032702130849381935273a07391436372a37153714371703132709840)) = box27686_27_gram2401_run0 := by decide +kernel

private def box27686_27_gram2401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2401_run0.bind (run row27686Orientation.signs 16 0x98b69675867595749783857387a19571974187317621984096b861a581939173))).map Grid.toRows)
private def box27686_27_gram2401_run32 : Option (Grid 12) := box27686_27_gram2401_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2401_run32_eq : (box27686_27_gram2401_run0.bind (run row27686Orientation.signs 16 0x98b69675867595749783857387a19571974187317621984096b861a581939173)) = box27686_27_gram2401_run32 := by decide +kernel

private theorem box27686_27_gram2401_run : box27686_27_gram2400_left.bind (run row27686Orientation.signs 48 0x98b69675867595749783857387a19571974187317621984096b861a58193917398439031a621862184a0213091749783a2738273807376536352615287a18741403184a032702130849381935273a07391436372a37153714371703132709840) = box27686_27_gram2401_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b69675867595749783857387a19571974187317621984096b861a58193917398439031a621862184a0213091749783a2738273807376536352615287a18741403184a032702130849381935273a07391436372a37153714371703132709840 box27686_27_gram2401_run0_eq (box27686_27_gram2401_run32_eq)

def box27686_27_gram2401 : Tree 12 := .close 48 0x98b69675867595749783857387a19571974187317621984096b861a58193917398439031a621862184a0213091749783a2738273807376536352615287a18741403184a032702130849381935273a07391436372a37153714371703132709840
private theorem box27686_27_gram2401_checked : box27686_27_gram2401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2400_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2401_run (by decide +kernel)

private def box27686_27_gram2402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2400_right.bind (run row27686Orientation.signs 32 0x98b69675978395718621762187a082a098409740213086b996b8617596a38673827380739843954363526152763287a19571a271874195315431403184a03270a94021306320a675a37584938193a983a2735273a07380736073765391436372a371637153714371327170517531703187a09840))).map Grid.toRows)
private def box27686_27_gram2402_run0 : Option (Grid 12) := box27686_27_gram2402_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2402_run0_eq : (box27686_27_gram2400_right.bind (run row27686Orientation.signs 32 0x98b69675978395718621762187a082a098409740213086b996b8617596a38673827380739843954363526152763287a19571a271874195315431403184a03270a94021306320a675a37584938193a983a2735273a07380736073765391436372a371637153714371327170517531703187a09840)) = box27686_27_gram2402_run0 := by decide +kernel

private def box27686_27_gram2402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2402_run0.bind (run row27686Orientation.signs 26 0x98b69675978395718621762187a082a098409740213086b996b8617596a38673827380739843954363526152763287a19571a271))).map Grid.toRows)
private def box27686_27_gram2402_run32 : Option (Grid 12) := box27686_27_gram2402_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2402_run32_eq : (box27686_27_gram2402_run0.bind (run row27686Orientation.signs 26 0x98b69675978395718621762187a082a098409740213086b996b8617596a38673827380739843954363526152763287a19571a271)) = box27686_27_gram2402_run32 := by decide +kernel

private theorem box27686_27_gram2402_run : box27686_27_gram2400_right.bind (run row27686Orientation.signs 58 0x98b69675978395718621762187a082a098409740213086b996b8617596a38673827380739843954363526152763287a19571a271874195315431403184a03270a94021306320a675a37584938193a983a2735273a07380736073765391436372a371637153714371327170517531703187a09840) = box27686_27_gram2402_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x98b69675978395718621762187a082a098409740213086b996b8617596a38673827380739843954363526152763287a19571a271874195315431403184a03270a94021306320a675a37584938193a983a2735273a07380736073765391436372a371637153714371327170517531703187a09840 box27686_27_gram2402_run0_eq (box27686_27_gram2402_run32_eq)

def box27686_27_gram2402 : Tree 12 := .close 58 0x98b69675978395718621762187a082a098409740213086b996b8617596a38673827380739843954363526152763287a19571a271874195315431403184a03270a94021306320a675a37584938193a983a2735273a07380736073765391436372a371637153714371327170517531703187a09840
private theorem box27686_27_gram2402_checked : box27686_27_gram2402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2400_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2402_run (by decide +kernel)

def box27686_27_gram2400 : Tree 12 := .split 31 0x807387a0807387a080737653637287a084a0807387a0807387a0807387a080734351a05132705471537170515031403187a375a1a471a371537143717031 3 7 (85303353836932) box27686_27_gram2401 box27686_27_gram2402
private theorem box27686_27_gram2400_checked : box27686_27_gram2400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2398_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2400_run box27686_27_gram2400_left_eq box27686_27_gram2400_right_eq box27686_27_gram2401_checked box27686_27_gram2402_checked

def box27686_27_gram2398 : Tree 12 := .split 4 0x5073705184a7a471 1 7 (-84162388267941) box27686_27_gram2399 box27686_27_gram2400
private theorem box27686_27_gram2398_checked : box27686_27_gram2398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2397_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2398_run box27686_27_gram2398_left_eq box27686_27_gram2398_right_eq box27686_27_gram2399_checked box27686_27_gram2400_checked

private def box27686_27_gram2403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2397_right.bind (run row27686Orientation.signs 5 0x637250315073537175a1))).map Grid.toRows)
private def box27686_27_gram2403_run0 : Option (Grid 12) := box27686_27_gram2403_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2403_run0_eq : (box27686_27_gram2397_right.bind (run row27686Orientation.signs 5 0x637250315073537175a1)) = box27686_27_gram2403_run0 := by decide +kernel

private theorem box27686_27_gram2403_run : box27686_27_gram2397_right.bind (run row27686Orientation.signs 5 0x637250315073537175a1) = box27686_27_gram2403_run0 :=
  box27686_27_gram2403_run0_eq

private def box27686_27_gram2403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2403_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram2403_left : Option (Grid 12) := box27686_27_gram2403_leftRows.map Grid.ofRows
private theorem box27686_27_gram2403_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2403_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram2403_left := by decide +kernel

private def box27686_27_gram2403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2403_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram2403_right : Option (Grid 12) := box27686_27_gram2403_rightRows.map Grid.ofRows
private theorem box27686_27_gram2403_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2403_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram2403_right := by decide +kernel

private def box27686_27_gram2404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2403_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_27_gram2404_run0 : Option (Grid 12) := box27686_27_gram2404_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2404_run0_eq : (box27686_27_gram2403_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_27_gram2404_run0 := by decide +kernel

private theorem box27686_27_gram2404_run : box27686_27_gram2403_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_27_gram2404_run0 :=
  box27686_27_gram2404_run0_eq

def box27686_27_gram2404 : Tree 12 := .close 2 0xa1757531
private theorem box27686_27_gram2404_checked : box27686_27_gram2404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2403_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2404_run (by decide +kernel)

private def box27686_27_gram2405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2403_right.bind (run row27686Orientation.signs 32 0xa283a273a382826182a086b996b898b696756175807398438621762187a084a082a086b996756175807398439571762187a084a06175849381938073954391436152763295715431403198a0a9409740213043a787a380a3a273765391436352a3514351a0515031403132705273637254715371435170513270765375a154a1a4716371437170517031))).map Grid.toRows)
private def box27686_27_gram2405_run0 : Option (Grid 12) := box27686_27_gram2405_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2405_run0_eq : (box27686_27_gram2403_right.bind (run row27686Orientation.signs 32 0xa283a273a382826182a086b996b898b696756175807398438621762187a084a082a086b996756175807398439571762187a084a06175849381938073954391436152763295715431403198a0a9409740213043a787a380a3a273765391436352a3514351a0515031403132705273637254715371435170513270765375a154a1a4716371437170517031)) = box27686_27_gram2405_run0 := by decide +kernel

private def box27686_27_gram2405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2405_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826182a086b996b898b696756175807398438621762187a084a082a086b996756175807398439571762187a084a061758493819380739543914361527632957154314031))).map Grid.toRows)
private def box27686_27_gram2405_run32 : Option (Grid 12) := box27686_27_gram2405_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2405_run32_eq : (box27686_27_gram2405_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826182a086b996b898b696756175807398438621762187a084a082a086b996756175807398439571762187a084a061758493819380739543914361527632957154314031)) = box27686_27_gram2405_run32 := by decide +kernel

private def box27686_27_gram2405_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2405_run32.bind (run row27686Orientation.signs 5 0xa283a273a382826182a0))).map Grid.toRows)
private def box27686_27_gram2405_run64 : Option (Grid 12) := box27686_27_gram2405_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2405_run64_eq : (box27686_27_gram2405_run32.bind (run row27686Orientation.signs 5 0xa283a273a382826182a0)) = box27686_27_gram2405_run64 := by decide +kernel

private theorem box27686_27_gram2405_run : box27686_27_gram2403_right.bind (run row27686Orientation.signs 69 0xa283a273a382826182a086b996b898b696756175807398438621762187a084a082a086b996756175807398439571762187a084a06175849381938073954391436152763295715431403198a0a9409740213043a787a380a3a273765391436352a3514351a0515031403132705273637254715371435170513270765375a154a1a4716371437170517031) = box27686_27_gram2405_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0xa283a273a382826182a086b996b898b696756175807398438621762187a084a082a086b996756175807398439571762187a084a06175849381938073954391436152763295715431403198a0a9409740213043a787a380a3a273765391436352a3514351a0515031403132705273637254715371435170513270765375a154a1a4716371437170517031 box27686_27_gram2405_run0_eq (run_from_eq row27686Orientation.signs 32 5 0xa283a273a382826182a086b996b898b696756175807398438621762187a084a082a086b996756175807398439571762187a084a061758493819380739543914361527632957154314031 box27686_27_gram2405_run32_eq (box27686_27_gram2405_run64_eq))

def box27686_27_gram2405 : Tree 12 := .close 69 0xa283a273a382826182a086b996b898b696756175807398438621762187a084a082a086b996756175807398439571762187a084a06175849381938073954391436152763295715431403198a0a9409740213043a787a380a3a273765391436352a3514351a0515031403132705273637254715371435170513270765375a154a1a4716371437170517031
private theorem box27686_27_gram2405_checked : box27686_27_gram2405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2403_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2405_run (by decide +kernel)

def box27686_27_gram2403 : Tree 12 := .split 5 0x637250315073537175a1 1 7 (-84162388267941) box27686_27_gram2404 box27686_27_gram2405
private theorem box27686_27_gram2403_checked : box27686_27_gram2403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2397_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2403_run box27686_27_gram2403_left_eq box27686_27_gram2403_right_eq box27686_27_gram2404_checked box27686_27_gram2405_checked

def box27686_27_gram2397 : Tree 12 := .split 5 0x32102130327197317531 1 10 (129890654105473) box27686_27_gram2398 box27686_27_gram2403
private theorem box27686_27_gram2397_checked : box27686_27_gram2397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2383_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2397_run box27686_27_gram2397_left_eq box27686_27_gram2397_right_eq box27686_27_gram2398_checked box27686_27_gram2403_checked

def box27686_27_gram2383 : Tree 12 := .split 3 0x4351547175a1 3 7 (79414942789378) box27686_27_gram2384 box27686_27_gram2397
private theorem box27686_27_gram2383_checked : box27686_27_gram2383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2381_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2383_run box27686_27_gram2383_left_eq box27686_27_gram2383_right_eq box27686_27_gram2384_checked box27686_27_gram2397_checked

def box27686_27_gram2381 : Tree 12 := .split 0 0x0 1 7 (-95348848973888) box27686_27_gram2382 box27686_27_gram2383
theorem box27686_27_gram2381_checked : box27686_27_gram2381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2380_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2381_run box27686_27_gram2381_left_eq box27686_27_gram2381_right_eq box27686_27_gram2382_checked box27686_27_gram2383_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

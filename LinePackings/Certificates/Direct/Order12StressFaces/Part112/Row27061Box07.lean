module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27061_7_start : Option (Grid 12) := box27061_7_startRows.map Grid.ofRows
private theorem box27061_7_start_eq : (some (angleStart row27061Pattern row27061Cuts (206373934487043, 206743370393976))) = box27061_7_start := by decide +kernel

private def box27061_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_start.bind (run row27061Orientation.signs 16 0xa89797a8b061a0416031924061a48694a194a96465a3a653a043904384919041))).map Grid.toRows)
private def box27061_7_gram0_run0 : Option (Grid 12) := box27061_7_gram0_run0Rows.map Grid.ofRows
private theorem box27061_7_gram0_run0_eq : (box27061_7_start.bind (run row27061Orientation.signs 16 0xa89797a8b061a0416031924061a48694a194a96465a3a653a043904384919041)) = box27061_7_gram0_run0 := by decide +kernel

private theorem box27061_7_gram0_run : box27061_7_start.bind (run row27061Orientation.signs 16 0xa89797a8b061a0416031924061a48694a194a96465a3a653a043904384919041) = box27061_7_gram0_run0 :=
  box27061_7_gram0_run0_eq

private def box27061_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_7_gram0_run0 0 0 4 11 (-110972657600602) false).map Grid.toRows)
private def box27061_7_gram0_left : Option (Grid 12) := box27061_7_gram0_leftRows.map Grid.ofRows
private theorem box27061_7_gram0_left_eq : splitChild? row27061Orientation.signs box27061_7_gram0_run0 0 0 4 11 (-110972657600602) false = box27061_7_gram0_left := by decide +kernel

private def box27061_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_7_gram0_run0 0 0 4 11 (-110972657600602) true).map Grid.toRows)
private def box27061_7_gram0_right : Option (Grid 12) := box27061_7_gram0_rightRows.map Grid.ofRows
private theorem box27061_7_gram0_right_eq : splitChild? row27061Orientation.signs box27061_7_gram0_run0 0 0 4 11 (-110972657600602) true = box27061_7_gram0_right := by decide +kernel

private def box27061_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64))).map Grid.toRows)
private def box27061_7_gram1_run0 : Option (Grid 12) := box27061_7_gram1_run0Rows.map Grid.ofRows
private theorem box27061_7_gram1_run0_eq : (box27061_7_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64)) = box27061_7_gram1_run0 := by decide +kernel

private theorem box27061_7_gram1_run : box27061_7_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64) = box27061_7_gram1_run0 :=
  box27061_7_gram1_run0_eq

def box27061_7_gram1 : Tree 12 := .close 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64
private theorem box27061_7_gram1_checked : box27061_7_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_7_gram1_run (by decide +kernel)

private def box27061_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram0_right.bind (run row27061Orientation.signs 1 0xb364))).map Grid.toRows)
private def box27061_7_gram2_run0 : Option (Grid 12) := box27061_7_gram2_run0Rows.map Grid.ofRows
private theorem box27061_7_gram2_run0_eq : (box27061_7_gram0_right.bind (run row27061Orientation.signs 1 0xb364)) = box27061_7_gram2_run0 := by decide +kernel

private theorem box27061_7_gram2_run : box27061_7_gram0_right.bind (run row27061Orientation.signs 1 0xb364) = box27061_7_gram2_run0 :=
  box27061_7_gram2_run0_eq

private def box27061_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_7_gram2_run0 0 0 1 11 (76629689916596) false).map Grid.toRows)
private def box27061_7_gram2_left : Option (Grid 12) := box27061_7_gram2_leftRows.map Grid.ofRows
private theorem box27061_7_gram2_left_eq : splitChild? row27061Orientation.signs box27061_7_gram2_run0 0 0 1 11 (76629689916596) false = box27061_7_gram2_left := by decide +kernel

private def box27061_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_7_gram2_run0 0 0 1 11 (76629689916596) true).map Grid.toRows)
private def box27061_7_gram2_right : Option (Grid 12) := box27061_7_gram2_rightRows.map Grid.ofRows
private theorem box27061_7_gram2_right_eq : splitChild? row27061Orientation.signs box27061_7_gram2_run0 0 0 1 11 (76629689916596) true = box27061_7_gram2_right := by decide +kernel

private def box27061_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram2_left.bind (run row27061Orientation.signs 5 0xb84384b1b891b361b351))).map Grid.toRows)
private def box27061_7_gram3_run0 : Option (Grid 12) := box27061_7_gram3_run0Rows.map Grid.ofRows
private theorem box27061_7_gram3_run0_eq : (box27061_7_gram2_left.bind (run row27061Orientation.signs 5 0xb84384b1b891b361b351)) = box27061_7_gram3_run0 := by decide +kernel

private theorem box27061_7_gram3_run : box27061_7_gram2_left.bind (run row27061Orientation.signs 5 0xb84384b1b891b361b351) = box27061_7_gram3_run0 :=
  box27061_7_gram3_run0_eq

def box27061_7_gram3 : Tree 12 := .close 5 0xb84384b1b891b361b351
private theorem box27061_7_gram3_checked : box27061_7_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_7_gram3_run (by decide +kernel)

private def box27061_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram2_right.bind (run row27061Orientation.signs 1 0xb261))).map Grid.toRows)
private def box27061_7_gram4_run0 : Option (Grid 12) := box27061_7_gram4_run0Rows.map Grid.ofRows
private theorem box27061_7_gram4_run0_eq : (box27061_7_gram2_right.bind (run row27061Orientation.signs 1 0xb261)) = box27061_7_gram4_run0 := by decide +kernel

private theorem box27061_7_gram4_run : box27061_7_gram2_right.bind (run row27061Orientation.signs 1 0xb261) = box27061_7_gram4_run0 :=
  box27061_7_gram4_run0_eq

private def box27061_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_7_gram4_run0 0 0 4 11 (-66059629536691) false).map Grid.toRows)
private def box27061_7_gram4_left : Option (Grid 12) := box27061_7_gram4_leftRows.map Grid.ofRows
private theorem box27061_7_gram4_left_eq : splitChild? row27061Orientation.signs box27061_7_gram4_run0 0 0 4 11 (-66059629536691) false = box27061_7_gram4_left := by decide +kernel

private def box27061_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_7_gram4_run0 0 0 4 11 (-66059629536691) true).map Grid.toRows)
private def box27061_7_gram4_right : Option (Grid 12) := box27061_7_gram4_rightRows.map Grid.ofRows
private theorem box27061_7_gram4_right_eq : splitChild? row27061Orientation.signs box27061_7_gram4_run0 0 0 4 11 (-66059629536691) true = box27061_7_gram4_right := by decide +kernel

private def box27061_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram4_left.bind (run row27061Orientation.signs 5 0xb16565b396b4b3a4b394))).map Grid.toRows)
private def box27061_7_gram5_run0 : Option (Grid 12) := box27061_7_gram5_run0Rows.map Grid.ofRows
private theorem box27061_7_gram5_run0_eq : (box27061_7_gram4_left.bind (run row27061Orientation.signs 5 0xb16565b396b4b3a4b394)) = box27061_7_gram5_run0 := by decide +kernel

private theorem box27061_7_gram5_run : box27061_7_gram4_left.bind (run row27061Orientation.signs 5 0xb16565b396b4b3a4b394) = box27061_7_gram5_run0 :=
  box27061_7_gram5_run0_eq

private def box27061_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_7_gram5_run0 0 0 1 11 (103981584904711) false).map Grid.toRows)
private def box27061_7_gram5_left : Option (Grid 12) := box27061_7_gram5_leftRows.map Grid.ofRows
private theorem box27061_7_gram5_left_eq : splitChild? row27061Orientation.signs box27061_7_gram5_run0 0 0 1 11 (103981584904711) false = box27061_7_gram5_left := by decide +kernel

private def box27061_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_7_gram5_run0 0 0 1 11 (103981584904711) true).map Grid.toRows)
private def box27061_7_gram5_right : Option (Grid 12) := box27061_7_gram5_rightRows.map Grid.ofRows
private theorem box27061_7_gram5_right_eq : splitChild? row27061Orientation.signs box27061_7_gram5_run0 0 0 1 11 (103981584904711) true = box27061_7_gram5_right := by decide +kernel

private def box27061_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram5_left.bind (run row27061Orientation.signs 32 0x219882a7a28792b6a8b3b891b29182919281b2619261a2902190b8a9b3a9a89790a4a964ba5396b182919281b36192612160612097a882a7a653a8916031a29092b690a46394a194a094a96496b1))).map Grid.toRows)
private def box27061_7_gram6_run0 : Option (Grid 12) := box27061_7_gram6_run0Rows.map Grid.ofRows
private theorem box27061_7_gram6_run0_eq : (box27061_7_gram5_left.bind (run row27061Orientation.signs 32 0x219882a7a28792b6a8b3b891b29182919281b2619261a2902190b8a9b3a9a89790a4a964ba5396b182919281b36192612160612097a882a7a653a8916031a29092b690a46394a194a094a96496b1)) = box27061_7_gram6_run0 := by decide +kernel

private def box27061_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram6_run0.bind (run row27061Orientation.signs 7 0x219882a7a28792b6a8b3b891b291))).map Grid.toRows)
private def box27061_7_gram6_run32 : Option (Grid 12) := box27061_7_gram6_run32Rows.map Grid.ofRows
private theorem box27061_7_gram6_run32_eq : (box27061_7_gram6_run0.bind (run row27061Orientation.signs 7 0x219882a7a28792b6a8b3b891b291)) = box27061_7_gram6_run32 := by decide +kernel

private theorem box27061_7_gram6_run : box27061_7_gram5_left.bind (run row27061Orientation.signs 39 0x219882a7a28792b6a8b3b891b29182919281b2619261a2902190b8a9b3a9a89790a4a964ba5396b182919281b36192612160612097a882a7a653a8916031a29092b690a46394a194a094a96496b1) = box27061_7_gram6_run32 :=
  run_from_eq row27061Orientation.signs 32 7 0x219882a7a28792b6a8b3b891b29182919281b2619261a2902190b8a9b3a9a89790a4a964ba5396b182919281b36192612160612097a882a7a653a8916031a29092b690a46394a194a094a96496b1 box27061_7_gram6_run0_eq (box27061_7_gram6_run32_eq)

def box27061_7_gram6 : Tree 12 := .close 39 0x219882a7a28792b6a8b3b891b29182919281b2619261a2902190b8a9b3a9a89790a4a964ba5396b182919281b36192612160612097a882a7a653a8916031a29092b690a46394a194a094a96496b1
private theorem box27061_7_gram6_checked : box27061_7_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box27061_7_gram6_run (by decide +kernel)

private def box27061_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram5_right.bind (run row27061Orientation.signs 32 0x82a7a8919281a290b8a982a790a4a194a964a65392815361a29082a765b1a8919281a29082a7b16590a4a194a094a964a65365b192815361a29082a7b165a8919281a29082a7a964a65365b192815361a29082a79281a29082a7b165a8919281a29082a790a4a194a094a964a65365b1a89192815361a29082a7b16590a4a194a094a964a65365b1536192618261a2902160b16590a465b1a8918691a041603192b6a1b561b5b261))).map Grid.toRows)
private def box27061_7_gram7_run0 : Option (Grid 12) := box27061_7_gram7_run0Rows.map Grid.ofRows
private theorem box27061_7_gram7_run0_eq : (box27061_7_gram5_right.bind (run row27061Orientation.signs 32 0x82a7a8919281a290b8a982a790a4a194a964a65392815361a29082a765b1a8919281a29082a7b16590a4a194a094a964a65365b192815361a29082a7b165a8919281a29082a7a964a65365b192815361a29082a79281a29082a7b165a8919281a29082a790a4a194a094a964a65365b1a89192815361a29082a7b16590a4a194a094a964a65365b1536192618261a2902160b16590a465b1a8918691a041603192b6a1b561b5b261)) = box27061_7_gram7_run0 := by decide +kernel

private def box27061_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram7_run0.bind (run row27061Orientation.signs 32 0x82a7a8919281a290b8a982a790a4a194a964a65392815361a29082a765b1a8919281a29082a7b16590a4a194a094a964a65365b192815361a29082a7b165a8919281a29082a7a964a65365b192815361a29082a79281a29082a7b165a8919281a29082a790a4a194))).map Grid.toRows)
private def box27061_7_gram7_run32 : Option (Grid 12) := box27061_7_gram7_run32Rows.map Grid.ofRows
private theorem box27061_7_gram7_run32_eq : (box27061_7_gram7_run0.bind (run row27061Orientation.signs 32 0x82a7a8919281a290b8a982a790a4a194a964a65392815361a29082a765b1a8919281a29082a7b16590a4a194a094a964a65365b192815361a29082a7b165a8919281a29082a7a964a65365b192815361a29082a79281a29082a7b165a8919281a29082a790a4a194)) = box27061_7_gram7_run32 := by decide +kernel

private def box27061_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram7_run32.bind (run row27061Orientation.signs 20 0x82a7a8919281a290b8a982a790a4a194a964a65392815361a29082a765b1a8919281a29082a7b165))).map Grid.toRows)
private def box27061_7_gram7_run64 : Option (Grid 12) := box27061_7_gram7_run64Rows.map Grid.ofRows
private theorem box27061_7_gram7_run64_eq : (box27061_7_gram7_run32.bind (run row27061Orientation.signs 20 0x82a7a8919281a290b8a982a790a4a194a964a65392815361a29082a765b1a8919281a29082a7b165)) = box27061_7_gram7_run64 := by decide +kernel

private theorem box27061_7_gram7_run : box27061_7_gram5_right.bind (run row27061Orientation.signs 84 0x82a7a8919281a290b8a982a790a4a194a964a65392815361a29082a765b1a8919281a29082a7b16590a4a194a094a964a65365b192815361a29082a7b165a8919281a29082a7a964a65365b192815361a29082a79281a29082a7b165a8919281a29082a790a4a194a094a964a65365b1a89192815361a29082a7b16590a4a194a094a964a65365b1536192618261a2902160b16590a465b1a8918691a041603192b6a1b561b5b261) = box27061_7_gram7_run64 :=
  run_from_eq row27061Orientation.signs 32 52 0x82a7a8919281a290b8a982a790a4a194a964a65392815361a29082a765b1a8919281a29082a7b16590a4a194a094a964a65365b192815361a29082a7b165a8919281a29082a7a964a65365b192815361a29082a79281a29082a7b165a8919281a29082a790a4a194a094a964a65365b1a89192815361a29082a7b16590a4a194a094a964a65365b1536192618261a2902160b16590a465b1a8918691a041603192b6a1b561b5b261 box27061_7_gram7_run0_eq (run_from_eq row27061Orientation.signs 32 20 0x82a7a8919281a290b8a982a790a4a194a964a65392815361a29082a765b1a8919281a29082a7b16590a4a194a094a964a65365b192815361a29082a7b165a8919281a29082a7a964a65365b192815361a29082a79281a29082a7b165a8919281a29082a790a4a194 box27061_7_gram7_run32_eq (box27061_7_gram7_run64_eq))

private def box27061_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_7_gram7_run64 0 0 4 11 (-88516143568647) false).map Grid.toRows)
private def box27061_7_gram7_left : Option (Grid 12) := box27061_7_gram7_leftRows.map Grid.ofRows
private theorem box27061_7_gram7_left_eq : splitChild? row27061Orientation.signs box27061_7_gram7_run64 0 0 4 11 (-88516143568647) false = box27061_7_gram7_left := by decide +kernel

private def box27061_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_7_gram7_run64 0 0 4 11 (-88516143568647) true).map Grid.toRows)
private def box27061_7_gram7_right : Option (Grid 12) := box27061_7_gram7_rightRows.map Grid.ofRows
private theorem box27061_7_gram7_right_eq : splitChild? row27061Orientation.signs box27061_7_gram7_run64 0 0 4 11 (-88516143568647) true = box27061_7_gram7_right := by decide +kernel

private def box27061_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram7_left.bind (run row27061Orientation.signs 14 0xa287a8638691829192618621a2902140213092b642b632b696b4b3a4))).map Grid.toRows)
private def box27061_7_gram8_run0 : Option (Grid 12) := box27061_7_gram8_run0Rows.map Grid.ofRows
private theorem box27061_7_gram8_run0_eq : (box27061_7_gram7_left.bind (run row27061Orientation.signs 14 0xa287a8638691829192618621a2902140213092b642b632b696b4b3a4)) = box27061_7_gram8_run0 := by decide +kernel

private theorem box27061_7_gram8_run : box27061_7_gram7_left.bind (run row27061Orientation.signs 14 0xa287a8638691829192618621a2902140213092b642b632b696b4b3a4) = box27061_7_gram8_run0 :=
  box27061_7_gram8_run0_eq

def box27061_7_gram8 : Tree 12 := .close 14 0xa287a8638691829192618621a2902140213092b642b632b696b4b3a4
private theorem box27061_7_gram8_checked : box27061_7_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box27061_7_gram8_run (by decide +kernel)

private def box27061_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram7_right.bind (run row27061Orientation.signs 32 0x60a2a682a0826082a8728062a8918691968182618621a2902130321082a7a28781638043a092a89186919281846192618261326180418621a290219082a7a28790a4a194a094a964a86381638691928182618621a290219086b982a792b6a6b496b4a3b4b3949281a290))).map Grid.toRows)
private def box27061_7_gram9_run0 : Option (Grid 12) := box27061_7_gram9_run0Rows.map Grid.ofRows
private theorem box27061_7_gram9_run0_eq : (box27061_7_gram7_right.bind (run row27061Orientation.signs 32 0x60a2a682a0826082a8728062a8918691968182618621a2902130321082a7a28781638043a092a89186919281846192618261326180418621a290219082a7a28790a4a194a094a964a86381638691928182618621a290219086b982a792b6a6b496b4a3b4b3949281a290)) = box27061_7_gram9_run0 := by decide +kernel

private def box27061_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram9_run0.bind (run row27061Orientation.signs 21 0x60a2a682a0826082a8728062a8918691968182618621a2902130321082a7a28781638043a092a8918691))).map Grid.toRows)
private def box27061_7_gram9_run32 : Option (Grid 12) := box27061_7_gram9_run32Rows.map Grid.ofRows
private theorem box27061_7_gram9_run32_eq : (box27061_7_gram9_run0.bind (run row27061Orientation.signs 21 0x60a2a682a0826082a8728062a8918691968182618621a2902130321082a7a28781638043a092a8918691)) = box27061_7_gram9_run32 := by decide +kernel

private theorem box27061_7_gram9_run : box27061_7_gram7_right.bind (run row27061Orientation.signs 53 0x60a2a682a0826082a8728062a8918691968182618621a2902130321082a7a28781638043a092a89186919281846192618261326180418621a290219082a7a28790a4a194a094a964a86381638691928182618621a290219086b982a792b6a6b496b4a3b4b3949281a290) = box27061_7_gram9_run32 :=
  run_from_eq row27061Orientation.signs 32 21 0x60a2a682a0826082a8728062a8918691968182618621a2902130321082a7a28781638043a092a89186919281846192618261326180418621a290219082a7a28790a4a194a094a964a86381638691928182618621a290219086b982a792b6a6b496b4a3b4b3949281a290 box27061_7_gram9_run0_eq (box27061_7_gram9_run32_eq)

def box27061_7_gram9 : Tree 12 := .close 53 0x60a2a682a0826082a8728062a8918691968182618621a2902130321082a7a28781638043a092a89186919281846192618261326180418621a290219082a7a28790a4a194a094a964a86381638691928182618621a290219086b982a792b6a6b496b4a3b4b3949281a290
private theorem box27061_7_gram9_checked : box27061_7_gram9.checkToFrom row27061Orientation.signs (fun _ => false) box27061_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box27061_7_gram9_run (by decide +kernel)

def box27061_7_gram7 : Tree 12 := .split 84 0x82a7a8919281a290b8a982a790a4a194a964a65392815361a29082a765b1a8919281a29082a7b16590a4a194a094a964a65365b192815361a29082a7b165a8919281a29082a7a964a65365b192815361a29082a79281a29082a7b165a8919281a29082a790a4a194a094a964a65365b1a89192815361a29082a7b16590a4a194a094a964a65365b1536192618261a2902160b16590a465b1a8918691a041603192b6a1b561b5b261 4 11 (-88516143568647) box27061_7_gram8 box27061_7_gram9
private theorem box27061_7_gram7_checked : box27061_7_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box27061_7_gram7_run box27061_7_gram7_left_eq box27061_7_gram7_right_eq box27061_7_gram8_checked box27061_7_gram9_checked

def box27061_7_gram5 : Tree 12 := .split 5 0xb16565b396b4b3a4b394 1 11 (103981584904711) box27061_7_gram6 box27061_7_gram7
private theorem box27061_7_gram5_checked : box27061_7_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_7_gram5_run box27061_7_gram5_left_eq box27061_7_gram5_right_eq box27061_7_gram6_checked box27061_7_gram7_checked

private def box27061_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_7_gram4_right.bind (run row27061Orientation.signs 4 0x94b696b4b49696b4))).map Grid.toRows)
private def box27061_7_gram10_run0 : Option (Grid 12) := box27061_7_gram10_run0Rows.map Grid.ofRows
private theorem box27061_7_gram10_run0_eq : (box27061_7_gram4_right.bind (run row27061Orientation.signs 4 0x94b696b4b49696b4)) = box27061_7_gram10_run0 := by decide +kernel

private theorem box27061_7_gram10_run : box27061_7_gram4_right.bind (run row27061Orientation.signs 4 0x94b696b4b49696b4) = box27061_7_gram10_run0 :=
  box27061_7_gram10_run0_eq

def box27061_7_gram10 : Tree 12 := .close 4 0x94b696b4b49696b4
private theorem box27061_7_gram10_checked : box27061_7_gram10.checkToFrom row27061Orientation.signs (fun _ => false) box27061_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_7_gram10_run (by decide +kernel)

def box27061_7_gram4 : Tree 12 := .split 1 0xb261 4 11 (-66059629536691) box27061_7_gram5 box27061_7_gram10
private theorem box27061_7_gram4_checked : box27061_7_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_7_gram4_run box27061_7_gram4_left_eq box27061_7_gram4_right_eq box27061_7_gram5_checked box27061_7_gram10_checked

def box27061_7_gram2 : Tree 12 := .split 1 0xb364 1 11 (76629689916596) box27061_7_gram3 box27061_7_gram4
private theorem box27061_7_gram2_checked : box27061_7_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_7_gram2_run box27061_7_gram2_left_eq box27061_7_gram2_right_eq box27061_7_gram3_checked box27061_7_gram4_checked

def box27061_7_gram0 : Tree 12 := .split 16 0xa89797a8b061a0416031924061a48694a194a96465a3a653a043904384919041 4 11 (-110972657600602) box27061_7_gram1 box27061_7_gram2
private theorem box27061_7_gram0_checked : box27061_7_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_7_start = true :=
  Tree.checkToFrom_split_eq box27061_7_gram0_run box27061_7_gram0_left_eq box27061_7_gram0_right_eq box27061_7_gram1_checked box27061_7_gram2_checked

def box27061_7 : CoherenceTree 12 := .box box27061_7_gram0

theorem box27061_7_checked : box27061_7.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27061_7_gram0)
    box27061_7_start_eq box27061_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

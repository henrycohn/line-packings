module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_29_gram681_run : box30328_29_gram663_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram663_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram663_right

private def box30328_29_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram663_right 0 0 5 7 (-92350290901830) false).map Grid.toRows)
private def box30328_29_gram681_left : Option (Grid 12) := box30328_29_gram681_leftRows.map Grid.ofRows
private theorem box30328_29_gram681_left_eq : splitChild? row30328Orientation.signs box30328_29_gram663_right 0 0 5 7 (-92350290901830) false = box30328_29_gram681_left := by decide +kernel

private def box30328_29_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram663_right 0 0 5 7 (-92350290901830) true).map Grid.toRows)
private def box30328_29_gram681_right : Option (Grid 12) := box30328_29_gram681_rightRows.map Grid.ofRows
private theorem box30328_29_gram681_right_eq : splitChild? row30328Orientation.signs box30328_29_gram663_right 0 0 5 7 (-92350290901830) true = box30328_29_gram681_right := by decide +kernel

private def box30328_29_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram681_left.bind (run row30328Orientation.signs 4 0xb2a6a6b765b7ba75))).map Grid.toRows)
private def box30328_29_gram682_run0 : Option (Grid 12) := box30328_29_gram682_run0Rows.map Grid.ofRows
private theorem box30328_29_gram682_run0_eq : (box30328_29_gram681_left.bind (run row30328Orientation.signs 4 0xb2a6a6b765b7ba75)) = box30328_29_gram682_run0 := by decide +kernel

private theorem box30328_29_gram682_run : box30328_29_gram681_left.bind (run row30328Orientation.signs 4 0xb2a6a6b765b7ba75) = box30328_29_gram682_run0 :=
  box30328_29_gram682_run0_eq

private def box30328_29_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram682_run0 0 0 0 5 (186829134607672) false).map Grid.toRows)
private def box30328_29_gram682_left : Option (Grid 12) := box30328_29_gram682_leftRows.map Grid.ofRows
private theorem box30328_29_gram682_left_eq : splitChild? row30328Orientation.signs box30328_29_gram682_run0 0 0 0 5 (186829134607672) false = box30328_29_gram682_left := by decide +kernel

private def box30328_29_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram682_run0 0 0 0 5 (186829134607672) true).map Grid.toRows)
private def box30328_29_gram682_right : Option (Grid 12) := box30328_29_gram682_rightRows.map Grid.ofRows
private theorem box30328_29_gram682_right_eq : splitChild? row30328Orientation.signs box30328_29_gram682_run0 0 0 0 5 (186829134607672) true = box30328_29_gram682_right := by decide +kernel

private def box30328_29_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram682_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_29_gram683_run0 : Option (Grid 12) := box30328_29_gram683_run0Rows.map Grid.ofRows
private theorem box30328_29_gram683_run0_eq : (box30328_29_gram682_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_29_gram683_run0 := by decide +kernel

private theorem box30328_29_gram683_run : box30328_29_gram682_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_29_gram683_run0 :=
  box30328_29_gram683_run0_eq

private def box30328_29_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram683_run0 0 0 0 7 (96827986068339) false).map Grid.toRows)
private def box30328_29_gram683_left : Option (Grid 12) := box30328_29_gram683_leftRows.map Grid.ofRows
private theorem box30328_29_gram683_left_eq : splitChild? row30328Orientation.signs box30328_29_gram683_run0 0 0 0 7 (96827986068339) false = box30328_29_gram683_left := by decide +kernel

private def box30328_29_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram683_run0 0 0 0 7 (96827986068339) true).map Grid.toRows)
private def box30328_29_gram683_right : Option (Grid 12) := box30328_29_gram683_rightRows.map Grid.ofRows
private theorem box30328_29_gram683_right_eq : splitChild? row30328Orientation.signs box30328_29_gram683_run0 0 0 0 7 (96827986068339) true = box30328_29_gram683_right := by decide +kernel

private theorem box30328_29_gram684_run : box30328_29_gram683_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram683_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram683_left

private def box30328_29_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram683_left 0 0 5 7 (-110898186303675) false).map Grid.toRows)
private def box30328_29_gram684_left : Option (Grid 12) := box30328_29_gram684_leftRows.map Grid.ofRows
private theorem box30328_29_gram684_left_eq : splitChild? row30328Orientation.signs box30328_29_gram683_left 0 0 5 7 (-110898186303675) false = box30328_29_gram684_left := by decide +kernel

private def box30328_29_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram683_left 0 0 5 7 (-110898186303675) true).map Grid.toRows)
private def box30328_29_gram684_right : Option (Grid 12) := box30328_29_gram684_rightRows.map Grid.ofRows
private theorem box30328_29_gram684_right_eq : splitChild? row30328Orientation.signs box30328_29_gram683_left 0 0 5 7 (-110898186303675) true = box30328_29_gram684_right := by decide +kernel

private def box30328_29_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram684_left.bind (run row30328Orientation.signs 32 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072b0528052a05171b082a072a0637063b8a8b7b0a782b6b3768675b275a17587656572a0726072b052a05171b072a0637063b8b0a7b376b275a175a0726072b052a05171b072a0637063b8b376b1a571a5b275a1756072b052b071a05171b072a06370a1b7a0b7b2a6b1a571a56372b052b071a051a6b072a03270a1b7b2a6b1a571a5a051a6b07210a1b7a0b7b1a571a5807363a2b052a05171206120a1b7b2a6a2b572b5b1a571a58675a15260527120a6b765b7b3a7b2a6a2b572b5ba758765))).map Grid.toRows)
private def box30328_29_gram685_run0 : Option (Grid 12) := box30328_29_gram685_run0Rows.map Grid.ofRows
private theorem box30328_29_gram685_run0_eq : (box30328_29_gram684_left.bind (run row30328Orientation.signs 32 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072b0528052a05171b082a072a0637063b8a8b7b0a782b6b3768675b275a17587656572a0726072b052a05171b072a0637063b8b0a7b376b275a175a0726072b052a05171b072a0637063b8b376b1a571a5b275a1756072b052b071a05171b072a06370a1b7a0b7b2a6b1a571a56372b052b071a051a6b072a03270a1b7b2a6b1a571a5a051a6b07210a1b7a0b7b1a571a5807363a2b052a05171206120a1b7b2a6a2b572b5b1a571a58675a15260527120a6b765b7b3a7b2a6a2b572b5ba758765)) = box30328_29_gram685_run0 := by decide +kernel

private def box30328_29_gram685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram685_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072b0528052a05171b082a072a0637063b8a8b7b0a782b6b3768675b275a17587656572a0726072b052a05171b072a0637063b8b0a7b376b275a175a0726072b052a05171b072a0637063b8b376b1a571a5b275a1756072b052b071a05171b072a06370a1b7a0b7b2a6b1a571a56372b052b071a051a6b072a03270a1b7b2a6b1a5))).map Grid.toRows)
private def box30328_29_gram685_run32 : Option (Grid 12) := box30328_29_gram685_run32Rows.map Grid.ofRows
private theorem box30328_29_gram685_run32_eq : (box30328_29_gram685_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072b0528052a05171b082a072a0637063b8a8b7b0a782b6b3768675b275a17587656572a0726072b052a05171b072a0637063b8b0a7b376b275a175a0726072b052a05171b072a0637063b8b376b1a571a5b275a1756072b052b071a05171b072a06370a1b7a0b7b2a6b1a571a56372b052b071a051a6b072a03270a1b7b2a6b1a5)) = box30328_29_gram685_run32 := by decide +kernel

private def box30328_29_gram685_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram685_run32.bind (run row30328Orientation.signs 32 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072b0528052a05171b082a072a0637063b8a8b7b0a782b6b3768675b275a17587656572a0726072b052a05171b072a0637063b8b0a7b376b275a175a0726072b052))).map Grid.toRows)
private def box30328_29_gram685_run64 : Option (Grid 12) := box30328_29_gram685_run64Rows.map Grid.ofRows
private theorem box30328_29_gram685_run64_eq : (box30328_29_gram685_run32.bind (run row30328Orientation.signs 32 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072b0528052a05171b082a072a0637063b8a8b7b0a782b6b3768675b275a17587656572a0726072b052a05171b072a0637063b8b0a7b376b275a175a0726072b052)) = box30328_29_gram685_run64 := by decide +kernel

private def box30328_29_gram685_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram685_run64.bind (run row30328Orientation.signs 32 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072))).map Grid.toRows)
private def box30328_29_gram685_run96 : Option (Grid 12) := box30328_29_gram685_run96Rows.map Grid.ofRows
private theorem box30328_29_gram685_run96_eq : (box30328_29_gram685_run64.bind (run row30328Orientation.signs 32 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072)) = box30328_29_gram685_run96 := by decide +kernel

private def box30328_29_gram685_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram685_run96.bind (run row30328Orientation.signs 32 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a0))).map Grid.toRows)
private def box30328_29_gram685_run128 : Option (Grid 12) := box30328_29_gram685_run128Rows.map Grid.ofRows
private theorem box30328_29_gram685_run128_eq : (box30328_29_gram685_run96.bind (run row30328Orientation.signs 32 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a0)) = box30328_29_gram685_run128 := by decide +kernel

private def box30328_29_gram685_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram685_run128.bind (run row30328Orientation.signs 12 0x63b8a8b7b0a76587b38782b692a672858675a17587658073))).map Grid.toRows)
private def box30328_29_gram685_run160 : Option (Grid 12) := box30328_29_gram685_run160Rows.map Grid.ofRows
private theorem box30328_29_gram685_run160_eq : (box30328_29_gram685_run128.bind (run row30328Orientation.signs 12 0x63b8a8b7b0a76587b38782b692a672858675a17587658073)) = box30328_29_gram685_run160 := by decide +kernel

private theorem box30328_29_gram685_run : box30328_29_gram684_left.bind (run row30328Orientation.signs 172 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072b0528052a05171b082a072a0637063b8a8b7b0a782b6b3768675b275a17587656572a0726072b052a05171b072a0637063b8b0a7b376b275a175a0726072b052a05171b072a0637063b8b376b1a571a5b275a1756072b052b071a05171b072a06370a1b7a0b7b2a6b1a571a56372b052b071a051a6b072a03270a1b7b2a6b1a571a5a051a6b07210a1b7a0b7b1a571a5807363a2b052a05171206120a1b7b2a6a2b572b5b1a571a58675a15260527120a6b765b7b3a7b2a6a2b572b5ba758765) = box30328_29_gram685_run160 :=
  run_from_eq row30328Orientation.signs 32 140 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072b0528052a05171b082a072a0637063b8a8b7b0a782b6b3768675b275a17587656572a0726072b052a05171b072a0637063b8b0a7b376b275a175a0726072b052a05171b072a0637063b8b376b1a571a5b275a1756072b052b071a05171b072a06370a1b7a0b7b2a6b1a571a56372b052b071a051a6b072a03270a1b7b2a6b1a571a5a051a6b07210a1b7a0b7b1a571a5807363a2b052a05171206120a1b7b2a6a2b572b5b1a571a58675a15260527120a6b765b7b3a7b2a6a2b572b5ba758765 box30328_29_gram685_run0_eq (run_from_eq row30328Orientation.signs 32 108 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072b0528052a05171b082a072a0637063b8a8b7b0a782b6b3768675b275a17587656572a0726072b052a05171b072a0637063b8b0a7b376b275a175a0726072b052a05171b072a0637063b8b376b1a571a5b275a1756072b052b071a05171b072a06370a1b7a0b7b2a6b1a571a56372b052b071a051a6b072a03270a1b7b2a6b1a5 box30328_29_gram685_run32_eq (run_from_eq row30328Orientation.signs 32 76 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072b0528052a05171b082a072a0637063b8a8b7b0a782b6b3768675b275a17587656572a0726072b052a05171b072a0637063b8b0a7b376b275a175a0726072b052 box30328_29_gram685_run64_eq (run_from_eq row30328Orientation.signs 32 44 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072 box30328_29_gram685_run96_eq (run_from_eq row30328Orientation.signs 32 12 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a0 box30328_29_gram685_run128_eq (box30328_29_gram685_run160_eq)))))

private def box30328_29_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram685_run160 0 0 0 5 (175578991040255) false).map Grid.toRows)
private def box30328_29_gram685_left : Option (Grid 12) := box30328_29_gram685_leftRows.map Grid.ofRows
private theorem box30328_29_gram685_left_eq : splitChild? row30328Orientation.signs box30328_29_gram685_run160 0 0 0 5 (175578991040255) false = box30328_29_gram685_left := by decide +kernel

private def box30328_29_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram685_run160 0 0 0 5 (175578991040255) true).map Grid.toRows)
private def box30328_29_gram685_right : Option (Grid 12) := box30328_29_gram685_rightRows.map Grid.ofRows
private theorem box30328_29_gram685_right_eq : splitChild? row30328Orientation.signs box30328_29_gram685_run160 0 0 0 5 (175578991040255) true = box30328_29_gram685_right := by decide +kernel

private def box30328_29_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram685_left.bind (run row30328Orientation.signs 3 0x217072507150))).map Grid.toRows)
private def box30328_29_gram686_run0 : Option (Grid 12) := box30328_29_gram686_run0Rows.map Grid.ofRows
private theorem box30328_29_gram686_run0_eq : (box30328_29_gram685_left.bind (run row30328Orientation.signs 3 0x217072507150)) = box30328_29_gram686_run0 := by decide +kernel

private theorem box30328_29_gram686_run : box30328_29_gram685_left.bind (run row30328Orientation.signs 3 0x217072507150) = box30328_29_gram686_run0 :=
  box30328_29_gram686_run0_eq

def box30328_29_gram686 : Tree 12 := .close 3 0x217072507150
private theorem box30328_29_gram686_checked : box30328_29_gram686.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram685_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram686_run (by decide +kernel)

private def box30328_29_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram685_right.bind (run row30328Orientation.signs 32 0x76527632729132a071607250763061a963b8a3b76587b38792a672858675a17587659184607397a29872657291728172a0726052a051a6b071b082a072a0637021508730))).map Grid.toRows)
private def box30328_29_gram687_run0 : Option (Grid 12) := box30328_29_gram687_run0Rows.map Grid.ofRows
private theorem box30328_29_gram687_run0_eq : (box30328_29_gram685_right.bind (run row30328Orientation.signs 32 0x76527632729132a071607250763061a963b8a3b76587b38792a672858675a17587659184607397a29872657291728172a0726052a051a6b071b082a072a0637021508730)) = box30328_29_gram687_run0 := by decide +kernel

private def box30328_29_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram687_run0.bind (run row30328Orientation.signs 2 0x76527632))).map Grid.toRows)
private def box30328_29_gram687_run32 : Option (Grid 12) := box30328_29_gram687_run32Rows.map Grid.ofRows
private theorem box30328_29_gram687_run32_eq : (box30328_29_gram687_run0.bind (run row30328Orientation.signs 2 0x76527632)) = box30328_29_gram687_run32 := by decide +kernel

private theorem box30328_29_gram687_run : box30328_29_gram685_right.bind (run row30328Orientation.signs 34 0x76527632729132a071607250763061a963b8a3b76587b38792a672858675a17587659184607397a29872657291728172a0726052a051a6b071b082a072a0637021508730) = box30328_29_gram687_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x76527632729132a071607250763061a963b8a3b76587b38792a672858675a17587659184607397a29872657291728172a0726052a051a6b071b082a072a0637021508730 box30328_29_gram687_run0_eq (box30328_29_gram687_run32_eq)

def box30328_29_gram687 : Tree 12 := .close 34 0x76527632729132a071607250763061a963b8a3b76587b38792a672858675a17587659184607397a29872657291728172a0726052a051a6b071b082a072a0637021508730
private theorem box30328_29_gram687_checked : box30328_29_gram687.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram685_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram687_run (by decide +kernel)

def box30328_29_gram685 : Tree 12 := .split 172 0x63b8a8b7b0a76587b38782b692a672858675a1758765807397a26572a07260728752b0528052a051a6b071b082a072a08730a8b7a0b7658782b692a672858675b275a175876580736572b0528052a051a6b071b082a072a08730a8b7a0b782b6b275a1758765867380736572b0528052b071a05171b082a072a06370873063b8a8b7a0b7b0a782b6b376b275a17587658673807365726072b0528052a05171b082a072a0637063b8a8b7b0a782b6b3768675b275a17587656572a0726072b052a05171b072a0637063b8b0a7b376b275a175a0726072b052a05171b072a0637063b8b376b1a571a5b275a1756072b052b071a05171b072a06370a1b7a0b7b2a6b1a571a56372b052b071a051a6b072a03270a1b7b2a6b1a571a5a051a6b07210a1b7a0b7b1a571a5807363a2b052a05171206120a1b7b2a6a2b572b5b1a571a58675a15260527120a6b765b7b3a7b2a6a2b572b5ba758765 0 5 (175578991040255) box30328_29_gram686 box30328_29_gram687
private theorem box30328_29_gram685_checked : box30328_29_gram685.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram684_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram685_run box30328_29_gram685_left_eq box30328_29_gram685_right_eq box30328_29_gram686_checked box30328_29_gram687_checked

private def box30328_29_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram684_right.bind (run row30328Orientation.signs 22 0x763063a8a8b763b7b3a7a8b6a376a6b576a586756075ba65876563726570327065b765a772a6a6b572b5ba75))).map Grid.toRows)
private def box30328_29_gram688_run0 : Option (Grid 12) := box30328_29_gram688_run0Rows.map Grid.ofRows
private theorem box30328_29_gram688_run0_eq : (box30328_29_gram684_right.bind (run row30328Orientation.signs 22 0x763063a8a8b763b7b3a7a8b6a376a6b576a586756075ba65876563726570327065b765a772a6a6b572b5ba75)) = box30328_29_gram688_run0 := by decide +kernel

private theorem box30328_29_gram688_run : box30328_29_gram684_right.bind (run row30328Orientation.signs 22 0x763063a8a8b763b7b3a7a8b6a376a6b576a586756075ba65876563726570327065b765a772a6a6b572b5ba75) = box30328_29_gram688_run0 :=
  box30328_29_gram688_run0_eq

def box30328_29_gram688 : Tree 12 := .close 22 0x763063a8a8b763b7b3a7a8b6a376a6b576a586756075ba65876563726570327065b765a772a6a6b572b5ba75
private theorem box30328_29_gram688_checked : box30328_29_gram688.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram684_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram688_run (by decide +kernel)

def box30328_29_gram684 : Tree 12 := .split 0 0x0 5 7 (-110898186303675) box30328_29_gram685 box30328_29_gram688
private theorem box30328_29_gram684_checked : box30328_29_gram684.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram683_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram684_run box30328_29_gram684_left_eq box30328_29_gram684_right_eq box30328_29_gram685_checked box30328_29_gram688_checked

private def box30328_29_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram683_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_29_gram689_run0 : Option (Grid 12) := box30328_29_gram689_run0Rows.map Grid.ofRows
private theorem box30328_29_gram689_run0_eq : (box30328_29_gram683_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_29_gram689_run0 := by decide +kernel

private theorem box30328_29_gram689_run : box30328_29_gram683_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_29_gram689_run0 :=
  box30328_29_gram689_run0_eq

private def box30328_29_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram689_run0 0 0 5 7 (-110898186303675) false).map Grid.toRows)
private def box30328_29_gram689_left : Option (Grid 12) := box30328_29_gram689_leftRows.map Grid.ofRows
private theorem box30328_29_gram689_left_eq : splitChild? row30328Orientation.signs box30328_29_gram689_run0 0 0 5 7 (-110898186303675) false = box30328_29_gram689_left := by decide +kernel

private def box30328_29_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram689_run0 0 0 5 7 (-110898186303675) true).map Grid.toRows)
private def box30328_29_gram689_right : Option (Grid 12) := box30328_29_gram689_rightRows.map Grid.ofRows
private theorem box30328_29_gram689_right_eq : splitChild? row30328Orientation.signs box30328_29_gram689_run0 0 0 5 7 (-110898186303675) true = box30328_29_gram689_right := by decide +kernel

private def box30328_29_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram689_left.bind (run row30328Orientation.signs 32 0x876087307083867380738052605282a082b6a875867587656370873065206073805263b882b6b376867382a063b8b376807363a2a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a672a6a8b572b5ba7586758765))).map Grid.toRows)
private def box30328_29_gram690_run0 : Option (Grid 12) := box30328_29_gram690_run0Rows.map Grid.ofRows
private theorem box30328_29_gram690_run0_eq : (box30328_29_gram689_left.bind (run row30328Orientation.signs 32 0x876087307083867380738052605282a082b6a875867587656370873065206073805263b882b6b376867382a063b8b376807363a2a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a672a6a8b572b5ba7586758765)) = box30328_29_gram690_run0 := by decide +kernel

private def box30328_29_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram690_run0.bind (run row30328Orientation.signs 13 0x876087307083867380738052605282a082b6a875867587656370))).map Grid.toRows)
private def box30328_29_gram690_run32 : Option (Grid 12) := box30328_29_gram690_run32Rows.map Grid.ofRows
private theorem box30328_29_gram690_run32_eq : (box30328_29_gram690_run0.bind (run row30328Orientation.signs 13 0x876087307083867380738052605282a082b6a875867587656370)) = box30328_29_gram690_run32 := by decide +kernel

private theorem box30328_29_gram690_run : box30328_29_gram689_left.bind (run row30328Orientation.signs 45 0x876087307083867380738052605282a082b6a875867587656370873065206073805263b882b6b376867382a063b8b376807363a2a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a672a6a8b572b5ba7586758765) = box30328_29_gram690_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x876087307083867380738052605282a082b6a875867587656370873065206073805263b882b6b376867382a063b8b376807363a2a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a672a6a8b572b5ba7586758765 box30328_29_gram690_run0_eq (box30328_29_gram690_run32_eq)

def box30328_29_gram690 : Tree 12 := .close 45 0x876087307083867380738052605282a082b6a875867587656370873065206073805263b882b6b376867382a063b8b376807363a2a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a672a6a8b572b5ba7586758765
private theorem box30328_29_gram690_checked : box30328_29_gram690.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram689_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram690_run (by decide +kernel)

private def box30328_29_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram689_right.bind (run row30328Orientation.signs 22 0x8073805282a0a86087608730a8b782b680b6a076a6b5867587658073b052a052605265b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_29_gram691_run0 : Option (Grid 12) := box30328_29_gram691_run0Rows.map Grid.ofRows
private theorem box30328_29_gram691_run0_eq : (box30328_29_gram689_right.bind (run row30328Orientation.signs 22 0x8073805282a0a86087608730a8b782b680b6a076a6b5867587658073b052a052605265b765a7b2a687b5ba75)) = box30328_29_gram691_run0 := by decide +kernel

private theorem box30328_29_gram691_run : box30328_29_gram689_right.bind (run row30328Orientation.signs 22 0x8073805282a0a86087608730a8b782b680b6a076a6b5867587658073b052a052605265b765a7b2a687b5ba75) = box30328_29_gram691_run0 :=
  box30328_29_gram691_run0_eq

def box30328_29_gram691 : Tree 12 := .close 22 0x8073805282a0a86087608730a8b782b680b6a076a6b5867587658073b052a052605265b765a7b2a687b5ba75
private theorem box30328_29_gram691_checked : box30328_29_gram691.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram689_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram691_run (by decide +kernel)

def box30328_29_gram689 : Tree 12 := .split 1 0xa073 5 7 (-110898186303675) box30328_29_gram690 box30328_29_gram691
private theorem box30328_29_gram689_checked : box30328_29_gram689.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram683_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram689_run box30328_29_gram689_left_eq box30328_29_gram689_right_eq box30328_29_gram690_checked box30328_29_gram691_checked

def box30328_29_gram683 : Tree 12 := .split 2 0x60522150 0 7 (96827986068339) box30328_29_gram684 box30328_29_gram689
private theorem box30328_29_gram683_checked : box30328_29_gram683.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram682_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram683_run box30328_29_gram683_left_eq box30328_29_gram683_right_eq box30328_29_gram684_checked box30328_29_gram689_checked

private def box30328_29_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram682_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_29_gram692_run0 : Option (Grid 12) := box30328_29_gram692_run0Rows.map Grid.ofRows
private theorem box30328_29_gram692_run0_eq : (box30328_29_gram682_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_29_gram692_run0 := by decide +kernel

private theorem box30328_29_gram692_run : box30328_29_gram682_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_29_gram692_run0 :=
  box30328_29_gram692_run0_eq

private def box30328_29_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram692_run0 0 0 0 7 (96827986068339) false).map Grid.toRows)
private def box30328_29_gram692_left : Option (Grid 12) := box30328_29_gram692_leftRows.map Grid.ofRows
private theorem box30328_29_gram692_left_eq : splitChild? row30328Orientation.signs box30328_29_gram692_run0 0 0 0 7 (96827986068339) false = box30328_29_gram692_left := by decide +kernel

private def box30328_29_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram692_run0 0 0 0 7 (96827986068339) true).map Grid.toRows)
private def box30328_29_gram692_right : Option (Grid 12) := box30328_29_gram692_rightRows.map Grid.ofRows
private theorem box30328_29_gram692_right_eq : splitChild? row30328Orientation.signs box30328_29_gram692_run0 0 0 0 7 (96827986068339) true = box30328_29_gram692_right := by decide +kernel

private theorem box30328_29_gram693_run : box30328_29_gram692_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram692_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram692_left

private def box30328_29_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram692_left 0 0 5 7 (-110898186303675) false).map Grid.toRows)
private def box30328_29_gram693_left : Option (Grid 12) := box30328_29_gram693_leftRows.map Grid.ofRows
private theorem box30328_29_gram693_left_eq : splitChild? row30328Orientation.signs box30328_29_gram692_left 0 0 5 7 (-110898186303675) false = box30328_29_gram693_left := by decide +kernel

private def box30328_29_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram692_left 0 0 5 7 (-110898186303675) true).map Grid.toRows)
private def box30328_29_gram693_right : Option (Grid 12) := box30328_29_gram693_rightRows.map Grid.ofRows
private theorem box30328_29_gram693_right_eq : splitChild? row30328Orientation.signs box30328_29_gram692_left 0 0 5 7 (-110898186303675) true = box30328_29_gram693_right := by decide +kernel

private def box30328_29_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram693_left.bind (run row30328Orientation.signs 15 0x637272a6a2b572b53270a8b7a6b765b7b3a7b2a672a672b5ba7586758765))).map Grid.toRows)
private def box30328_29_gram694_run0 : Option (Grid 12) := box30328_29_gram694_run0Rows.map Grid.ofRows
private theorem box30328_29_gram694_run0_eq : (box30328_29_gram693_left.bind (run row30328Orientation.signs 15 0x637272a6a2b572b53270a8b7a6b765b7b3a7b2a672a672b5ba7586758765)) = box30328_29_gram694_run0 := by decide +kernel

private theorem box30328_29_gram694_run : box30328_29_gram693_left.bind (run row30328Orientation.signs 15 0x637272a6a2b572b53270a8b7a6b765b7b3a7b2a672a672b5ba7586758765) = box30328_29_gram694_run0 :=
  box30328_29_gram694_run0_eq

private def box30328_29_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram694_run0 0 0 0 5 (198079278175089) false).map Grid.toRows)
private def box30328_29_gram694_left : Option (Grid 12) := box30328_29_gram694_leftRows.map Grid.ofRows
private theorem box30328_29_gram694_left_eq : splitChild? row30328Orientation.signs box30328_29_gram694_run0 0 0 0 5 (198079278175089) false = box30328_29_gram694_left := by decide +kernel

private def box30328_29_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram694_run0 0 0 0 5 (198079278175089) true).map Grid.toRows)
private def box30328_29_gram694_right : Option (Grid 12) := box30328_29_gram694_rightRows.map Grid.ofRows
private theorem box30328_29_gram694_right_eq : splitChild? row30328Orientation.signs box30328_29_gram694_run0 0 0 0 5 (198079278175089) true = box30328_29_gram694_right := by decide +kernel

private def box30328_29_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram694_left.bind (run row30328Orientation.signs 15 0x63b8b37663b8b376637063726072b051a05132707210b1a571a5a1522150))).map Grid.toRows)
private def box30328_29_gram695_run0 : Option (Grid 12) := box30328_29_gram695_run0Rows.map Grid.ofRows
private theorem box30328_29_gram695_run0_eq : (box30328_29_gram694_left.bind (run row30328Orientation.signs 15 0x63b8b37663b8b376637063726072b051a05132707210b1a571a5a1522150)) = box30328_29_gram695_run0 := by decide +kernel

private theorem box30328_29_gram695_run : box30328_29_gram694_left.bind (run row30328Orientation.signs 15 0x63b8b37663b8b376637063726072b051a05132707210b1a571a5a1522150) = box30328_29_gram695_run0 :=
  box30328_29_gram695_run0_eq

private def box30328_29_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram695_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram695_left : Option (Grid 12) := box30328_29_gram695_leftRows.map Grid.ofRows
private theorem box30328_29_gram695_left_eq : splitChild? row30328Orientation.signs box30328_29_gram695_run0 0 0 0 7 (85577842500922) false = box30328_29_gram695_left := by decide +kernel

private def box30328_29_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram695_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram695_right : Option (Grid 12) := box30328_29_gram695_rightRows.map Grid.ofRows
private theorem box30328_29_gram695_right_eq : splitChild? row30328Orientation.signs box30328_29_gram695_run0 0 0 0 7 (85577842500922) true = box30328_29_gram695_right := by decide +kernel

private def box30328_29_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram695_left.bind (run row30328Orientation.signs 32 0x60736052653276305310321063b86587b387867587653170873065207120728580736073317260728752805282a072a0873063b8a8b782b6b3767285867380738052a05182a063703270873063b8a8b782b6b376a175876586736572a0726072805271b082a072a063b882b6b37686738073b052a051637063b8a8b7b3768675b275a17587656572a0726072b071637071207210))).map Grid.toRows)
private def box30328_29_gram696_run0 : Option (Grid 12) := box30328_29_gram696_run0Rows.map Grid.ofRows
private theorem box30328_29_gram696_run0_eq : (box30328_29_gram695_left.bind (run row30328Orientation.signs 32 0x60736052653276305310321063b86587b387867587653170873065207120728580736073317260728752805282a072a0873063b8a8b782b6b3767285867380738052a05182a063703270873063b8a8b782b6b376a175876586736572a0726072805271b082a072a063b882b6b37686738073b052a051637063b8a8b7b3768675b275a17587656572a0726072b071637071207210)) = box30328_29_gram696_run0 := by decide +kernel

private def box30328_29_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram696_run0.bind (run row30328Orientation.signs 32 0x60736052653276305310321063b86587b387867587653170873065207120728580736073317260728752805282a072a0873063b8a8b782b6b3767285867380738052a05182a063703270873063b8a8b782b6b376))).map Grid.toRows)
private def box30328_29_gram696_run32 : Option (Grid 12) := box30328_29_gram696_run32Rows.map Grid.ofRows
private theorem box30328_29_gram696_run32_eq : (box30328_29_gram696_run0.bind (run row30328Orientation.signs 32 0x60736052653276305310321063b86587b387867587653170873065207120728580736073317260728752805282a072a0873063b8a8b782b6b3767285867380738052a05182a063703270873063b8a8b782b6b376)) = box30328_29_gram696_run32 := by decide +kernel

private def box30328_29_gram696_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram696_run32.bind (run row30328Orientation.signs 10 0x60736052653276305310321063b86587b3878675))).map Grid.toRows)
private def box30328_29_gram696_run64 : Option (Grid 12) := box30328_29_gram696_run64Rows.map Grid.ofRows
private theorem box30328_29_gram696_run64_eq : (box30328_29_gram696_run32.bind (run row30328Orientation.signs 10 0x60736052653276305310321063b86587b3878675)) = box30328_29_gram696_run64 := by decide +kernel

private theorem box30328_29_gram696_run : box30328_29_gram695_left.bind (run row30328Orientation.signs 74 0x60736052653276305310321063b86587b387867587653170873065207120728580736073317260728752805282a072a0873063b8a8b782b6b3767285867380738052a05182a063703270873063b8a8b782b6b376a175876586736572a0726072805271b082a072a063b882b6b37686738073b052a051637063b8a8b7b3768675b275a17587656572a0726072b071637071207210) = box30328_29_gram696_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x60736052653276305310321063b86587b387867587653170873065207120728580736073317260728752805282a072a0873063b8a8b782b6b3767285867380738052a05182a063703270873063b8a8b782b6b376a175876586736572a0726072805271b082a072a063b882b6b37686738073b052a051637063b8a8b7b3768675b275a17587656572a0726072b071637071207210 box30328_29_gram696_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x60736052653276305310321063b86587b387867587653170873065207120728580736073317260728752805282a072a0873063b8a8b782b6b3767285867380738052a05182a063703270873063b8a8b782b6b376 box30328_29_gram696_run32_eq (box30328_29_gram696_run64_eq))

def box30328_29_gram696 : Tree 12 := .close 74 0x60736052653276305310321063b86587b387867587653170873065207120728580736073317260728752805282a072a0873063b8a8b782b6b3767285867380738052a05182a063703270873063b8a8b782b6b376a175876586736572a0726072805271b082a072a063b882b6b37686738073b052a051637063b8a8b7b3768675b275a17587656572a0726072b071637071207210
private theorem box30328_29_gram696_checked : box30328_29_gram696.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram695_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram696_run (by decide +kernel)

private def box30328_29_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram695_right.bind (run row30328Orientation.signs 32 0xa820a8b782b687658673807363708730652087656073a07280526052652063b882b6b3768673607382a0637063b882b6b3768673607272a0637063b8b3768673a072607272a063b8b3768673a07380736370))).map Grid.toRows)
private def box30328_29_gram697_run0 : Option (Grid 12) := box30328_29_gram697_run0Rows.map Grid.ofRows
private theorem box30328_29_gram697_run0_eq : (box30328_29_gram695_right.bind (run row30328Orientation.signs 32 0xa820a8b782b687658673807363708730652087656073a07280526052652063b882b6b3768673607382a0637063b882b6b3768673607272a0637063b8b3768673a072607272a063b8b3768673a07380736370)) = box30328_29_gram697_run0 := by decide +kernel

private def box30328_29_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram697_run0.bind (run row30328Orientation.signs 9 0xa820a8b782b6876586738073637087306520))).map Grid.toRows)
private def box30328_29_gram697_run32 : Option (Grid 12) := box30328_29_gram697_run32Rows.map Grid.ofRows
private theorem box30328_29_gram697_run32_eq : (box30328_29_gram697_run0.bind (run row30328Orientation.signs 9 0xa820a8b782b6876586738073637087306520)) = box30328_29_gram697_run32 := by decide +kernel

private theorem box30328_29_gram697_run : box30328_29_gram695_right.bind (run row30328Orientation.signs 41 0xa820a8b782b687658673807363708730652087656073a07280526052652063b882b6b3768673607382a0637063b882b6b3768673607272a0637063b8b3768673a072607272a063b8b3768673a07380736370) = box30328_29_gram697_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xa820a8b782b687658673807363708730652087656073a07280526052652063b882b6b3768673607382a0637063b882b6b3768673607272a0637063b8b3768673a072607272a063b8b3768673a07380736370 box30328_29_gram697_run0_eq (box30328_29_gram697_run32_eq)

def box30328_29_gram697 : Tree 12 := .close 41 0xa820a8b782b687658673807363708730652087656073a07280526052652063b882b6b3768673607382a0637063b882b6b3768673607272a0637063b8b3768673a072607272a063b8b3768673a07380736370
private theorem box30328_29_gram697_checked : box30328_29_gram697.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram695_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram697_run (by decide +kernel)

def box30328_29_gram695 : Tree 12 := .split 15 0x63b8b37663b8b376637063726072b051a05132707210b1a571a5a1522150 0 7 (85577842500922) box30328_29_gram696 box30328_29_gram697
private theorem box30328_29_gram695_checked : box30328_29_gram695.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram694_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram695_run box30328_29_gram695_left_eq box30328_29_gram695_right_eq box30328_29_gram696_checked box30328_29_gram697_checked

private def box30328_29_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram694_right.bind (run row30328Orientation.signs 7 0x6052652071a5a152a05260522150))).map Grid.toRows)
private def box30328_29_gram698_run0 : Option (Grid 12) := box30328_29_gram698_run0Rows.map Grid.ofRows
private theorem box30328_29_gram698_run0_eq : (box30328_29_gram694_right.bind (run row30328Orientation.signs 7 0x6052652071a5a152a05260522150)) = box30328_29_gram698_run0 := by decide +kernel

private theorem box30328_29_gram698_run : box30328_29_gram694_right.bind (run row30328Orientation.signs 7 0x6052652071a5a152a05260522150) = box30328_29_gram698_run0 :=
  box30328_29_gram698_run0_eq

private def box30328_29_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram698_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram698_left : Option (Grid 12) := box30328_29_gram698_leftRows.map Grid.ofRows
private theorem box30328_29_gram698_left_eq : splitChild? row30328Orientation.signs box30328_29_gram698_run0 0 0 0 7 (85577842500922) false = box30328_29_gram698_left := by decide +kernel

private def box30328_29_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram698_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram698_right : Option (Grid 12) := box30328_29_gram698_rightRows.map Grid.ofRows
private theorem box30328_29_gram698_right_eq : splitChild? row30328Orientation.signs box30328_29_gram698_run0 0 0 0 7 (85577842500922) true = box30328_29_gram698_right := by decide +kernel

private def box30328_29_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram698_left.bind (run row30328Orientation.signs 16 0x63b8b376867363b8a3b7b376867363b8b3768675876563706520637260727210))).map Grid.toRows)
private def box30328_29_gram699_run0 : Option (Grid 12) := box30328_29_gram699_run0Rows.map Grid.ofRows
private theorem box30328_29_gram699_run0_eq : (box30328_29_gram698_left.bind (run row30328Orientation.signs 16 0x63b8b376867363b8a3b7b376867363b8b3768675876563706520637260727210)) = box30328_29_gram699_run0 := by decide +kernel

private theorem box30328_29_gram699_run : box30328_29_gram698_left.bind (run row30328Orientation.signs 16 0x63b8b376867363b8a3b7b376867363b8b3768675876563706520637260727210) = box30328_29_gram699_run0 :=
  box30328_29_gram699_run0_eq

private def box30328_29_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram699_run0 0 0 5 7 (-120172134004597) false).map Grid.toRows)
private def box30328_29_gram699_left : Option (Grid 12) := box30328_29_gram699_leftRows.map Grid.ofRows
private theorem box30328_29_gram699_left_eq : splitChild? row30328Orientation.signs box30328_29_gram699_run0 0 0 5 7 (-120172134004597) false = box30328_29_gram699_left := by decide +kernel

private def box30328_29_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram699_run0 0 0 5 7 (-120172134004597) true).map Grid.toRows)
private def box30328_29_gram699_right : Option (Grid 12) := box30328_29_gram699_rightRows.map Grid.ofRows
private theorem box30328_29_gram699_right_eq : splitChild? row30328Orientation.signs box30328_29_gram699_run0 0 0 5 7 (-120172134004597) true = box30328_29_gram699_right := by decide +kernel

private def box30328_29_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram699_left.bind (run row30328Orientation.signs 32 0xa820a8b782b6876586738073a0516370873065208765607380a2a152a05182a0652063b8a8b782b6b376a2b5867380736073a152b251a05163b8b376a2b5b1a5876586736370652063b8b376876586736072721063b865b7b3a772b571a5ba75))).map Grid.toRows)
private def box30328_29_gram700_run0 : Option (Grid 12) := box30328_29_gram700_run0Rows.map Grid.ofRows
private theorem box30328_29_gram700_run0_eq : (box30328_29_gram699_left.bind (run row30328Orientation.signs 32 0xa820a8b782b6876586738073a0516370873065208765607380a2a152a05182a0652063b8a8b782b6b376a2b5867380736073a152b251a05163b8b376a2b5b1a5876586736370652063b8b376876586736072721063b865b7b3a772b571a5ba75)) = box30328_29_gram700_run0 := by decide +kernel

private def box30328_29_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram700_run0.bind (run row30328Orientation.signs 16 0xa820a8b782b6876586738073a0516370873065208765607380a2a152a05182a0))).map Grid.toRows)
private def box30328_29_gram700_run32 : Option (Grid 12) := box30328_29_gram700_run32Rows.map Grid.ofRows
private theorem box30328_29_gram700_run32_eq : (box30328_29_gram700_run0.bind (run row30328Orientation.signs 16 0xa820a8b782b6876586738073a0516370873065208765607380a2a152a05182a0)) = box30328_29_gram700_run32 := by decide +kernel

private theorem box30328_29_gram700_run : box30328_29_gram699_left.bind (run row30328Orientation.signs 48 0xa820a8b782b6876586738073a0516370873065208765607380a2a152a05182a0652063b8a8b782b6b376a2b5867380736073a152b251a05163b8b376a2b5b1a5876586736370652063b8b376876586736072721063b865b7b3a772b571a5ba75) = box30328_29_gram700_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0xa820a8b782b6876586738073a0516370873065208765607380a2a152a05182a0652063b8a8b782b6b376a2b5867380736073a152b251a05163b8b376a2b5b1a5876586736370652063b8b376876586736072721063b865b7b3a772b571a5ba75 box30328_29_gram700_run0_eq (box30328_29_gram700_run32_eq)

def box30328_29_gram700 : Tree 12 := .close 48 0xa820a8b782b6876586738073a0516370873065208765607380a2a152a05182a0652063b8a8b782b6b376a2b5867380736073a152b251a05163b8b376a2b5b1a5876586736370652063b8b376876586736072721063b865b7b3a772b571a5ba75
private theorem box30328_29_gram700_checked : box30328_29_gram700.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram699_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram700_run (by decide +kernel)

private def box30328_29_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram699_right.bind (run row30328Orientation.signs 32 0x876363708730763063a8a8b7a3b780b6b376a6b58765867380736073b062b05260526370652063b8b2a6b3768765867360736072721063b865b7b3a7b37672b571a5ba7587658673))).map Grid.toRows)
private def box30328_29_gram701_run0 : Option (Grid 12) := box30328_29_gram701_run0Rows.map Grid.ofRows
private theorem box30328_29_gram701_run0_eq : (box30328_29_gram699_right.bind (run row30328Orientation.signs 32 0x876363708730763063a8a8b7a3b780b6b376a6b58765867380736073b062b05260526370652063b8b2a6b3768765867360736072721063b865b7b3a7b37672b571a5ba7587658673)) = box30328_29_gram701_run0 := by decide +kernel

private def box30328_29_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram701_run0.bind (run row30328Orientation.signs 4 0x8763637087307630))).map Grid.toRows)
private def box30328_29_gram701_run32 : Option (Grid 12) := box30328_29_gram701_run32Rows.map Grid.ofRows
private theorem box30328_29_gram701_run32_eq : (box30328_29_gram701_run0.bind (run row30328Orientation.signs 4 0x8763637087307630)) = box30328_29_gram701_run32 := by decide +kernel

private theorem box30328_29_gram701_run : box30328_29_gram699_right.bind (run row30328Orientation.signs 36 0x876363708730763063a8a8b7a3b780b6b376a6b58765867380736073b062b05260526370652063b8b2a6b3768765867360736072721063b865b7b3a7b37672b571a5ba7587658673) = box30328_29_gram701_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x876363708730763063a8a8b7a3b780b6b376a6b58765867380736073b062b05260526370652063b8b2a6b3768765867360736072721063b865b7b3a7b37672b571a5ba7587658673 box30328_29_gram701_run0_eq (box30328_29_gram701_run32_eq)

def box30328_29_gram701 : Tree 12 := .close 36 0x876363708730763063a8a8b7a3b780b6b376a6b58765867380736073b062b05260526370652063b8b2a6b3768765867360736072721063b865b7b3a7b37672b571a5ba7587658673
private theorem box30328_29_gram701_checked : box30328_29_gram701.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram699_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram701_run (by decide +kernel)

def box30328_29_gram699 : Tree 12 := .split 16 0x63b8b376867363b8a3b7b376867363b8b3768675876563706520637260727210 5 7 (-120172134004597) box30328_29_gram700 box30328_29_gram701
private theorem box30328_29_gram699_checked : box30328_29_gram699.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram698_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram699_run box30328_29_gram699_left_eq box30328_29_gram699_right_eq box30328_29_gram700_checked box30328_29_gram701_checked

private def box30328_29_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram698_right.bind (run row30328Orientation.signs 32 0x807380a2a8b782b68675876587306520607380a263b8a8b782b6b3768765867382a06370652063b882b6b37686738073607272a063b8b37686758765a07363706520))).map Grid.toRows)
private def box30328_29_gram702_run0 : Option (Grid 12) := box30328_29_gram702_run0Rows.map Grid.ofRows
private theorem box30328_29_gram702_run0_eq : (box30328_29_gram698_right.bind (run row30328Orientation.signs 32 0x807380a2a8b782b68675876587306520607380a263b8a8b782b6b3768765867382a06370652063b882b6b37686738073607272a063b8b37686758765a07363706520)) = box30328_29_gram702_run0 := by decide +kernel

private def box30328_29_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram702_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_29_gram702_run32 : Option (Grid 12) := box30328_29_gram702_run32Rows.map Grid.ofRows
private theorem box30328_29_gram702_run32_eq : (box30328_29_gram702_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_29_gram702_run32 := by decide +kernel

private theorem box30328_29_gram702_run : box30328_29_gram698_right.bind (run row30328Orientation.signs 33 0x807380a2a8b782b68675876587306520607380a263b8a8b782b6b3768765867382a06370652063b882b6b37686738073607272a063b8b37686758765a07363706520) = box30328_29_gram702_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x807380a2a8b782b68675876587306520607380a263b8a8b782b6b3768765867382a06370652063b882b6b37686738073607272a063b8b37686758765a07363706520 box30328_29_gram702_run0_eq (box30328_29_gram702_run32_eq)

def box30328_29_gram702 : Tree 12 := .close 33 0x807380a2a8b782b68675876587306520607380a263b8a8b782b6b3768765867382a06370652063b882b6b37686738073607272a063b8b37686758765a07363706520
private theorem box30328_29_gram702_checked : box30328_29_gram702.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram698_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram702_run (by decide +kernel)

def box30328_29_gram698 : Tree 12 := .split 7 0x6052652071a5a152a05260522150 0 7 (85577842500922) box30328_29_gram699 box30328_29_gram702
private theorem box30328_29_gram698_checked : box30328_29_gram698.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram694_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram698_run box30328_29_gram698_left_eq box30328_29_gram698_right_eq box30328_29_gram699_checked box30328_29_gram702_checked

def box30328_29_gram694 : Tree 12 := .split 15 0x637272a6a2b572b53270a8b7a6b765b7b3a7b2a672a672b5ba7586758765 0 5 (198079278175089) box30328_29_gram695 box30328_29_gram698
private theorem box30328_29_gram694_checked : box30328_29_gram694.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram693_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram694_run box30328_29_gram694_left_eq box30328_29_gram694_right_eq box30328_29_gram695_checked box30328_29_gram698_checked

private def box30328_29_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram693_right.bind (run row30328Orientation.signs 32 0x8763637087608730763063b880b6b376867380736073876063b8b3768073b052637063b7b3a786758765a37263726052327065b765a7b2a672a6a6b572b5ba75))).map Grid.toRows)
private def box30328_29_gram703_run0 : Option (Grid 12) := box30328_29_gram703_run0Rows.map Grid.ofRows
private theorem box30328_29_gram703_run0_eq : (box30328_29_gram693_right.bind (run row30328Orientation.signs 32 0x8763637087608730763063b880b6b376867380736073876063b8b3768073b052637063b7b3a786758765a37263726052327065b765a7b2a672a6a6b572b5ba75)) = box30328_29_gram703_run0 := by decide +kernel

private theorem box30328_29_gram703_run : box30328_29_gram693_right.bind (run row30328Orientation.signs 32 0x8763637087608730763063b880b6b376867380736073876063b8b3768073b052637063b7b3a786758765a37263726052327065b765a7b2a672a6a6b572b5ba75) = box30328_29_gram703_run0 :=
  box30328_29_gram703_run0_eq

def box30328_29_gram703 : Tree 12 := .close 32 0x8763637087608730763063b880b6b376867380736073876063b8b3768073b052637063b7b3a786758765a37263726052327065b765a7b2a672a6a6b572b5ba75
private theorem box30328_29_gram703_checked : box30328_29_gram703.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram693_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram703_run (by decide +kernel)

def box30328_29_gram693 : Tree 12 := .split 0 0x0 5 7 (-110898186303675) box30328_29_gram694 box30328_29_gram703
private theorem box30328_29_gram693_checked : box30328_29_gram693.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram692_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram693_run box30328_29_gram693_left_eq box30328_29_gram693_right_eq box30328_29_gram694_checked box30328_29_gram703_checked

private def box30328_29_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram692_right.bind (run row30328Orientation.signs 2 0x72a0a073))).map Grid.toRows)
private def box30328_29_gram704_run0 : Option (Grid 12) := box30328_29_gram704_run0Rows.map Grid.ofRows
private theorem box30328_29_gram704_run0_eq : (box30328_29_gram692_right.bind (run row30328Orientation.signs 2 0x72a0a073)) = box30328_29_gram704_run0 := by decide +kernel

private theorem box30328_29_gram704_run : box30328_29_gram692_right.bind (run row30328Orientation.signs 2 0x72a0a073) = box30328_29_gram704_run0 :=
  box30328_29_gram704_run0_eq

private def box30328_29_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram704_run0 0 0 5 7 (-110898186303675) false).map Grid.toRows)
private def box30328_29_gram704_left : Option (Grid 12) := box30328_29_gram704_leftRows.map Grid.ofRows
private theorem box30328_29_gram704_left_eq : splitChild? row30328Orientation.signs box30328_29_gram704_run0 0 0 5 7 (-110898186303675) false = box30328_29_gram704_left := by decide +kernel

private def box30328_29_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram704_run0 0 0 5 7 (-110898186303675) true).map Grid.toRows)
private def box30328_29_gram704_right : Option (Grid 12) := box30328_29_gram704_rightRows.map Grid.ofRows
private theorem box30328_29_gram704_right_eq : splitChild? row30328Orientation.signs box30328_29_gram704_run0 0 0 5 7 (-110898186303675) true = box30328_29_gram704_right := by decide +kernel

private def box30328_29_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram704_left.bind (run row30328Orientation.signs 32 0x63b882b6b376867363b8b376867363b8b376867363b8b37682a063b8b376807363a2a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a6a8b572b5ba7586758765))).map Grid.toRows)
private def box30328_29_gram705_run0 : Option (Grid 12) := box30328_29_gram705_run0Rows.map Grid.ofRows
private theorem box30328_29_gram705_run0_eq : (box30328_29_gram704_left.bind (run row30328Orientation.signs 32 0x63b882b6b376867363b8b376867363b8b376867363b8b37682a063b8b376807363a2a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a6a8b572b5ba7586758765)) = box30328_29_gram705_run0 := by decide +kernel

private def box30328_29_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram705_run0.bind (run row30328Orientation.signs 3 0x63b882b6b376))).map Grid.toRows)
private def box30328_29_gram705_run32 : Option (Grid 12) := box30328_29_gram705_run32Rows.map Grid.ofRows
private theorem box30328_29_gram705_run32_eq : (box30328_29_gram705_run0.bind (run row30328Orientation.signs 3 0x63b882b6b376)) = box30328_29_gram705_run32 := by decide +kernel

private theorem box30328_29_gram705_run : box30328_29_gram704_left.bind (run row30328Orientation.signs 35 0x63b882b6b376867363b8b376867363b8b376867363b8b37682a063b8b376807363a2a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a6a8b572b5ba7586758765) = box30328_29_gram705_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x63b882b6b376867363b8b376867363b8b376867363b8b37682a063b8b376807363a2a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a6a8b572b5ba7586758765 box30328_29_gram705_run0_eq (box30328_29_gram705_run32_eq)

private def box30328_29_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram705_run32 0 0 0 5 (198079278175089) false).map Grid.toRows)
private def box30328_29_gram705_left : Option (Grid 12) := box30328_29_gram705_leftRows.map Grid.ofRows
private theorem box30328_29_gram705_left_eq : splitChild? row30328Orientation.signs box30328_29_gram705_run32 0 0 0 5 (198079278175089) false = box30328_29_gram705_left := by decide +kernel

private def box30328_29_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram705_run32 0 0 0 5 (198079278175089) true).map Grid.toRows)
private def box30328_29_gram705_right : Option (Grid 12) := box30328_29_gram705_rightRows.map Grid.ofRows
private theorem box30328_29_gram705_right_eq : splitChild? row30328Orientation.signs box30328_29_gram705_run32 0 0 0 5 (198079278175089) true = box30328_29_gram705_right := by decide +kernel

private def box30328_29_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram705_left.bind (run row30328Orientation.signs 32 0xa850a820852082b686738073805282a0637063b8a8b782b6b376867587656073605263708730652063b8b3766073805282a063b882b6b376a87586756370873063b8b376867380526052))).map Grid.toRows)
private def box30328_29_gram706_run0 : Option (Grid 12) := box30328_29_gram706_run0Rows.map Grid.ofRows
private theorem box30328_29_gram706_run0_eq : (box30328_29_gram705_left.bind (run row30328Orientation.signs 32 0xa850a820852082b686738073805282a0637063b8a8b782b6b376867587656073605263708730652063b8b3766073805282a063b882b6b376a87586756370873063b8b376867380526052)) = box30328_29_gram706_run0 := by decide +kernel

private def box30328_29_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram706_run0.bind (run row30328Orientation.signs 5 0xa850a820852082b68673))).map Grid.toRows)
private def box30328_29_gram706_run32 : Option (Grid 12) := box30328_29_gram706_run32Rows.map Grid.ofRows
private theorem box30328_29_gram706_run32_eq : (box30328_29_gram706_run0.bind (run row30328Orientation.signs 5 0xa850a820852082b68673)) = box30328_29_gram706_run32 := by decide +kernel

private theorem box30328_29_gram706_run : box30328_29_gram705_left.bind (run row30328Orientation.signs 37 0xa850a820852082b686738073805282a0637063b8a8b782b6b376867587656073605263708730652063b8b3766073805282a063b882b6b376a87586756370873063b8b376867380526052) = box30328_29_gram706_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xa850a820852082b686738073805282a0637063b8a8b782b6b376867587656073605263708730652063b8b3766073805282a063b882b6b376a87586756370873063b8b376867380526052 box30328_29_gram706_run0_eq (box30328_29_gram706_run32_eq)

def box30328_29_gram706 : Tree 12 := .close 37 0xa850a820852082b686738073805282a0637063b8a8b782b6b376867587656073605263708730652063b8b3766073805282a063b882b6b376a87586756370873063b8b376867380526052
private theorem box30328_29_gram706_checked : box30328_29_gram706.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram705_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram706_run (by decide +kernel)

private def box30328_29_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram705_right.bind (run row30328Orientation.signs 27 0xa820a8b782b686758765807387b087306520607380a2605282a0652063b8a8b782b6b3768673807387b06370b0a580a2a05260526520))).map Grid.toRows)
private def box30328_29_gram707_run0 : Option (Grid 12) := box30328_29_gram707_run0Rows.map Grid.ofRows
private theorem box30328_29_gram707_run0_eq : (box30328_29_gram705_right.bind (run row30328Orientation.signs 27 0xa820a8b782b686758765807387b087306520607380a2605282a0652063b8a8b782b6b3768673807387b06370b0a580a2a05260526520)) = box30328_29_gram707_run0 := by decide +kernel

private theorem box30328_29_gram707_run : box30328_29_gram705_right.bind (run row30328Orientation.signs 27 0xa820a8b782b686758765807387b087306520607380a2605282a0652063b8a8b782b6b3768673807387b06370b0a580a2a05260526520) = box30328_29_gram707_run0 :=
  box30328_29_gram707_run0_eq

def box30328_29_gram707 : Tree 12 := .close 27 0xa820a8b782b686758765807387b087306520607380a2605282a0652063b8a8b782b6b3768673807387b06370b0a580a2a05260526520
private theorem box30328_29_gram707_checked : box30328_29_gram707.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram705_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram707_run (by decide +kernel)

def box30328_29_gram705 : Tree 12 := .split 35 0x63b882b6b376867363b8b376867363b8b376867363b8b37682a063b8b376807363a2a0526370a2b5a8758765637260523270a8b765b7b3a782b6b2a6a8b572b5ba7586758765 0 5 (198079278175089) box30328_29_gram706 box30328_29_gram707
private theorem box30328_29_gram705_checked : box30328_29_gram705.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram704_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram705_run box30328_29_gram705_left_eq box30328_29_gram705_right_eq box30328_29_gram706_checked box30328_29_gram707_checked

private def box30328_29_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram704_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675))).map Grid.toRows)
private def box30328_29_gram708_run0 : Option (Grid 12) := box30328_29_gram708_run0Rows.map Grid.ofRows
private theorem box30328_29_gram708_run0_eq : (box30328_29_gram704_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675)) = box30328_29_gram708_run0 := by decide +kernel

private theorem box30328_29_gram708_run : box30328_29_gram704_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675) = box30328_29_gram708_run0 :=
  box30328_29_gram708_run0_eq

def box30328_29_gram708 : Tree 12 := .close 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675
private theorem box30328_29_gram708_checked : box30328_29_gram708.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram704_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram708_run (by decide +kernel)

def box30328_29_gram704 : Tree 12 := .split 2 0x72a0a073 5 7 (-110898186303675) box30328_29_gram705 box30328_29_gram708
private theorem box30328_29_gram704_checked : box30328_29_gram704.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram692_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram704_run box30328_29_gram704_left_eq box30328_29_gram704_right_eq box30328_29_gram705_checked box30328_29_gram708_checked

def box30328_29_gram692 : Tree 12 := .split 1 0xa052 0 7 (96827986068339) box30328_29_gram693 box30328_29_gram704
private theorem box30328_29_gram692_checked : box30328_29_gram692.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram682_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram692_run box30328_29_gram692_left_eq box30328_29_gram692_right_eq box30328_29_gram693_checked box30328_29_gram704_checked

def box30328_29_gram682 : Tree 12 := .split 4 0xb2a6a6b765b7ba75 0 5 (186829134607672) box30328_29_gram683 box30328_29_gram692
private theorem box30328_29_gram682_checked : box30328_29_gram682.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram681_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram682_run box30328_29_gram682_left_eq box30328_29_gram682_right_eq box30328_29_gram683_checked box30328_29_gram692_checked

private def box30328_29_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram681_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_29_gram709_run0 : Option (Grid 12) := box30328_29_gram709_run0Rows.map Grid.ofRows
private theorem box30328_29_gram709_run0_eq : (box30328_29_gram681_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_29_gram709_run0 := by decide +kernel

private theorem box30328_29_gram709_run : box30328_29_gram681_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_29_gram709_run0 :=
  box30328_29_gram709_run0_eq

def box30328_29_gram709 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_29_gram709_checked : box30328_29_gram709.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram681_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram709_run (by decide +kernel)

def box30328_29_gram681 : Tree 12 := .split 0 0x0 5 7 (-92350290901830) box30328_29_gram682 box30328_29_gram709
theorem box30328_29_gram681_checked : box30328_29_gram681.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram663_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram681_run box30328_29_gram681_left_eq box30328_29_gram681_right_eq box30328_29_gram682_checked box30328_29_gram709_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

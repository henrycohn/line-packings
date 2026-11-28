module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17629 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17629_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17629Pattern row17629Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box17629_11_start : Option (Grid 12) := box17629_11_startRows.map Grid.ofRows
private theorem box17629_11_start_eq : (some (angleStart row17629Pattern row17629Cuts (208590549928640, 208959985835573))) = box17629_11_start := by decide +kernel

private def box17629_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_start.bind (run row17629Orientation.signs 19 0x324040314321324043213240432032102164a254615440627452514242b5427561b476b2b062))).map Grid.toRows)
private def box17629_11_gram0_run0 : Option (Grid 12) := box17629_11_gram0_run0Rows.map Grid.ofRows
private theorem box17629_11_gram0_run0_eq : (box17629_11_start.bind (run row17629Orientation.signs 19 0x324040314321324043213240432032102164a254615440627452514242b5427561b476b2b062)) = box17629_11_gram0_run0 := by decide +kernel

private theorem box17629_11_gram0_run : box17629_11_start.bind (run row17629Orientation.signs 19 0x324040314321324043213240432032102164a254615440627452514242b5427561b476b2b062) = box17629_11_gram0_run0 :=
  box17629_11_gram0_run0_eq

private def box17629_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram0_run0 0 0 4 7 (-122030882939481) false).map Grid.toRows)
private def box17629_11_gram0_left : Option (Grid 12) := box17629_11_gram0_leftRows.map Grid.ofRows
private theorem box17629_11_gram0_left_eq : splitChild? row17629Orientation.signs box17629_11_gram0_run0 0 0 4 7 (-122030882939481) false = box17629_11_gram0_left := by decide +kernel

private def box17629_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram0_run0 0 0 4 7 (-122030882939481) true).map Grid.toRows)
private def box17629_11_gram0_right : Option (Grid 12) := box17629_11_gram0_rightRows.map Grid.ofRows
private theorem box17629_11_gram0_right_eq : splitChild? row17629Orientation.signs box17629_11_gram0_run0 0 0 4 7 (-122030882939481) true = box17629_11_gram0_right := by decide +kernel

private def box17629_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram0_left.bind (run row17629Orientation.signs 5 0x40314321324021304321))).map Grid.toRows)
private def box17629_11_gram1_run0 : Option (Grid 12) := box17629_11_gram1_run0Rows.map Grid.ofRows
private theorem box17629_11_gram1_run0_eq : (box17629_11_gram0_left.bind (run row17629Orientation.signs 5 0x40314321324021304321)) = box17629_11_gram1_run0 := by decide +kernel

private theorem box17629_11_gram1_run : box17629_11_gram0_left.bind (run row17629Orientation.signs 5 0x40314321324021304321) = box17629_11_gram1_run0 :=
  box17629_11_gram1_run0_eq

private def box17629_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram1_run0 0 0 4 7 (-154413260191843) false).map Grid.toRows)
private def box17629_11_gram1_left : Option (Grid 12) := box17629_11_gram1_leftRows.map Grid.ofRows
private theorem box17629_11_gram1_left_eq : splitChild? row17629Orientation.signs box17629_11_gram1_run0 0 0 4 7 (-154413260191843) false = box17629_11_gram1_left := by decide +kernel

private def box17629_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram1_run0 0 0 4 7 (-154413260191843) true).map Grid.toRows)
private def box17629_11_gram1_right : Option (Grid 12) := box17629_11_gram1_rightRows.map Grid.ofRows
private theorem box17629_11_gram1_right_eq : splitChild? row17629Orientation.signs box17629_11_gram1_run0 0 0 4 7 (-154413260191843) true = box17629_11_gram1_right := by decide +kernel

private def box17629_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram1_left.bind (run row17629Orientation.signs 13 0xa1b771a4ba748475b765a1b4b7a4ba747452b742764275427142))).map Grid.toRows)
private def box17629_11_gram2_run0 : Option (Grid 12) := box17629_11_gram2_run0Rows.map Grid.ofRows
private theorem box17629_11_gram2_run0_eq : (box17629_11_gram1_left.bind (run row17629Orientation.signs 13 0xa1b771a4ba748475b765a1b4b7a4ba747452b742764275427142)) = box17629_11_gram2_run0 := by decide +kernel

private theorem box17629_11_gram2_run : box17629_11_gram1_left.bind (run row17629Orientation.signs 13 0xa1b771a4ba748475b765a1b4b7a4ba747452b742764275427142) = box17629_11_gram2_run0 :=
  box17629_11_gram2_run0_eq

private def box17629_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram2_run0 0 0 4 7 (-170144184173058) false).map Grid.toRows)
private def box17629_11_gram2_left : Option (Grid 12) := box17629_11_gram2_leftRows.map Grid.ofRows
private theorem box17629_11_gram2_left_eq : splitChild? row17629Orientation.signs box17629_11_gram2_run0 0 0 4 7 (-170144184173058) false = box17629_11_gram2_left := by decide +kernel

private def box17629_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram2_run0 0 0 4 7 (-170144184173058) true).map Grid.toRows)
private def box17629_11_gram2_right : Option (Grid 12) := box17629_11_gram2_rightRows.map Grid.ofRows
private theorem box17629_11_gram2_right_eq : splitChild? row17629Orientation.signs box17629_11_gram2_run0 0 0 4 7 (-170144184173058) true = box17629_11_gram2_right := by decide +kernel

private def box17629_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram2_left.bind (run row17629Orientation.signs 1 0x7042))).map Grid.toRows)
private def box17629_11_gram3_run0 : Option (Grid 12) := box17629_11_gram3_run0Rows.map Grid.ofRows
private theorem box17629_11_gram3_run0_eq : (box17629_11_gram2_left.bind (run row17629Orientation.signs 1 0x7042)) = box17629_11_gram3_run0 := by decide +kernel

private theorem box17629_11_gram3_run : box17629_11_gram2_left.bind (run row17629Orientation.signs 1 0x7042) = box17629_11_gram3_run0 :=
  box17629_11_gram3_run0_eq

def box17629_11_gram3 : Tree 12 := .close 1 0x7042
private theorem box17629_11_gram3_checked : box17629_11_gram3.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box17629_11_gram3_run (by decide +kernel)

private def box17629_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram2_right.bind (run row17629Orientation.signs 28 0x614260424061324060424061213061426042403143212174a0b132402130b7a471a4ba74a1747164a0b276426142b0424031432132402130))).map Grid.toRows)
private def box17629_11_gram4_run0 : Option (Grid 12) := box17629_11_gram4_run0Rows.map Grid.ofRows
private theorem box17629_11_gram4_run0_eq : (box17629_11_gram2_right.bind (run row17629Orientation.signs 28 0x614260424061324060424061213061426042403143212174a0b132402130b7a471a4ba74a1747164a0b276426142b0424031432132402130)) = box17629_11_gram4_run0 := by decide +kernel

private theorem box17629_11_gram4_run : box17629_11_gram2_right.bind (run row17629Orientation.signs 28 0x614260424061324060424061213061426042403143212174a0b132402130b7a471a4ba74a1747164a0b276426142b0424031432132402130) = box17629_11_gram4_run0 :=
  box17629_11_gram4_run0_eq

private def box17629_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram4_run0 0 0 4 7 (-162278722182451) false).map Grid.toRows)
private def box17629_11_gram4_left : Option (Grid 12) := box17629_11_gram4_leftRows.map Grid.ofRows
private theorem box17629_11_gram4_left_eq : splitChild? row17629Orientation.signs box17629_11_gram4_run0 0 0 4 7 (-162278722182451) false = box17629_11_gram4_left := by decide +kernel

private def box17629_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram4_run0 0 0 4 7 (-162278722182451) true).map Grid.toRows)
private def box17629_11_gram4_right : Option (Grid 12) := box17629_11_gram4_rightRows.map Grid.ofRows
private theorem box17629_11_gram4_right_eq : splitChild? row17629Orientation.signs box17629_11_gram4_run0 0 0 4 7 (-162278722182451) true = box17629_11_gram4_right := by decide +kernel

private def box17629_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram4_left.bind (run row17629Orientation.signs 21 0x631063a960a9a0b7a6b5a375ba74a574537461745364b754b7427642754273426342b042704260424061))).map Grid.toRows)
private def box17629_11_gram5_run0 : Option (Grid 12) := box17629_11_gram5_run0Rows.map Grid.ofRows
private theorem box17629_11_gram5_run0_eq : (box17629_11_gram4_left.bind (run row17629Orientation.signs 21 0x631063a960a9a0b7a6b5a375ba74a574537461745364b754b7427642754273426342b042704260424061)) = box17629_11_gram5_run0 := by decide +kernel

private theorem box17629_11_gram5_run : box17629_11_gram4_left.bind (run row17629Orientation.signs 21 0x631063a960a9a0b7a6b5a375ba74a574537461745364b754b7427642754273426342b042704260424061) = box17629_11_gram5_run0 :=
  box17629_11_gram5_run0_eq

def box17629_11_gram5 : Tree 12 := .close 21 0x631063a960a9a0b7a6b5a375ba74a574537461745364b754b7427642754273426342b042704260424061
private theorem box17629_11_gram5_checked : box17629_11_gram5.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box17629_11_gram5_run (by decide +kernel)

private def box17629_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram4_right.bind (run row17629Orientation.signs 32 0x328782b473a4a364a64263428432a2414321a6902130321063a9a3963264a0b2a3426342b042604240614321a6902130321063a9a6b5ba7461742174a0b2a3426142b04260424061432132402130a2b5b7a471a4ba74a274b742764261426042406132402130))).map Grid.toRows)
private def box17629_11_gram6_run0 : Option (Grid 12) := box17629_11_gram6_run0Rows.map Grid.ofRows
private theorem box17629_11_gram6_run0_eq : (box17629_11_gram4_right.bind (run row17629Orientation.signs 32 0x328782b473a4a364a64263428432a2414321a6902130321063a9a3963264a0b2a3426342b042604240614321a6902130321063a9a6b5ba7461742174a0b2a3426142b04260424061432132402130a2b5b7a471a4ba74a274b742764261426042406132402130)) = box17629_11_gram6_run0 := by decide +kernel

private def box17629_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram6_run0.bind (run row17629Orientation.signs 19 0x328782b473a4a364a64263428432a2414321a6902130321063a9a3963264a0b2a3426342b042))).map Grid.toRows)
private def box17629_11_gram6_run32 : Option (Grid 12) := box17629_11_gram6_run32Rows.map Grid.ofRows
private theorem box17629_11_gram6_run32_eq : (box17629_11_gram6_run0.bind (run row17629Orientation.signs 19 0x328782b473a4a364a64263428432a2414321a6902130321063a9a3963264a0b2a3426342b042)) = box17629_11_gram6_run32 := by decide +kernel

private theorem box17629_11_gram6_run : box17629_11_gram4_right.bind (run row17629Orientation.signs 51 0x328782b473a4a364a64263428432a2414321a6902130321063a9a3963264a0b2a3426342b042604240614321a6902130321063a9a6b5ba7461742174a0b2a3426142b04260424061432132402130a2b5b7a471a4ba74a274b742764261426042406132402130) = box17629_11_gram6_run32 :=
  run_from_eq row17629Orientation.signs 32 19 0x328782b473a4a364a64263428432a2414321a6902130321063a9a3963264a0b2a3426342b042604240614321a6902130321063a9a6b5ba7461742174a0b2a3426142b04260424061432132402130a2b5b7a471a4ba74a274b742764261426042406132402130 box17629_11_gram6_run0_eq (box17629_11_gram6_run32_eq)

def box17629_11_gram6 : Tree 12 := .close 51 0x328782b473a4a364a64263428432a2414321a6902130321063a9a3963264a0b2a3426342b042604240614321a6902130321063a9a6b5ba7461742174a0b2a3426142b04260424061432132402130a2b5b7a471a4ba74a274b742764261426042406132402130
private theorem box17629_11_gram6_checked : box17629_11_gram6.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box17629_11_gram6_run (by decide +kernel)

def box17629_11_gram4 : Tree 12 := .split 28 0x614260424061324060424061213061426042403143212174a0b132402130b7a471a4ba74a1747164a0b276426142b0424031432132402130 4 7 (-162278722182451) box17629_11_gram5 box17629_11_gram6
private theorem box17629_11_gram4_checked : box17629_11_gram4.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box17629_11_gram4_run box17629_11_gram4_left_eq box17629_11_gram4_right_eq box17629_11_gram5_checked box17629_11_gram6_checked

def box17629_11_gram2 : Tree 12 := .split 13 0xa1b771a4ba748475b765a1b4b7a4ba747452b742764275427142 4 7 (-170144184173058) box17629_11_gram3 box17629_11_gram4
private theorem box17629_11_gram2_checked : box17629_11_gram2.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box17629_11_gram2_run box17629_11_gram2_left_eq box17629_11_gram2_right_eq box17629_11_gram3_checked box17629_11_gram4_checked

private def box17629_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram1_right.bind (run row17629Orientation.signs 7 0x71a4b34263426142432132402130))).map Grid.toRows)
private def box17629_11_gram7_run0 : Option (Grid 12) := box17629_11_gram7_run0Rows.map Grid.ofRows
private theorem box17629_11_gram7_run0_eq : (box17629_11_gram1_right.bind (run row17629Orientation.signs 7 0x71a4b34263426142432132402130)) = box17629_11_gram7_run0 := by decide +kernel

private theorem box17629_11_gram7_run : box17629_11_gram1_right.bind (run row17629Orientation.signs 7 0x71a4b34263426142432132402130) = box17629_11_gram7_run0 :=
  box17629_11_gram7_run0_eq

private def box17629_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram7_run0 0 0 4 7 (-138222071565662) false).map Grid.toRows)
private def box17629_11_gram7_left : Option (Grid 12) := box17629_11_gram7_leftRows.map Grid.ofRows
private theorem box17629_11_gram7_left_eq : splitChild? row17629Orientation.signs box17629_11_gram7_run0 0 0 4 7 (-138222071565662) false = box17629_11_gram7_left := by decide +kernel

private def box17629_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram7_run0 0 0 4 7 (-138222071565662) true).map Grid.toRows)
private def box17629_11_gram7_right : Option (Grid 12) := box17629_11_gram7_rightRows.map Grid.ofRows
private theorem box17629_11_gram7_right_eq : splitChild? row17629Orientation.signs box17629_11_gram7_run0 0 0 4 7 (-138222071565662) true = box17629_11_gram7_right := by decide +kernel

private theorem box17629_11_gram8_run : box17629_11_gram7_left.bind (run row17629Orientation.signs 0 0x0) = box17629_11_gram7_left :=
  run_from_zero row17629Orientation.signs 0 box17629_11_gram7_left

private def box17629_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram7_left 0 0 4 7 (-146317665878753) false).map Grid.toRows)
private def box17629_11_gram8_left : Option (Grid 12) := box17629_11_gram8_leftRows.map Grid.ofRows
private theorem box17629_11_gram8_left_eq : splitChild? row17629Orientation.signs box17629_11_gram7_left 0 0 4 7 (-146317665878753) false = box17629_11_gram8_left := by decide +kernel

private def box17629_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram7_left 0 0 4 7 (-146317665878753) true).map Grid.toRows)
private def box17629_11_gram8_right : Option (Grid 12) := box17629_11_gram8_rightRows.map Grid.ofRows
private theorem box17629_11_gram8_right_eq : splitChild? row17629Orientation.signs box17629_11_gram7_left 0 0 4 7 (-146317665878753) true = box17629_11_gram8_right := by decide +kernel

private def box17629_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram8_left.bind (run row17629Orientation.signs 2 0x76b2b7a4))).map Grid.toRows)
private def box17629_11_gram9_run0 : Option (Grid 12) := box17629_11_gram9_run0Rows.map Grid.ofRows
private theorem box17629_11_gram9_run0_eq : (box17629_11_gram8_left.bind (run row17629Orientation.signs 2 0x76b2b7a4)) = box17629_11_gram9_run0 := by decide +kernel

private theorem box17629_11_gram9_run : box17629_11_gram8_left.bind (run row17629Orientation.signs 2 0x76b2b7a4) = box17629_11_gram9_run0 :=
  box17629_11_gram9_run0_eq

private def box17629_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram9_run0 0 0 4 7 (-150365463035298) false).map Grid.toRows)
private def box17629_11_gram9_left : Option (Grid 12) := box17629_11_gram9_leftRows.map Grid.ofRows
private theorem box17629_11_gram9_left_eq : splitChild? row17629Orientation.signs box17629_11_gram9_run0 0 0 4 7 (-150365463035298) false = box17629_11_gram9_left := by decide +kernel

private def box17629_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_11_gram9_run0 0 0 4 7 (-150365463035298) true).map Grid.toRows)
private def box17629_11_gram9_right : Option (Grid 12) := box17629_11_gram9_rightRows.map Grid.ofRows
private theorem box17629_11_gram9_right_eq : splitChild? row17629Orientation.signs box17629_11_gram9_run0 0 0 4 7 (-150365463035298) true = box17629_11_gram9_right := by decide +kernel

private def box17629_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram9_left.bind (run row17629Orientation.signs 9 0x63a9a3b8a8b7ba74a67476b2b742b7a47642))).map Grid.toRows)
private def box17629_11_gram10_run0 : Option (Grid 12) := box17629_11_gram10_run0Rows.map Grid.ofRows
private theorem box17629_11_gram10_run0_eq : (box17629_11_gram9_left.bind (run row17629Orientation.signs 9 0x63a9a3b8a8b7ba74a67476b2b742b7a47642)) = box17629_11_gram10_run0 := by decide +kernel

private theorem box17629_11_gram10_run : box17629_11_gram9_left.bind (run row17629Orientation.signs 9 0x63a9a3b8a8b7ba74a67476b2b742b7a47642) = box17629_11_gram10_run0 :=
  box17629_11_gram10_run0_eq

def box17629_11_gram10 : Tree 12 := .close 9 0x63a9a3b8a8b7ba74a67476b2b742b7a47642
private theorem box17629_11_gram10_checked : box17629_11_gram10.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box17629_11_gram10_run (by decide +kernel)

private def box17629_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram9_right.bind (run row17629Orientation.signs 7 0x63a9a3b8a8b7ba74a674b7427642))).map Grid.toRows)
private def box17629_11_gram11_run0 : Option (Grid 12) := box17629_11_gram11_run0Rows.map Grid.ofRows
private theorem box17629_11_gram11_run0_eq : (box17629_11_gram9_right.bind (run row17629Orientation.signs 7 0x63a9a3b8a8b7ba74a674b7427642)) = box17629_11_gram11_run0 := by decide +kernel

private theorem box17629_11_gram11_run : box17629_11_gram9_right.bind (run row17629Orientation.signs 7 0x63a9a3b8a8b7ba74a674b7427642) = box17629_11_gram11_run0 :=
  box17629_11_gram11_run0_eq

def box17629_11_gram11 : Tree 12 := .close 7 0x63a9a3b8a8b7ba74a674b7427642
private theorem box17629_11_gram11_checked : box17629_11_gram11.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box17629_11_gram11_run (by decide +kernel)

def box17629_11_gram9 : Tree 12 := .split 2 0x76b2b7a4 4 7 (-150365463035298) box17629_11_gram10 box17629_11_gram11
private theorem box17629_11_gram9_checked : box17629_11_gram9.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box17629_11_gram9_run box17629_11_gram9_left_eq box17629_11_gram9_right_eq box17629_11_gram10_checked box17629_11_gram11_checked

private def box17629_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram8_right.bind (run row17629Orientation.signs 8 0x613063a9a3b8a8b7ba74a674b7427642))).map Grid.toRows)
private def box17629_11_gram12_run0 : Option (Grid 12) := box17629_11_gram12_run0Rows.map Grid.ofRows
private theorem box17629_11_gram12_run0_eq : (box17629_11_gram8_right.bind (run row17629Orientation.signs 8 0x613063a9a3b8a8b7ba74a674b7427642)) = box17629_11_gram12_run0 := by decide +kernel

private theorem box17629_11_gram12_run : box17629_11_gram8_right.bind (run row17629Orientation.signs 8 0x613063a9a3b8a8b7ba74a674b7427642) = box17629_11_gram12_run0 :=
  box17629_11_gram12_run0_eq

def box17629_11_gram12 : Tree 12 := .close 8 0x613063a9a3b8a8b7ba74a674b7427642
private theorem box17629_11_gram12_checked : box17629_11_gram12.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box17629_11_gram12_run (by decide +kernel)

def box17629_11_gram8 : Tree 12 := .split 0 0x0 4 7 (-146317665878753) box17629_11_gram9 box17629_11_gram12
private theorem box17629_11_gram8_checked : box17629_11_gram8.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box17629_11_gram8_run box17629_11_gram8_left_eq box17629_11_gram8_right_eq box17629_11_gram9_checked box17629_11_gram12_checked

private def box17629_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram7_right.bind (run row17629Orientation.signs 10 0x714343727342437173b871b87164b74276427342))).map Grid.toRows)
private def box17629_11_gram13_run0 : Option (Grid 12) := box17629_11_gram13_run0Rows.map Grid.ofRows
private theorem box17629_11_gram13_run0_eq : (box17629_11_gram7_right.bind (run row17629Orientation.signs 10 0x714343727342437173b871b87164b74276427342)) = box17629_11_gram13_run0 := by decide +kernel

private theorem box17629_11_gram13_run : box17629_11_gram7_right.bind (run row17629Orientation.signs 10 0x714343727342437173b871b87164b74276427342) = box17629_11_gram13_run0 :=
  box17629_11_gram13_run0_eq

def box17629_11_gram13 : Tree 12 := .close 10 0x714343727342437173b871b87164b74276427342
private theorem box17629_11_gram13_checked : box17629_11_gram13.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box17629_11_gram13_run (by decide +kernel)

def box17629_11_gram7 : Tree 12 := .split 7 0x71a4b34263426142432132402130 4 7 (-138222071565662) box17629_11_gram8 box17629_11_gram13
private theorem box17629_11_gram7_checked : box17629_11_gram7.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box17629_11_gram7_run box17629_11_gram7_left_eq box17629_11_gram7_right_eq box17629_11_gram8_checked box17629_11_gram13_checked

def box17629_11_gram1 : Tree 12 := .split 5 0x40314321324021304321 4 7 (-154413260191843) box17629_11_gram2 box17629_11_gram7
private theorem box17629_11_gram1_checked : box17629_11_gram1.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box17629_11_gram1_run box17629_11_gram1_left_eq box17629_11_gram1_right_eq box17629_11_gram2_checked box17629_11_gram7_checked

private def box17629_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_11_gram0_right.bind (run row17629Orientation.signs 22 0xb472b7427432b781432132402140713073b8b765716440727162706276427542b34273426142403143212130))).map Grid.toRows)
private def box17629_11_gram14_run0 : Option (Grid 12) := box17629_11_gram14_run0Rows.map Grid.ofRows
private theorem box17629_11_gram14_run0_eq : (box17629_11_gram0_right.bind (run row17629Orientation.signs 22 0xb472b7427432b781432132402140713073b8b765716440727162706276427542b34273426142403143212130)) = box17629_11_gram14_run0 := by decide +kernel

private theorem box17629_11_gram14_run : box17629_11_gram0_right.bind (run row17629Orientation.signs 22 0xb472b7427432b781432132402140713073b8b765716440727162706276427542b34273426142403143212130) = box17629_11_gram14_run0 :=
  box17629_11_gram14_run0_eq

def box17629_11_gram14 : Tree 12 := .close 22 0xb472b7427432b781432132402140713073b8b765716440727162706276427542b34273426142403143212130
private theorem box17629_11_gram14_checked : box17629_11_gram14.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box17629_11_gram14_run (by decide +kernel)

def box17629_11_gram0 : Tree 12 := .split 19 0x324040314321324043213240432032102164a254615440627452514242b5427561b476b2b062 4 7 (-122030882939481) box17629_11_gram1 box17629_11_gram14
private theorem box17629_11_gram0_checked : box17629_11_gram0.checkToFrom row17629Orientation.signs (fun _ => false) box17629_11_start = true :=
  Tree.checkToFrom_split_eq box17629_11_gram0_run box17629_11_gram0_left_eq box17629_11_gram0_right_eq box17629_11_gram1_checked box17629_11_gram14_checked

def box17629_11 : CoherenceTree 12 := .box box17629_11_gram0

theorem box17629_11_checked : box17629_11.withAngles row17629Pattern row17629Orientation.signs row17629Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17629Pattern) (s := row17629Orientation.signs) (cuts := row17629Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17629_11_gram0)
    box17629_11_start_eq box17629_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

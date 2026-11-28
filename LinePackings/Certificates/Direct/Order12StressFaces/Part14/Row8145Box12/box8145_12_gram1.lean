module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box12.Bounds

/-! # Gram checks for row 8145 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_12_gram1_run : box8145_12_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_12_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_12_gram0_left

private def box8145_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram0_left 0 0 5 6 (105492333117638) false).map Grid.toRows)
private def box8145_12_gram1_left : Option (Grid 12) := box8145_12_gram1_leftRows.map Grid.ofRows
private theorem box8145_12_gram1_left_eq : splitChild? row8145Orientation.signs box8145_12_gram0_left 0 0 5 6 (105492333117638) false = box8145_12_gram1_left := by decide +kernel

private def box8145_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram0_left 0 0 5 6 (105492333117638) true).map Grid.toRows)
private def box8145_12_gram1_right : Option (Grid 12) := box8145_12_gram1_rightRows.map Grid.ofRows
private theorem box8145_12_gram1_right_eq : splitChild? row8145Orientation.signs box8145_12_gram0_left 0 0 5 6 (105492333117638) true = box8145_12_gram1_right := by decide +kernel

private def box8145_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram1_left.bind (run row8145Orientation.signs 1 0x8165))).map Grid.toRows)
private def box8145_12_gram2_run0 : Option (Grid 12) := box8145_12_gram2_run0Rows.map Grid.ofRows
private theorem box8145_12_gram2_run0_eq : (box8145_12_gram1_left.bind (run row8145Orientation.signs 1 0x8165)) = box8145_12_gram2_run0 := by decide +kernel

private theorem box8145_12_gram2_run : box8145_12_gram1_left.bind (run row8145Orientation.signs 1 0x8165) = box8145_12_gram2_run0 :=
  box8145_12_gram2_run0_eq

private def box8145_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram2_run0 0 0 1 5 (-791826108512) false).map Grid.toRows)
private def box8145_12_gram2_left : Option (Grid 12) := box8145_12_gram2_leftRows.map Grid.ofRows
private theorem box8145_12_gram2_left_eq : splitChild? row8145Orientation.signs box8145_12_gram2_run0 0 0 1 5 (-791826108512) false = box8145_12_gram2_left := by decide +kernel

private def box8145_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram2_run0 0 0 1 5 (-791826108512) true).map Grid.toRows)
private def box8145_12_gram2_right : Option (Grid 12) := box8145_12_gram2_rightRows.map Grid.ofRows
private theorem box8145_12_gram2_right_eq : splitChild? row8145Orientation.signs box8145_12_gram2_run0 0 0 1 5 (-791826108512) true = box8145_12_gram2_right := by decide +kernel

private def box8145_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram2_left.bind (run row8145Orientation.signs 31 0xb85185415421b1a991a8a198b195a18421849154a452a15291428142514292514251542182a62184215486518241542182a6a26581652154546186516521))).map Grid.toRows)
private def box8145_12_gram3_run0 : Option (Grid 12) := box8145_12_gram3_run0Rows.map Grid.ofRows
private theorem box8145_12_gram3_run0_eq : (box8145_12_gram2_left.bind (run row8145Orientation.signs 31 0xb85185415421b1a991a8a198b195a18421849154a452a15291428142514292514251542182a62184215486518241542182a6a26581652154546186516521)) = box8145_12_gram3_run0 := by decide +kernel

private theorem box8145_12_gram3_run : box8145_12_gram2_left.bind (run row8145Orientation.signs 31 0xb85185415421b1a991a8a198b195a18421849154a452a15291428142514292514251542182a62184215486518241542182a6a26581652154546186516521) = box8145_12_gram3_run0 :=
  box8145_12_gram3_run0_eq

def box8145_12_gram3 : Tree 12 := .close 31 0xb85185415421b1a991a8a198b195a18421849154a452a15291428142514292514251542182a62184215486518241542182a6a26581652154546186516521
private theorem box8145_12_gram3_checked : box8145_12_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram3_run (by decide +kernel)

private def box8145_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram2_right.bind (run row8145Orientation.signs 1 0x5461))).map Grid.toRows)
private def box8145_12_gram4_run0 : Option (Grid 12) := box8145_12_gram4_run0Rows.map Grid.ofRows
private theorem box8145_12_gram4_run0_eq : (box8145_12_gram2_right.bind (run row8145Orientation.signs 1 0x5461)) = box8145_12_gram4_run0 := by decide +kernel

private theorem box8145_12_gram4_run : box8145_12_gram2_right.bind (run row8145Orientation.signs 1 0x5461) = box8145_12_gram4_run0 :=
  box8145_12_gram4_run0_eq

private def box8145_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram4_run0 0 0 4 5 (89281695145690) false).map Grid.toRows)
private def box8145_12_gram4_left : Option (Grid 12) := box8145_12_gram4_leftRows.map Grid.ofRows
private theorem box8145_12_gram4_left_eq : splitChild? row8145Orientation.signs box8145_12_gram4_run0 0 0 4 5 (89281695145690) false = box8145_12_gram4_left := by decide +kernel

private def box8145_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram4_run0 0 0 4 5 (89281695145690) true).map Grid.toRows)
private def box8145_12_gram4_right : Option (Grid 12) := box8145_12_gram4_rightRows.map Grid.ofRows
private theorem box8145_12_gram4_right_eq : splitChild? row8145Orientation.signs box8145_12_gram4_run0 0 0 4 5 (89281695145690) true = box8145_12_gram4_right := by decide +kernel

private theorem box8145_12_gram5_run : box8145_12_gram4_left.bind (run row8145Orientation.signs 0 0x0) = box8145_12_gram4_left :=
  run_from_zero row8145Orientation.signs 0 box8145_12_gram4_left

private def box8145_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram4_left 0 0 5 6 (66040247301048) false).map Grid.toRows)
private def box8145_12_gram5_left : Option (Grid 12) := box8145_12_gram5_leftRows.map Grid.ofRows
private theorem box8145_12_gram5_left_eq : splitChild? row8145Orientation.signs box8145_12_gram4_left 0 0 5 6 (66040247301048) false = box8145_12_gram5_left := by decide +kernel

private def box8145_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram4_left 0 0 5 6 (66040247301048) true).map Grid.toRows)
private def box8145_12_gram5_right : Option (Grid 12) := box8145_12_gram5_rightRows.map Grid.ofRows
private theorem box8145_12_gram5_right_eq : splitChild? row8145Orientation.signs box8145_12_gram4_left 0 0 5 6 (66040247301048) true = box8145_12_gram5_right := by decide +kernel

private def box8145_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram5_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_12_gram6_run0 : Option (Grid 12) := box8145_12_gram6_run0Rows.map Grid.ofRows
private theorem box8145_12_gram6_run0_eq : (box8145_12_gram5_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_12_gram6_run0 := by decide +kernel

private theorem box8145_12_gram6_run : box8145_12_gram5_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_12_gram6_run0 :=
  box8145_12_gram6_run0_eq

def box8145_12_gram6 : Tree 12 := .close 2 0xa652a265
private theorem box8145_12_gram6_checked : box8145_12_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram6_run (by decide +kernel)

private def box8145_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram5_right.bind (run row8145Orientation.signs 4 0xa4b8b465a2658654))).map Grid.toRows)
private def box8145_12_gram7_run0 : Option (Grid 12) := box8145_12_gram7_run0Rows.map Grid.ofRows
private theorem box8145_12_gram7_run0_eq : (box8145_12_gram5_right.bind (run row8145Orientation.signs 4 0xa4b8b465a2658654)) = box8145_12_gram7_run0 := by decide +kernel

private theorem box8145_12_gram7_run : box8145_12_gram5_right.bind (run row8145Orientation.signs 4 0xa4b8b465a2658654) = box8145_12_gram7_run0 :=
  box8145_12_gram7_run0_eq

private def box8145_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram7_run0 0 0 1 5 (34105236564346) false).map Grid.toRows)
private def box8145_12_gram7_left : Option (Grid 12) := box8145_12_gram7_leftRows.map Grid.ofRows
private theorem box8145_12_gram7_left_eq : splitChild? row8145Orientation.signs box8145_12_gram7_run0 0 0 1 5 (34105236564346) false = box8145_12_gram7_left := by decide +kernel

private def box8145_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram7_run0 0 0 1 5 (34105236564346) true).map Grid.toRows)
private def box8145_12_gram7_right : Option (Grid 12) := box8145_12_gram7_rightRows.map Grid.ofRows
private theorem box8145_12_gram7_right_eq : splitChild? row8145Orientation.signs box8145_12_gram7_run0 0 0 1 5 (34105236564346) true = box8145_12_gram7_right := by decide +kernel

private def box8145_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram7_left.bind (run row8145Orientation.signs 10 0x81a661848651854181a6a165a1848165a1528651))).map Grid.toRows)
private def box8145_12_gram8_run0 : Option (Grid 12) := box8145_12_gram8_run0Rows.map Grid.ofRows
private theorem box8145_12_gram8_run0_eq : (box8145_12_gram7_left.bind (run row8145Orientation.signs 10 0x81a661848651854181a6a165a1848165a1528651)) = box8145_12_gram8_run0 := by decide +kernel

private theorem box8145_12_gram8_run : box8145_12_gram7_left.bind (run row8145Orientation.signs 10 0x81a661848651854181a6a165a1848165a1528651) = box8145_12_gram8_run0 :=
  box8145_12_gram8_run0_eq

private def box8145_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram8_run0 0 0 4 5 (57934928315074) false).map Grid.toRows)
private def box8145_12_gram8_left : Option (Grid 12) := box8145_12_gram8_leftRows.map Grid.ofRows
private theorem box8145_12_gram8_left_eq : splitChild? row8145Orientation.signs box8145_12_gram8_run0 0 0 4 5 (57934928315074) false = box8145_12_gram8_left := by decide +kernel

private def box8145_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram8_run0 0 0 4 5 (57934928315074) true).map Grid.toRows)
private def box8145_12_gram8_right : Option (Grid 12) := box8145_12_gram8_rightRows.map Grid.ofRows
private theorem box8145_12_gram8_right_eq : splitChild? row8145Orientation.signs box8145_12_gram8_run0 0 0 4 5 (57934928315074) true = box8145_12_gram8_right := by decide +kernel

private def box8145_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram8_left.bind (run row8145Orientation.signs 17 0x51a6a18686a5a184618485618651854185a681a6a48686a5a1656184615486518541))).map Grid.toRows)
private def box8145_12_gram9_run0 : Option (Grid 12) := box8145_12_gram9_run0Rows.map Grid.ofRows
private theorem box8145_12_gram9_run0_eq : (box8145_12_gram8_left.bind (run row8145Orientation.signs 17 0x51a6a18686a5a184618485618651854185a681a6a48686a5a1656184615486518541)) = box8145_12_gram9_run0 := by decide +kernel

private theorem box8145_12_gram9_run : box8145_12_gram8_left.bind (run row8145Orientation.signs 17 0x51a6a18686a5a184618485618651854185a681a6a48686a5a1656184615486518541) = box8145_12_gram9_run0 :=
  box8145_12_gram9_run0_eq

def box8145_12_gram9 : Tree 12 := .close 17 0x51a6a18686a5a184618485618651854185a681a6a48686a5a1656184615486518541
private theorem box8145_12_gram9_checked : box8145_12_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram9_run (by decide +kernel)

private def box8145_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram8_right.bind (run row8145Orientation.signs 9 0x91a8a198a165a18491546154a45291426541))).map Grid.toRows)
private def box8145_12_gram10_run0 : Option (Grid 12) := box8145_12_gram10_run0Rows.map Grid.ofRows
private theorem box8145_12_gram10_run0_eq : (box8145_12_gram8_right.bind (run row8145Orientation.signs 9 0x91a8a198a165a18491546154a45291426541)) = box8145_12_gram10_run0 := by decide +kernel

private theorem box8145_12_gram10_run : box8145_12_gram8_right.bind (run row8145Orientation.signs 9 0x91a8a198a165a18491546154a45291426541) = box8145_12_gram10_run0 :=
  box8145_12_gram10_run0_eq

def box8145_12_gram10 : Tree 12 := .close 9 0x91a8a198a165a18491546154a45291426541
private theorem box8145_12_gram10_checked : box8145_12_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram10_run (by decide +kernel)

def box8145_12_gram8 : Tree 12 := .split 10 0x81a661848651854181a6a165a1848165a1528651 4 5 (57934928315074) box8145_12_gram9 box8145_12_gram10
private theorem box8145_12_gram8_checked : box8145_12_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram8_run box8145_12_gram8_left_eq box8145_12_gram8_right_eq box8145_12_gram9_checked box8145_12_gram10_checked

private def box8145_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram7_right.bind (run row8145Orientation.signs 4 0x4310a1658165a152))).map Grid.toRows)
private def box8145_12_gram11_run0 : Option (Grid 12) := box8145_12_gram11_run0Rows.map Grid.ofRows
private theorem box8145_12_gram11_run0_eq : (box8145_12_gram7_right.bind (run row8145Orientation.signs 4 0x4310a1658165a152)) = box8145_12_gram11_run0 := by decide +kernel

private theorem box8145_12_gram11_run : box8145_12_gram7_right.bind (run row8145Orientation.signs 4 0x4310a1658165a152) = box8145_12_gram11_run0 :=
  box8145_12_gram11_run0_eq

private def box8145_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram11_run0 0 0 4 5 (57934928315074) false).map Grid.toRows)
private def box8145_12_gram11_left : Option (Grid 12) := box8145_12_gram11_leftRows.map Grid.ofRows
private theorem box8145_12_gram11_left_eq : splitChild? row8145Orientation.signs box8145_12_gram11_run0 0 0 4 5 (57934928315074) false = box8145_12_gram11_left := by decide +kernel

private def box8145_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram11_run0 0 0 4 5 (57934928315074) true).map Grid.toRows)
private def box8145_12_gram11_right : Option (Grid 12) := box8145_12_gram11_rightRows.map Grid.ofRows
private theorem box8145_12_gram11_right_eq : splitChild? row8145Orientation.signs box8145_12_gram11_run0 0 0 4 5 (57934928315074) true = box8145_12_gram11_right := by decide +kernel

private def box8145_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram11_left.bind (run row8145Orientation.signs 32 0x8273724374827230321021847264704343828152834240518241432150212130321074b882a5b46521848541824121303210b59882a58165218486548254854182a581658654854186b98165965486548541))).map Grid.toRows)
private def box8145_12_gram12_run0 : Option (Grid 12) := box8145_12_gram12_run0Rows.map Grid.ofRows
private theorem box8145_12_gram12_run0_eq : (box8145_12_gram11_left.bind (run row8145Orientation.signs 32 0x8273724374827230321021847264704343828152834240518241432150212130321074b882a5b46521848541824121303210b59882a58165218486548254854182a581658654854186b98165965486548541)) = box8145_12_gram12_run0 := by decide +kernel

private def box8145_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram12_run0.bind (run row8145Orientation.signs 9 0x827372437482723032102184726470434382))).map Grid.toRows)
private def box8145_12_gram12_run32 : Option (Grid 12) := box8145_12_gram12_run32Rows.map Grid.ofRows
private theorem box8145_12_gram12_run32_eq : (box8145_12_gram12_run0.bind (run row8145Orientation.signs 9 0x827372437482723032102184726470434382)) = box8145_12_gram12_run32 := by decide +kernel

private theorem box8145_12_gram12_run : box8145_12_gram11_left.bind (run row8145Orientation.signs 41 0x8273724374827230321021847264704343828152834240518241432150212130321074b882a5b46521848541824121303210b59882a58165218486548254854182a581658654854186b98165965486548541) = box8145_12_gram12_run32 :=
  run_from_eq row8145Orientation.signs 32 9 0x8273724374827230321021847264704343828152834240518241432150212130321074b882a5b46521848541824121303210b59882a58165218486548254854182a581658654854186b98165965486548541 box8145_12_gram12_run0_eq (box8145_12_gram12_run32_eq)

def box8145_12_gram12 : Tree 12 := .close 41 0x8273724374827230321021847264704343828152834240518241432150212130321074b882a5b46521848541824121303210b59882a58165218486548254854182a581658654854186b98165965486548541
private theorem box8145_12_gram12_checked : box8145_12_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram12_run (by decide +kernel)

private def box8145_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram11_right.bind (run row8145Orientation.signs 32 0x7043749243929372974297327432703240517231932143215021723071302130321071a9a1842184819282919341703182a972a971a9a4b882a672a5b465a1847564925491542154a452))).map Grid.toRows)
private def box8145_12_gram13_run0 : Option (Grid 12) := box8145_12_gram13_run0Rows.map Grid.ofRows
private theorem box8145_12_gram13_run0_eq : (box8145_12_gram11_right.bind (run row8145Orientation.signs 32 0x7043749243929372974297327432703240517231932143215021723071302130321071a9a1842184819282919341703182a972a971a9a4b882a672a5b465a1847564925491542154a452)) = box8145_12_gram13_run0 := by decide +kernel

private def box8145_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram13_run0.bind (run row8145Orientation.signs 5 0x70437492439293729742))).map Grid.toRows)
private def box8145_12_gram13_run32 : Option (Grid 12) := box8145_12_gram13_run32Rows.map Grid.ofRows
private theorem box8145_12_gram13_run32_eq : (box8145_12_gram13_run0.bind (run row8145Orientation.signs 5 0x70437492439293729742)) = box8145_12_gram13_run32 := by decide +kernel

private theorem box8145_12_gram13_run : box8145_12_gram11_right.bind (run row8145Orientation.signs 37 0x7043749243929372974297327432703240517231932143215021723071302130321071a9a1842184819282919341703182a972a971a9a4b882a672a5b465a1847564925491542154a452) = box8145_12_gram13_run32 :=
  run_from_eq row8145Orientation.signs 32 5 0x7043749243929372974297327432703240517231932143215021723071302130321071a9a1842184819282919341703182a972a971a9a4b882a672a5b465a1847564925491542154a452 box8145_12_gram13_run0_eq (box8145_12_gram13_run32_eq)

def box8145_12_gram13 : Tree 12 := .close 37 0x7043749243929372974297327432703240517231932143215021723071302130321071a9a1842184819282919341703182a972a971a9a4b882a672a5b465a1847564925491542154a452
private theorem box8145_12_gram13_checked : box8145_12_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram13_run (by decide +kernel)

def box8145_12_gram11 : Tree 12 := .split 4 0x4310a1658165a152 4 5 (57934928315074) box8145_12_gram12 box8145_12_gram13
private theorem box8145_12_gram11_checked : box8145_12_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram11_run box8145_12_gram11_left_eq box8145_12_gram11_right_eq box8145_12_gram12_checked box8145_12_gram13_checked

def box8145_12_gram7 : Tree 12 := .split 4 0xa4b8b465a2658654 1 5 (34105236564346) box8145_12_gram8 box8145_12_gram11
private theorem box8145_12_gram7_checked : box8145_12_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram7_run box8145_12_gram7_left_eq box8145_12_gram7_right_eq box8145_12_gram8_checked box8145_12_gram11_checked

def box8145_12_gram5 : Tree 12 := .split 0 0x0 5 6 (66040247301048) box8145_12_gram6 box8145_12_gram7
private theorem box8145_12_gram5_checked : box8145_12_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram5_run box8145_12_gram5_left_eq box8145_12_gram5_right_eq box8145_12_gram6_checked box8145_12_gram7_checked

private def box8145_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram4_right.bind (run row8145Orientation.signs 32 0x90a1a0919051a19890a791548152a052914251429042504242517031542150212130321071a9a1842184a15281528542a4b882a6b465a26551648654825491542154a452))).map Grid.toRows)
private def box8145_12_gram14_run0 : Option (Grid 12) := box8145_12_gram14_run0Rows.map Grid.ofRows
private theorem box8145_12_gram14_run0_eq : (box8145_12_gram4_right.bind (run row8145Orientation.signs 32 0x90a1a0919051a19890a791548152a052914251429042504242517031542150212130321071a9a1842184a15281528542a4b882a6b465a26551648654825491542154a452)) = box8145_12_gram14_run0 := by decide +kernel

private def box8145_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram14_run0.bind (run row8145Orientation.signs 2 0x90a1a091))).map Grid.toRows)
private def box8145_12_gram14_run32 : Option (Grid 12) := box8145_12_gram14_run32Rows.map Grid.ofRows
private theorem box8145_12_gram14_run32_eq : (box8145_12_gram14_run0.bind (run row8145Orientation.signs 2 0x90a1a091)) = box8145_12_gram14_run32 := by decide +kernel

private theorem box8145_12_gram14_run : box8145_12_gram4_right.bind (run row8145Orientation.signs 34 0x90a1a0919051a19890a791548152a052914251429042504242517031542150212130321071a9a1842184a15281528542a4b882a6b465a26551648654825491542154a452) = box8145_12_gram14_run32 :=
  run_from_eq row8145Orientation.signs 32 2 0x90a1a0919051a19890a791548152a052914251429042504242517031542150212130321071a9a1842184a15281528542a4b882a6b465a26551648654825491542154a452 box8145_12_gram14_run0_eq (box8145_12_gram14_run32_eq)

def box8145_12_gram14 : Tree 12 := .close 34 0x90a1a0919051a19890a791548152a052914251429042504242517031542150212130321071a9a1842184a15281528542a4b882a6b465a26551648654825491542154a452
private theorem box8145_12_gram14_checked : box8145_12_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram14_run (by decide +kernel)

def box8145_12_gram4 : Tree 12 := .split 1 0x5461 4 5 (89281695145690) box8145_12_gram5 box8145_12_gram14
private theorem box8145_12_gram4_checked : box8145_12_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram4_run box8145_12_gram4_left_eq box8145_12_gram4_right_eq box8145_12_gram5_checked box8145_12_gram14_checked

def box8145_12_gram2 : Tree 12 := .split 1 0x8165 1 5 (-791826108512) box8145_12_gram3 box8145_12_gram4
private theorem box8145_12_gram2_checked : box8145_12_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram2_run box8145_12_gram2_left_eq box8145_12_gram2_right_eq box8145_12_gram3_checked box8145_12_gram4_checked

private def box8145_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram1_right.bind (run row8145Orientation.signs 32 0x7541712051a621a6547672a57465a265657476547254a152754170312140713051a65476a18421846574765482547154a15254617541703140212140713051a681b5a1842184b1547154a15265417031402151a681b5a1842184b1547154a152654151a681b5a184b154a152654182a651a681b5a18486548254b15454a681b5a195b194b1849164a25491545461a4b874b896a5b46575645164))).map Grid.toRows)
private def box8145_12_gram15_run0 : Option (Grid 12) := box8145_12_gram15_run0Rows.map Grid.ofRows
private theorem box8145_12_gram15_run0_eq : (box8145_12_gram1_right.bind (run row8145Orientation.signs 32 0x7541712051a621a6547672a57465a265657476547254a152754170312140713051a65476a18421846574765482547154a15254617541703140212140713051a681b5a1842184b1547154a15265417031402151a681b5a1842184b1547154a152654151a681b5a184b154a152654182a651a681b5a18486548254b15454a681b5a195b194b1849164a25491545461a4b874b896a5b46575645164)) = box8145_12_gram15_run0 := by decide +kernel

private def box8145_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram15_run0.bind (run row8145Orientation.signs 32 0x7541712051a621a6547672a57465a265657476547254a152754170312140713051a65476a18421846574765482547154a15254617541703140212140713051a681b5a1842184b1547154a15265417031402151a681b5a1842184))).map Grid.toRows)
private def box8145_12_gram15_run32 : Option (Grid 12) := box8145_12_gram15_run32Rows.map Grid.ofRows
private theorem box8145_12_gram15_run32_eq : (box8145_12_gram15_run0.bind (run row8145Orientation.signs 32 0x7541712051a621a6547672a57465a265657476547254a152754170312140713051a65476a18421846574765482547154a15254617541703140212140713051a681b5a1842184b1547154a15265417031402151a681b5a1842184)) = box8145_12_gram15_run32 := by decide +kernel

private def box8145_12_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram15_run32.bind (run row8145Orientation.signs 13 0x7541712051a621a6547672a57465a265657476547254a1527541))).map Grid.toRows)
private def box8145_12_gram15_run64 : Option (Grid 12) := box8145_12_gram15_run64Rows.map Grid.ofRows
private theorem box8145_12_gram15_run64_eq : (box8145_12_gram15_run32.bind (run row8145Orientation.signs 13 0x7541712051a621a6547672a57465a265657476547254a1527541)) = box8145_12_gram15_run64 := by decide +kernel

private theorem box8145_12_gram15_run : box8145_12_gram1_right.bind (run row8145Orientation.signs 77 0x7541712051a621a6547672a57465a265657476547254a152754170312140713051a65476a18421846574765482547154a15254617541703140212140713051a681b5a1842184b1547154a15265417031402151a681b5a1842184b1547154a152654151a681b5a184b154a152654182a651a681b5a18486548254b15454a681b5a195b194b1849164a25491545461a4b874b896a5b46575645164) = box8145_12_gram15_run64 :=
  run_from_eq row8145Orientation.signs 32 45 0x7541712051a621a6547672a57465a265657476547254a152754170312140713051a65476a18421846574765482547154a15254617541703140212140713051a681b5a1842184b1547154a15265417031402151a681b5a1842184b1547154a152654151a681b5a184b154a152654182a651a681b5a18486548254b15454a681b5a195b194b1849164a25491545461a4b874b896a5b46575645164 box8145_12_gram15_run0_eq (run_from_eq row8145Orientation.signs 32 13 0x7541712051a621a6547672a57465a265657476547254a152754170312140713051a65476a18421846574765482547154a15254617541703140212140713051a681b5a1842184b1547154a15265417031402151a681b5a1842184 box8145_12_gram15_run32_eq (box8145_12_gram15_run64_eq))

def box8145_12_gram15 : Tree 12 := .close 77 0x7541712051a621a6547672a57465a265657476547254a152754170312140713051a65476a18421846574765482547154a15254617541703140212140713051a681b5a1842184b1547154a15265417031402151a681b5a1842184b1547154a152654151a681b5a184b154a152654182a651a681b5a18486548254b15454a681b5a195b194b1849164a25491545461a4b874b896a5b46575645164
private theorem box8145_12_gram15_checked : box8145_12_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram15_run (by decide +kernel)

def box8145_12_gram1 : Tree 12 := .split 0 0x0 5 6 (105492333117638) box8145_12_gram2 box8145_12_gram15
theorem box8145_12_gram1_checked : box8145_12_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram1_run box8145_12_gram1_left_eq box8145_12_gram1_right_eq box8145_12_gram2_checked box8145_12_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

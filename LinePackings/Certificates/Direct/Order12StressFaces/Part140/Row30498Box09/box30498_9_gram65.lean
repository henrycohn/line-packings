module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds

/-! # Gram checks for row 30498 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_9_gram65_run : box30498_9_gram64_left.bind (run row30498Orientation.signs 0 0x0) = box30498_9_gram64_left :=
  run_from_zero row30498Orientation.signs 0 box30498_9_gram64_left

private def box30498_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram64_left 0 0 2 10 (-80539250930689) false).map Grid.toRows)
private def box30498_9_gram65_left : Option (Grid 12) := box30498_9_gram65_leftRows.map Grid.ofRows
private theorem box30498_9_gram65_left_eq : splitChild? row30498Orientation.signs box30498_9_gram64_left 0 0 2 10 (-80539250930689) false = box30498_9_gram65_left := by decide +kernel

private def box30498_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram64_left 0 0 2 10 (-80539250930689) true).map Grid.toRows)
private def box30498_9_gram65_right : Option (Grid 12) := box30498_9_gram65_rightRows.map Grid.ofRows
private theorem box30498_9_gram65_right_eq : splitChild? row30498Orientation.signs box30498_9_gram64_left 0 0 2 10 (-80539250930689) true = box30498_9_gram65_right := by decide +kernel

private def box30498_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram65_left.bind (run row30498Orientation.signs 4 0xb762b2a576a2a072))).map Grid.toRows)
private def box30498_9_gram66_run0 : Option (Grid 12) := box30498_9_gram66_run0Rows.map Grid.ofRows
private theorem box30498_9_gram66_run0_eq : (box30498_9_gram65_left.bind (run row30498Orientation.signs 4 0xb762b2a576a2a072)) = box30498_9_gram66_run0 := by decide +kernel

private theorem box30498_9_gram66_run : box30498_9_gram65_left.bind (run row30498Orientation.signs 4 0xb762b2a576a2a072) = box30498_9_gram66_run0 :=
  box30498_9_gram66_run0_eq

private def box30498_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram66_run0 0 0 5 10 (107406298048654) false).map Grid.toRows)
private def box30498_9_gram66_left : Option (Grid 12) := box30498_9_gram66_leftRows.map Grid.ofRows
private theorem box30498_9_gram66_left_eq : splitChild? row30498Orientation.signs box30498_9_gram66_run0 0 0 5 10 (107406298048654) false = box30498_9_gram66_left := by decide +kernel

private def box30498_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram66_run0 0 0 5 10 (107406298048654) true).map Grid.toRows)
private def box30498_9_gram66_right : Option (Grid 12) := box30498_9_gram66_rightRows.map Grid.ofRows
private theorem box30498_9_gram66_right_eq : splitChild? row30498Orientation.signs box30498_9_gram66_run0 0 0 5 10 (107406298048654) true = box30498_9_gram66_right := by decide +kernel

private def box30498_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram66_left.bind (run row30498Orientation.signs 2 0x95b7b7a5))).map Grid.toRows)
private def box30498_9_gram67_run0 : Option (Grid 12) := box30498_9_gram67_run0Rows.map Grid.ofRows
private theorem box30498_9_gram67_run0_eq : (box30498_9_gram66_left.bind (run row30498Orientation.signs 2 0x95b7b7a5)) = box30498_9_gram67_run0 := by decide +kernel

private theorem box30498_9_gram67_run : box30498_9_gram66_left.bind (run row30498Orientation.signs 2 0x95b7b7a5) = box30498_9_gram67_run0 :=
  box30498_9_gram67_run0_eq

private def box30498_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram67_run0 0 0 2 10 (-86261435337567) false).map Grid.toRows)
private def box30498_9_gram67_left : Option (Grid 12) := box30498_9_gram67_leftRows.map Grid.ofRows
private theorem box30498_9_gram67_left_eq : splitChild? row30498Orientation.signs box30498_9_gram67_run0 0 0 2 10 (-86261435337567) false = box30498_9_gram67_left := by decide +kernel

private def box30498_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram67_run0 0 0 2 10 (-86261435337567) true).map Grid.toRows)
private def box30498_9_gram67_right : Option (Grid 12) := box30498_9_gram67_rightRows.map Grid.ofRows
private theorem box30498_9_gram67_right_eq : splitChild? row30498Orientation.signs box30498_9_gram67_run0 0 0 2 10 (-86261435337567) true = box30498_9_gram67_right := by decide +kernel

private def box30498_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram67_left.bind (run row30498Orientation.signs 26 0x504154a242a640a664755471405171b0541040bab497a08260826072ba62b762b05250a8b2a582a576a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_9_gram68_run0 : Option (Grid 12) := box30498_9_gram68_run0Rows.map Grid.ofRows
private theorem box30498_9_gram68_run0_eq : (box30498_9_gram67_left.bind (run row30498Orientation.signs 26 0x504154a242a640a664755471405171b0541040bab497a08260826072ba62b762b05250a8b2a582a576a265a270a250a2a082a072)) = box30498_9_gram68_run0 := by decide +kernel

private theorem box30498_9_gram68_run : box30498_9_gram67_left.bind (run row30498Orientation.signs 26 0x504154a242a640a664755471405171b0541040bab497a08260826072ba62b762b05250a8b2a582a576a265a270a250a2a082a072) = box30498_9_gram68_run0 :=
  box30498_9_gram68_run0_eq

def box30498_9_gram68 : Tree 12 := .close 26 0x504154a242a640a664755471405171b0541040bab497a08260826072ba62b762b05250a8b2a582a576a265a270a250a2a082a072
private theorem box30498_9_gram68_checked : box30498_9_gram68.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram67_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram68_run (by decide +kernel)

private def box30498_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram67_right.bind (run row30498Orientation.signs 32 0x50a440515041549740a6978360529842a0424051504192ba95b7549740a684a59274a95497836052984254715041712092ba40a684a5719495749274a95484a2547171b064a042a02150712042a5b1759175b0524051504171b071502150541040a6647554a2b05250415410549742a640a664755471405171b07120541095b7549740a687a2b0a270a2a08260826072b7624051215092ba50a895b7549782a5a975647576a275a265a250a2a072ba62))).map Grid.toRows)
private def box30498_9_gram69_run0 : Option (Grid 12) := box30498_9_gram69_run0Rows.map Grid.ofRows
private theorem box30498_9_gram69_run0_eq : (box30498_9_gram67_right.bind (run row30498Orientation.signs 32 0x50a440515041549740a6978360529842a0424051504192ba95b7549740a684a59274a95497836052984254715041712092ba40a684a5719495749274a95484a2547171b064a042a02150712042a5b1759175b0524051504171b071502150541040a6647554a2b05250415410549742a640a664755471405171b07120541095b7549740a687a2b0a270a2a08260826072b7624051215092ba50a895b7549782a5a975647576a275a265a250a2a072ba62)) = box30498_9_gram69_run0 := by decide +kernel

private def box30498_9_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram69_run0.bind (run row30498Orientation.signs 32 0x50a440515041549740a6978360529842a0424051504192ba95b7549740a684a59274a95497836052984254715041712092ba40a684a5719495749274a95484a2547171b064a042a02150712042a5b1759175b0524051504171b071502150541040a6647554a2b05250415410549742a6))).map Grid.toRows)
private def box30498_9_gram69_run32 : Option (Grid 12) := box30498_9_gram69_run32Rows.map Grid.ofRows
private theorem box30498_9_gram69_run32_eq : (box30498_9_gram69_run0.bind (run row30498Orientation.signs 32 0x50a440515041549740a6978360529842a0424051504192ba95b7549740a684a59274a95497836052984254715041712092ba40a684a5719495749274a95484a2547171b064a042a02150712042a5b1759175b0524051504171b071502150541040a6647554a2b05250415410549742a6)) = box30498_9_gram69_run32 := by decide +kernel

private def box30498_9_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram69_run32.bind (run row30498Orientation.signs 24 0x50a440515041549740a6978360529842a0424051504192ba95b7549740a684a59274a954978360529842547150417120))).map Grid.toRows)
private def box30498_9_gram69_run64 : Option (Grid 12) := box30498_9_gram69_run64Rows.map Grid.ofRows
private theorem box30498_9_gram69_run64_eq : (box30498_9_gram69_run32.bind (run row30498Orientation.signs 24 0x50a440515041549740a6978360529842a0424051504192ba95b7549740a684a59274a954978360529842547150417120)) = box30498_9_gram69_run64 := by decide +kernel

private theorem box30498_9_gram69_run : box30498_9_gram67_right.bind (run row30498Orientation.signs 88 0x50a440515041549740a6978360529842a0424051504192ba95b7549740a684a59274a95497836052984254715041712092ba40a684a5719495749274a95484a2547171b064a042a02150712042a5b1759175b0524051504171b071502150541040a6647554a2b05250415410549742a640a664755471405171b07120541095b7549740a687a2b0a270a2a08260826072b7624051215092ba50a895b7549782a5a975647576a275a265a250a2a072ba62) = box30498_9_gram69_run64 :=
  run_from_eq row30498Orientation.signs 32 56 0x50a440515041549740a6978360529842a0424051504192ba95b7549740a684a59274a95497836052984254715041712092ba40a684a5719495749274a95484a2547171b064a042a02150712042a5b1759175b0524051504171b071502150541040a6647554a2b05250415410549742a640a664755471405171b07120541095b7549740a687a2b0a270a2a08260826072b7624051215092ba50a895b7549782a5a975647576a275a265a250a2a072ba62 box30498_9_gram69_run0_eq (run_from_eq row30498Orientation.signs 32 24 0x50a440515041549740a6978360529842a0424051504192ba95b7549740a684a59274a95497836052984254715041712092ba40a684a5719495749274a95484a2547171b064a042a02150712042a5b1759175b0524051504171b071502150541040a6647554a2b05250415410549742a6 box30498_9_gram69_run32_eq (box30498_9_gram69_run64_eq))

def box30498_9_gram69 : Tree 12 := .close 88 0x50a440515041549740a6978360529842a0424051504192ba95b7549740a684a59274a95497836052984254715041712092ba40a684a5719495749274a95484a2547171b064a042a02150712042a5b1759175b0524051504171b071502150541040a6647554a2b05250415410549742a640a664755471405171b07120541095b7549740a687a2b0a270a2a08260826072b7624051215092ba50a895b7549782a5a975647576a275a265a250a2a072ba62
private theorem box30498_9_gram69_checked : box30498_9_gram69.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram67_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram69_run (by decide +kernel)

def box30498_9_gram67 : Tree 12 := .split 2 0x95b7b7a5 2 10 (-86261435337567) box30498_9_gram68 box30498_9_gram69
private theorem box30498_9_gram67_checked : box30498_9_gram67.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram66_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram67_run box30498_9_gram67_left_eq box30498_9_gram67_right_eq box30498_9_gram68_checked box30498_9_gram69_checked

private def box30498_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram66_right.bind (run row30498Orientation.signs 23 0x60a4a042405154a242a642a56475547171b07120541040bab49770a2a082ba62b762b052405150a8b2a565a250a2))).map Grid.toRows)
private def box30498_9_gram70_run0 : Option (Grid 12) := box30498_9_gram70_run0Rows.map Grid.ofRows
private theorem box30498_9_gram70_run0_eq : (box30498_9_gram66_right.bind (run row30498Orientation.signs 23 0x60a4a042405154a242a642a56475547171b07120541040bab49770a2a082ba62b762b052405150a8b2a565a250a2)) = box30498_9_gram70_run0 := by decide +kernel

private theorem box30498_9_gram70_run : box30498_9_gram66_right.bind (run row30498Orientation.signs 23 0x60a4a042405154a242a642a56475547171b07120541040bab49770a2a082ba62b762b052405150a8b2a565a250a2) = box30498_9_gram70_run0 :=
  box30498_9_gram70_run0_eq

def box30498_9_gram70 : Tree 12 := .close 23 0x60a4a042405154a242a642a56475547171b07120541040bab49770a2a082ba62b762b052405150a8b2a565a250a2
private theorem box30498_9_gram70_checked : box30498_9_gram70.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram70_run (by decide +kernel)

def box30498_9_gram66 : Tree 12 := .split 4 0xb762b2a576a2a072 5 10 (107406298048654) box30498_9_gram67 box30498_9_gram70
private theorem box30498_9_gram66_checked : box30498_9_gram66.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram65_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram66_run box30498_9_gram66_left_eq box30498_9_gram66_right_eq box30498_9_gram67_checked box30498_9_gram70_checked

private theorem box30498_9_gram71_run : box30498_9_gram65_right.bind (run row30498Orientation.signs 0 0x0) = box30498_9_gram65_right :=
  run_from_zero row30498Orientation.signs 0 box30498_9_gram65_right

private def box30498_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram65_right 0 0 5 10 (107406298048654) false).map Grid.toRows)
private def box30498_9_gram71_left : Option (Grid 12) := box30498_9_gram71_leftRows.map Grid.ofRows
private theorem box30498_9_gram71_left_eq : splitChild? row30498Orientation.signs box30498_9_gram65_right 0 0 5 10 (107406298048654) false = box30498_9_gram71_left := by decide +kernel

private def box30498_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram65_right 0 0 5 10 (107406298048654) true).map Grid.toRows)
private def box30498_9_gram71_right : Option (Grid 12) := box30498_9_gram71_rightRows.map Grid.ofRows
private theorem box30498_9_gram71_right_eq : splitChild? row30498Orientation.signs box30498_9_gram65_right 0 0 5 10 (107406298048654) true = box30498_9_gram71_right := by decide +kernel

private def box30498_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram71_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2))).map Grid.toRows)
private def box30498_9_gram72_run0 : Option (Grid 12) := box30498_9_gram72_run0Rows.map Grid.ofRows
private theorem box30498_9_gram72_run0_eq : (box30498_9_gram71_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2)) = box30498_9_gram72_run0 := by decide +kernel

private theorem box30498_9_gram72_run : box30498_9_gram71_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2) = box30498_9_gram72_run0 :=
  box30498_9_gram72_run0_eq

private def box30498_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram72_run0 0 0 2 10 (-74817066523812) false).map Grid.toRows)
private def box30498_9_gram72_left : Option (Grid 12) := box30498_9_gram72_leftRows.map Grid.ofRows
private theorem box30498_9_gram72_left_eq : splitChild? row30498Orientation.signs box30498_9_gram72_run0 0 0 2 10 (-74817066523812) false = box30498_9_gram72_left := by decide +kernel

private def box30498_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram72_run0 0 0 2 10 (-74817066523812) true).map Grid.toRows)
private def box30498_9_gram72_right : Option (Grid 12) := box30498_9_gram72_rightRows.map Grid.ofRows
private theorem box30498_9_gram72_right_eq : splitChild? row30498Orientation.signs box30498_9_gram72_run0 0 0 2 10 (-74817066523812) true = box30498_9_gram72_right := by decide +kernel

private def box30498_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram72_left.bind (run row30498Orientation.signs 29 0x91757194917571949175719491757194917571b07120405121505497807387a2b0a270a250a2a082ba6295b782a5b765b26576a275a265a2a072))).map Grid.toRows)
private def box30498_9_gram73_run0 : Option (Grid 12) := box30498_9_gram73_run0Rows.map Grid.ofRows
private theorem box30498_9_gram73_run0_eq : (box30498_9_gram72_left.bind (run row30498Orientation.signs 29 0x91757194917571949175719491757194917571b07120405121505497807387a2b0a270a250a2a082ba6295b782a5b765b26576a275a265a2a072)) = box30498_9_gram73_run0 := by decide +kernel

private theorem box30498_9_gram73_run : box30498_9_gram72_left.bind (run row30498Orientation.signs 29 0x91757194917571949175719491757194917571b07120405121505497807387a2b0a270a250a2a082ba6295b782a5b765b26576a275a265a2a072) = box30498_9_gram73_run0 :=
  box30498_9_gram73_run0_eq

private def box30498_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram73_run0 0 0 5 10 (103255701504600) false).map Grid.toRows)
private def box30498_9_gram73_left : Option (Grid 12) := box30498_9_gram73_leftRows.map Grid.ofRows
private theorem box30498_9_gram73_left_eq : splitChild? row30498Orientation.signs box30498_9_gram73_run0 0 0 5 10 (103255701504600) false = box30498_9_gram73_left := by decide +kernel

private def box30498_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram73_run0 0 0 5 10 (103255701504600) true).map Grid.toRows)
private def box30498_9_gram73_right : Option (Grid 12) := box30498_9_gram73_rightRows.map Grid.ofRows
private theorem box30498_9_gram73_right_eq : splitChild? row30498Orientation.signs box30498_9_gram73_run0 0 0 5 10 (103255701504600) true = box30498_9_gram73_right := by decide +kernel

private def box30498_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram73_left.bind (run row30498Orientation.signs 32 0xa042405142a050a842a5a082a0425471405142807120549742a684a571a56475a1757194807350a2a08254714051a1b071502150541040ba95b754b7b497b7a587a582a59175b765719475a265a250a2))).map Grid.toRows)
private def box30498_9_gram74_run0 : Option (Grid 12) := box30498_9_gram74_run0Rows.map Grid.ofRows
private theorem box30498_9_gram74_run0_eq : (box30498_9_gram73_left.bind (run row30498Orientation.signs 32 0xa042405142a050a842a5a082a0425471405142807120549742a684a571a56475a1757194807350a2a08254714051a1b071502150541040ba95b754b7b497b7a587a582a59175b765719475a265a250a2)) = box30498_9_gram74_run0 := by decide +kernel

private def box30498_9_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram74_run0.bind (run row30498Orientation.signs 8 0xa042405142a050a842a5a082a0425471))).map Grid.toRows)
private def box30498_9_gram74_run32 : Option (Grid 12) := box30498_9_gram74_run32Rows.map Grid.ofRows
private theorem box30498_9_gram74_run32_eq : (box30498_9_gram74_run0.bind (run row30498Orientation.signs 8 0xa042405142a050a842a5a082a0425471)) = box30498_9_gram74_run32 := by decide +kernel

private theorem box30498_9_gram74_run : box30498_9_gram73_left.bind (run row30498Orientation.signs 40 0xa042405142a050a842a5a082a0425471405142807120549742a684a571a56475a1757194807350a2a08254714051a1b071502150541040ba95b754b7b497b7a587a582a59175b765719475a265a250a2) = box30498_9_gram74_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0xa042405142a050a842a5a082a0425471405142807120549742a684a571a56475a1757194807350a2a08254714051a1b071502150541040ba95b754b7b497b7a587a582a59175b765719475a265a250a2 box30498_9_gram74_run0_eq (box30498_9_gram74_run32_eq)

def box30498_9_gram74 : Tree 12 := .close 40 0xa042405142a050a842a5a082a0425471405142807120549742a684a571a56475a1757194807350a2a08254714051a1b071502150541040ba95b754b7b497b7a587a582a59175b765719475a265a250a2
private theorem box30498_9_gram74_checked : box30498_9_gram74.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram73_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram74_run (by decide +kernel)

private def box30498_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram73_right.bind (run row30498Orientation.signs 32 0x504150a854979783985340a29842a042405184a042a0428092ba53a892b640a6a9759675a37564a250a2a082605240515041428053a8549742a640a684a56475a375807350a2a082608254714051541040ba53a895b7b4975497a387b7a587a582a5ba75b765b26575a265a250a2))).map Grid.toRows)
private def box30498_9_gram75_run0 : Option (Grid 12) := box30498_9_gram75_run0Rows.map Grid.ofRows
private theorem box30498_9_gram75_run0_eq : (box30498_9_gram73_right.bind (run row30498Orientation.signs 32 0x504150a854979783985340a29842a042405184a042a0428092ba53a892b640a6a9759675a37564a250a2a082605240515041428053a8549742a640a684a56475a375807350a2a082608254714051541040ba53a895b7b4975497a387b7a587a582a5ba75b765b26575a265a250a2)) = box30498_9_gram75_run0 := by decide +kernel

private def box30498_9_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram75_run0.bind (run row30498Orientation.signs 23 0x504150a854979783985340a29842a042405184a042a0428092ba53a892b640a6a9759675a37564a250a2a0826052))).map Grid.toRows)
private def box30498_9_gram75_run32 : Option (Grid 12) := box30498_9_gram75_run32Rows.map Grid.ofRows
private theorem box30498_9_gram75_run32_eq : (box30498_9_gram75_run0.bind (run row30498Orientation.signs 23 0x504150a854979783985340a29842a042405184a042a0428092ba53a892b640a6a9759675a37564a250a2a0826052)) = box30498_9_gram75_run32 := by decide +kernel

private theorem box30498_9_gram75_run : box30498_9_gram73_right.bind (run row30498Orientation.signs 55 0x504150a854979783985340a29842a042405184a042a0428092ba53a892b640a6a9759675a37564a250a2a082605240515041428053a8549742a640a684a56475a375807350a2a082608254714051541040ba53a895b7b4975497a387b7a587a582a5ba75b765b26575a265a250a2) = box30498_9_gram75_run32 :=
  run_from_eq row30498Orientation.signs 32 23 0x504150a854979783985340a29842a042405184a042a0428092ba53a892b640a6a9759675a37564a250a2a082605240515041428053a8549742a640a684a56475a375807350a2a082608254714051541040ba53a895b7b4975497a387b7a587a582a5ba75b765b26575a265a250a2 box30498_9_gram75_run0_eq (box30498_9_gram75_run32_eq)

def box30498_9_gram75 : Tree 12 := .close 55 0x504150a854979783985340a29842a042405184a042a0428092ba53a892b640a6a9759675a37564a250a2a082605240515041428053a8549742a640a684a56475a375807350a2a082608254714051541040ba53a895b7b4975497a387b7a587a582a5ba75b765b26575a265a250a2
private theorem box30498_9_gram75_checked : box30498_9_gram75.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram73_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram75_run (by decide +kernel)

def box30498_9_gram73 : Tree 12 := .split 29 0x91757194917571949175719491757194917571b07120405121505497807387a2b0a270a250a2a082ba6295b782a5b765b26576a275a265a2a072 5 10 (103255701504600) box30498_9_gram74 box30498_9_gram75
private theorem box30498_9_gram73_checked : box30498_9_gram73.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram72_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram73_run box30498_9_gram73_left_eq box30498_9_gram73_right_eq box30498_9_gram74_checked box30498_9_gram75_checked

private def box30498_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram72_right.bind (run row30498Orientation.signs 32 0x92ba53a8a942428092baa3752175719484a2a942428092ba53a8a3759175719484a2a9424280712053a8a3759175719484a2428053a8a3759175719484a2428053a8a3759175719484a2428084a2428053a842a684a56475a37591755471405171b021507120541040ba53a850a2a08240512150549792b69675a375807387a2b0a270a250a2a08292ba53a895b7b49792b682a5ba75a9759675b765b265807387a276a275a265a2))).map Grid.toRows)
private def box30498_9_gram76_run0 : Option (Grid 12) := box30498_9_gram76_run0Rows.map Grid.ofRows
private theorem box30498_9_gram76_run0_eq : (box30498_9_gram72_right.bind (run row30498Orientation.signs 32 0x92ba53a8a942428092baa3752175719484a2a942428092ba53a8a3759175719484a2a9424280712053a8a3759175719484a2428053a8a3759175719484a2428053a8a3759175719484a2428084a2428053a842a684a56475a37591755471405171b021507120541040ba53a850a2a08240512150549792b69675a375807387a2b0a270a250a2a08292ba53a895b7b49792b682a5ba75a9759675b765b265807387a276a275a265a2)) = box30498_9_gram76_run0 := by decide +kernel

private def box30498_9_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram76_run0.bind (run row30498Orientation.signs 32 0x92ba53a8a942428092baa3752175719484a2a942428092ba53a8a3759175719484a2a9424280712053a8a3759175719484a2428053a8a3759175719484a2428053a8a3759175719484a2428084a2428053a842a684a56475a37591755471405171b0215071205410))).map Grid.toRows)
private def box30498_9_gram76_run32 : Option (Grid 12) := box30498_9_gram76_run32Rows.map Grid.ofRows
private theorem box30498_9_gram76_run32_eq : (box30498_9_gram76_run0.bind (run row30498Orientation.signs 32 0x92ba53a8a942428092baa3752175719484a2a942428092ba53a8a3759175719484a2a9424280712053a8a3759175719484a2428053a8a3759175719484a2428053a8a3759175719484a2428084a2428053a842a684a56475a37591755471405171b0215071205410)) = box30498_9_gram76_run32 := by decide +kernel

private def box30498_9_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram76_run32.bind (run row30498Orientation.signs 20 0x92ba53a8a942428092baa3752175719484a2a942428092ba53a8a3759175719484a2a94242807120))).map Grid.toRows)
private def box30498_9_gram76_run64 : Option (Grid 12) := box30498_9_gram76_run64Rows.map Grid.ofRows
private theorem box30498_9_gram76_run64_eq : (box30498_9_gram76_run32.bind (run row30498Orientation.signs 20 0x92ba53a8a942428092baa3752175719484a2a942428092ba53a8a3759175719484a2a94242807120)) = box30498_9_gram76_run64 := by decide +kernel

private theorem box30498_9_gram76_run : box30498_9_gram72_right.bind (run row30498Orientation.signs 84 0x92ba53a8a942428092baa3752175719484a2a942428092ba53a8a3759175719484a2a9424280712053a8a3759175719484a2428053a8a3759175719484a2428053a8a3759175719484a2428084a2428053a842a684a56475a37591755471405171b021507120541040ba53a850a2a08240512150549792b69675a375807387a2b0a270a250a2a08292ba53a895b7b49792b682a5ba75a9759675b765b265807387a276a275a265a2) = box30498_9_gram76_run64 :=
  run_from_eq row30498Orientation.signs 32 52 0x92ba53a8a942428092baa3752175719484a2a942428092ba53a8a3759175719484a2a9424280712053a8a3759175719484a2428053a8a3759175719484a2428053a8a3759175719484a2428084a2428053a842a684a56475a37591755471405171b021507120541040ba53a850a2a08240512150549792b69675a375807387a2b0a270a250a2a08292ba53a895b7b49792b682a5ba75a9759675b765b265807387a276a275a265a2 box30498_9_gram76_run0_eq (run_from_eq row30498Orientation.signs 32 20 0x92ba53a8a942428092baa3752175719484a2a942428092ba53a8a3759175719484a2a9424280712053a8a3759175719484a2428053a8a3759175719484a2428053a8a3759175719484a2428084a2428053a842a684a56475a37591755471405171b0215071205410 box30498_9_gram76_run32_eq (box30498_9_gram76_run64_eq))

private def box30498_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram76_run64 0 0 5 10 (103255701504600) false).map Grid.toRows)
private def box30498_9_gram76_left : Option (Grid 12) := box30498_9_gram76_leftRows.map Grid.ofRows
private theorem box30498_9_gram76_left_eq : splitChild? row30498Orientation.signs box30498_9_gram76_run64 0 0 5 10 (103255701504600) false = box30498_9_gram76_left := by decide +kernel

private def box30498_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram76_run64 0 0 5 10 (103255701504600) true).map Grid.toRows)
private def box30498_9_gram76_right : Option (Grid 12) := box30498_9_gram76_rightRows.map Grid.ofRows
private theorem box30498_9_gram76_right_eq : splitChild? row30498Orientation.signs box30498_9_gram76_run64 0 0 5 10 (103255701504600) true = box30498_9_gram76_right := by decide +kernel

private def box30498_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram76_left.bind (run row30498Orientation.signs 32 0xa05454a240a2a082a042405150414280549742a540a597838073985384a270a250a2a08298425471405150414280712092ba53a895b754b7b49787a582a542a5ba75a975b475a3752175b765b265927475a265a284a24082a94254717120))).map Grid.toRows)
private def box30498_9_gram77_run0 : Option (Grid 12) := box30498_9_gram77_run0Rows.map Grid.ofRows
private theorem box30498_9_gram77_run0_eq : (box30498_9_gram76_left.bind (run row30498Orientation.signs 32 0xa05454a240a2a082a042405150414280549742a540a597838073985384a270a250a2a08298425471405150414280712092ba53a895b754b7b49787a582a542a5ba75a975b475a3752175b765b265927475a265a284a24082a94254717120)) = box30498_9_gram77_run0 := by decide +kernel

private def box30498_9_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram77_run0.bind (run row30498Orientation.signs 15 0xa05454a240a2a082a042405150414280549742a540a597838073985384a2))).map Grid.toRows)
private def box30498_9_gram77_run32 : Option (Grid 12) := box30498_9_gram77_run32Rows.map Grid.ofRows
private theorem box30498_9_gram77_run32_eq : (box30498_9_gram77_run0.bind (run row30498Orientation.signs 15 0xa05454a240a2a082a042405150414280549742a540a597838073985384a2)) = box30498_9_gram77_run32 := by decide +kernel

private theorem box30498_9_gram77_run : box30498_9_gram76_left.bind (run row30498Orientation.signs 47 0xa05454a240a2a082a042405150414280549742a540a597838073985384a270a250a2a08298425471405150414280712092ba53a895b754b7b49787a582a542a5ba75a975b475a3752175b765b265927475a265a284a24082a94254717120) = box30498_9_gram77_run32 :=
  run_from_eq row30498Orientation.signs 32 15 0xa05454a240a2a082a042405150414280549742a540a597838073985384a270a250a2a08298425471405150414280712092ba53a895b754b7b49787a582a542a5ba75a975b475a3752175b765b265927475a265a284a24082a94254717120 box30498_9_gram77_run0_eq (box30498_9_gram77_run32_eq)

def box30498_9_gram77 : Tree 12 := .close 47 0xa05454a240a2a082a042405150414280549742a540a597838073985384a270a250a2a08298425471405150414280712092ba53a895b754b7b49787a582a542a5ba75a975b475a3752175b765b265927475a265a284a24082a94254717120
private theorem box30498_9_gram77_checked : box30498_9_gram77.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram76_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram77_run (by decide +kernel)

private def box30498_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram76_right.bind (run row30498Orientation.signs 32 0xba40b49797839853a082b0529842a04240515041428092ba53a85497a37592748073975384a250a2a0824082a9424051428092ba53a895b75497a38787a582a5ba75a375b765b26575a265a284a250a2))).map Grid.toRows)
private def box30498_9_gram78_run0 : Option (Grid 12) := box30498_9_gram78_run0Rows.map Grid.ofRows
private theorem box30498_9_gram78_run0_eq : (box30498_9_gram76_right.bind (run row30498Orientation.signs 32 0xba40b49797839853a082b0529842a04240515041428092ba53a85497a37592748073975384a250a2a0824082a9424051428092ba53a895b75497a38787a582a5ba75a375b765b26575a265a284a250a2)) = box30498_9_gram78_run0 := by decide +kernel

private def box30498_9_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram78_run0.bind (run row30498Orientation.signs 8 0xba40b49797839853a082b0529842a042))).map Grid.toRows)
private def box30498_9_gram78_run32 : Option (Grid 12) := box30498_9_gram78_run32Rows.map Grid.ofRows
private theorem box30498_9_gram78_run32_eq : (box30498_9_gram78_run0.bind (run row30498Orientation.signs 8 0xba40b49797839853a082b0529842a042)) = box30498_9_gram78_run32 := by decide +kernel

private theorem box30498_9_gram78_run : box30498_9_gram76_right.bind (run row30498Orientation.signs 40 0xba40b49797839853a082b0529842a04240515041428092ba53a85497a37592748073975384a250a2a0824082a9424051428092ba53a895b75497a38787a582a5ba75a375b765b26575a265a284a250a2) = box30498_9_gram78_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0xba40b49797839853a082b0529842a04240515041428092ba53a85497a37592748073975384a250a2a0824082a9424051428092ba53a895b75497a38787a582a5ba75a375b765b26575a265a284a250a2 box30498_9_gram78_run0_eq (box30498_9_gram78_run32_eq)

def box30498_9_gram78 : Tree 12 := .close 40 0xba40b49797839853a082b0529842a04240515041428092ba53a85497a37592748073975384a250a2a0824082a9424051428092ba53a895b75497a38787a582a5ba75a375b765b26575a265a284a250a2
private theorem box30498_9_gram78_checked : box30498_9_gram78.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram78_run (by decide +kernel)

def box30498_9_gram76 : Tree 12 := .split 84 0x92ba53a8a942428092baa3752175719484a2a942428092ba53a8a3759175719484a2a9424280712053a8a3759175719484a2428053a8a3759175719484a2428053a8a3759175719484a2428084a2428053a842a684a56475a37591755471405171b021507120541040ba53a850a2a08240512150549792b69675a375807387a2b0a270a250a2a08292ba53a895b7b49792b682a5ba75a9759675b765b265807387a276a275a265a2 5 10 (103255701504600) box30498_9_gram77 box30498_9_gram78
private theorem box30498_9_gram76_checked : box30498_9_gram76.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram76_run box30498_9_gram76_left_eq box30498_9_gram76_right_eq box30498_9_gram77_checked box30498_9_gram78_checked

def box30498_9_gram72 : Tree 12 := .split 4 0xb76265a7b2a575a2 2 10 (-74817066523812) box30498_9_gram73 box30498_9_gram76
private theorem box30498_9_gram72_checked : box30498_9_gram72.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram71_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram72_run box30498_9_gram72_left_eq box30498_9_gram72_right_eq box30498_9_gram73_checked box30498_9_gram76_checked

private def box30498_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram71_right.bind (run row30498Orientation.signs 4 0x75a887a2b7a582a5))).map Grid.toRows)
private def box30498_9_gram79_run0 : Option (Grid 12) := box30498_9_gram79_run0Rows.map Grid.ofRows
private theorem box30498_9_gram79_run0_eq : (box30498_9_gram71_right.bind (run row30498Orientation.signs 4 0x75a887a2b7a582a5)) = box30498_9_gram79_run0 := by decide +kernel

private theorem box30498_9_gram79_run : box30498_9_gram71_right.bind (run row30498Orientation.signs 4 0x75a887a2b7a582a5) = box30498_9_gram79_run0 :=
  box30498_9_gram79_run0_eq

private def box30498_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram79_run0 0 0 2 10 (-74817066523812) false).map Grid.toRows)
private def box30498_9_gram79_left : Option (Grid 12) := box30498_9_gram79_leftRows.map Grid.ofRows
private theorem box30498_9_gram79_left_eq : splitChild? row30498Orientation.signs box30498_9_gram79_run0 0 0 2 10 (-74817066523812) false = box30498_9_gram79_left := by decide +kernel

private def box30498_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram79_run0 0 0 2 10 (-74817066523812) true).map Grid.toRows)
private def box30498_9_gram79_right : Option (Grid 12) := box30498_9_gram79_rightRows.map Grid.ofRows
private theorem box30498_9_gram79_right_eq : splitChild? row30498Orientation.signs box30498_9_gram79_run0 0 0 2 10 (-74817066523812) true = box30498_9_gram79_right := by decide +kernel

private def box30498_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram79_left.bind (run row30498Orientation.signs 32 0x504150a854b7b49740a6b475978374a260a29842a0425471405142a092ba50a8927484a2a942a04242a0428071504051504154a292b642a640a684a596756475547171b07120541095b740a664758073b0a270a2a08260826072ba62b762b052405150a865a754a787a5b2a576a275a265a250a2a072))).map Grid.toRows)
private def box30498_9_gram80_run0 : Option (Grid 12) := box30498_9_gram80_run0Rows.map Grid.ofRows
private theorem box30498_9_gram80_run0_eq : (box30498_9_gram79_left.bind (run row30498Orientation.signs 32 0x504150a854b7b49740a6b475978374a260a29842a0425471405142a092ba50a8927484a2a942a04242a0428071504051504154a292b642a640a684a596756475547171b07120541095b740a664758073b0a270a2a08260826072ba62b762b052405150a865a754a787a5b2a576a275a265a250a2a072)) = box30498_9_gram80_run0 := by decide +kernel

private def box30498_9_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram80_run0.bind (run row30498Orientation.signs 27 0x504150a854b7b49740a6b475978374a260a29842a0425471405142a092ba50a8927484a2a942a04242a0428071504051504154a292b6))).map Grid.toRows)
private def box30498_9_gram80_run32 : Option (Grid 12) := box30498_9_gram80_run32Rows.map Grid.ofRows
private theorem box30498_9_gram80_run32_eq : (box30498_9_gram80_run0.bind (run row30498Orientation.signs 27 0x504150a854b7b49740a6b475978374a260a29842a0425471405142a092ba50a8927484a2a942a04242a0428071504051504154a292b6)) = box30498_9_gram80_run32 := by decide +kernel

private theorem box30498_9_gram80_run : box30498_9_gram79_left.bind (run row30498Orientation.signs 59 0x504150a854b7b49740a6b475978374a260a29842a0425471405142a092ba50a8927484a2a942a04242a0428071504051504154a292b642a640a684a596756475547171b07120541095b740a664758073b0a270a2a08260826072ba62b762b052405150a865a754a787a5b2a576a275a265a250a2a072) = box30498_9_gram80_run32 :=
  run_from_eq row30498Orientation.signs 32 27 0x504150a854b7b49740a6b475978374a260a29842a0425471405142a092ba50a8927484a2a942a04242a0428071504051504154a292b642a640a684a596756475547171b07120541095b740a664758073b0a270a2a08260826072ba62b762b052405150a865a754a787a5b2a576a275a265a250a2a072 box30498_9_gram80_run0_eq (box30498_9_gram80_run32_eq)

def box30498_9_gram80 : Tree 12 := .close 59 0x504150a854b7b49740a6b475978374a260a29842a0425471405142a092ba50a8927484a2a942a04242a0428071504051504154a292b642a640a684a596756475547171b07120541095b740a664758073b0a270a2a08260826072ba62b762b052405150a865a754a787a5b2a576a275a265a250a2a072
private theorem box30498_9_gram80_checked : box30498_9_gram80.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram79_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram80_run (by decide +kernel)

private def box30498_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram79_right.bind (run row30498Orientation.signs 22 0x53a8a37553a8a37553a8a37553a8a37553a8a37553a8a37553a8b762a375b265807387a253a865a776a275a2))).map Grid.toRows)
private def box30498_9_gram81_run0 : Option (Grid 12) := box30498_9_gram81_run0Rows.map Grid.ofRows
private theorem box30498_9_gram81_run0_eq : (box30498_9_gram79_right.bind (run row30498Orientation.signs 22 0x53a8a37553a8a37553a8a37553a8a37553a8a37553a8a37553a8b762a375b265807387a253a865a776a275a2)) = box30498_9_gram81_run0 := by decide +kernel

private theorem box30498_9_gram81_run : box30498_9_gram79_right.bind (run row30498Orientation.signs 22 0x53a8a37553a8a37553a8a37553a8a37553a8a37553a8a37553a8b762a375b265807387a253a865a776a275a2) = box30498_9_gram81_run0 :=
  box30498_9_gram81_run0_eq

private def box30498_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram81_run0 0 0 5 10 (111556894592708) false).map Grid.toRows)
private def box30498_9_gram81_left : Option (Grid 12) := box30498_9_gram81_leftRows.map Grid.ofRows
private theorem box30498_9_gram81_left_eq : splitChild? row30498Orientation.signs box30498_9_gram81_run0 0 0 5 10 (111556894592708) false = box30498_9_gram81_left := by decide +kernel

private def box30498_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram81_run0 0 0 5 10 (111556894592708) true).map Grid.toRows)
private def box30498_9_gram81_right : Option (Grid 12) := box30498_9_gram81_rightRows.map Grid.ofRows
private theorem box30498_9_gram81_right_eq : splitChild? row30498Orientation.signs box30498_9_gram81_run0 0 0 5 10 (111556894592708) true = box30498_9_gram81_right := by decide +kernel

private def box30498_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram81_left.bind (run row30498Orientation.signs 32 0x50b660b5b0a450a450a240a2a042405142a04280b497549742a640a684a56475975350a2a08254714051712053a895b754972185a37580739753b0a270a250a2a08253a895b787a582a581a5ba75a375b765b26575a265a2))).map Grid.toRows)
private def box30498_9_gram82_run0 : Option (Grid 12) := box30498_9_gram82_run0Rows.map Grid.ofRows
private theorem box30498_9_gram82_run0_eq : (box30498_9_gram81_left.bind (run row30498Orientation.signs 32 0x50b660b5b0a450a450a240a2a042405142a04280b497549742a640a684a56475975350a2a08254714051712053a895b754972185a37580739753b0a270a250a2a08253a895b787a582a581a5ba75a375b765b26575a265a2)) = box30498_9_gram82_run0 := by decide +kernel

private def box30498_9_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram82_run0.bind (run row30498Orientation.signs 12 0x50b660b5b0a450a450a240a2a042405142a04280b4975497))).map Grid.toRows)
private def box30498_9_gram82_run32 : Option (Grid 12) := box30498_9_gram82_run32Rows.map Grid.ofRows
private theorem box30498_9_gram82_run32_eq : (box30498_9_gram82_run0.bind (run row30498Orientation.signs 12 0x50b660b5b0a450a450a240a2a042405142a04280b4975497)) = box30498_9_gram82_run32 := by decide +kernel

private theorem box30498_9_gram82_run : box30498_9_gram81_left.bind (run row30498Orientation.signs 44 0x50b660b5b0a450a450a240a2a042405142a04280b497549742a640a684a56475975350a2a08254714051712053a895b754972185a37580739753b0a270a250a2a08253a895b787a582a581a5ba75a375b765b26575a265a2) = box30498_9_gram82_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0x50b660b5b0a450a450a240a2a042405142a04280b497549742a640a684a56475975350a2a08254714051712053a895b754972185a37580739753b0a270a250a2a08253a895b787a582a581a5ba75a375b765b26575a265a2 box30498_9_gram82_run0_eq (box30498_9_gram82_run32_eq)

def box30498_9_gram82 : Tree 12 := .close 44 0x50b660b5b0a450a450a240a2a042405142a04280b497549742a640a684a56475975350a2a08254714051712053a895b754972185a37580739753b0a270a250a2a08253a895b787a582a581a5ba75a375b765b26575a265a2
private theorem box30498_9_gram82_checked : box30498_9_gram82.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram81_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram82_run (by decide +kernel)

private def box30498_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram81_right.bind (run row30498Orientation.signs 32 0x504140212150214050a8549740a6a0424051504142a0428095b7549742a640a684a56475975350a2a08260825471405171b0712053a895b72185a37580739753b0a270a250a2a082b76253a895b754a7b7a587a582a581a5ba75a375b765b26575a265a2))).map Grid.toRows)
private def box30498_9_gram83_run0 : Option (Grid 12) := box30498_9_gram83_run0Rows.map Grid.ofRows
private theorem box30498_9_gram83_run0_eq : (box30498_9_gram81_right.bind (run row30498Orientation.signs 32 0x504140212150214050a8549740a6a0424051504142a0428095b7549742a640a684a56475975350a2a08260825471405171b0712053a895b72185a37580739753b0a270a250a2a082b76253a895b754a7b7a587a582a581a5ba75a375b765b26575a265a2)) = box30498_9_gram83_run0 := by decide +kernel

private def box30498_9_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram83_run0.bind (run row30498Orientation.signs 18 0x504140212150214050a8549740a6a0424051504142a0428095b7549742a640a684a56475))).map Grid.toRows)
private def box30498_9_gram83_run32 : Option (Grid 12) := box30498_9_gram83_run32Rows.map Grid.ofRows
private theorem box30498_9_gram83_run32_eq : (box30498_9_gram83_run0.bind (run row30498Orientation.signs 18 0x504140212150214050a8549740a6a0424051504142a0428095b7549742a640a684a56475)) = box30498_9_gram83_run32 := by decide +kernel

private theorem box30498_9_gram83_run : box30498_9_gram81_right.bind (run row30498Orientation.signs 50 0x504140212150214050a8549740a6a0424051504142a0428095b7549742a640a684a56475975350a2a08260825471405171b0712053a895b72185a37580739753b0a270a250a2a082b76253a895b754a7b7a587a582a581a5ba75a375b765b26575a265a2) = box30498_9_gram83_run32 :=
  run_from_eq row30498Orientation.signs 32 18 0x504140212150214050a8549740a6a0424051504142a0428095b7549742a640a684a56475975350a2a08260825471405171b0712053a895b72185a37580739753b0a270a250a2a082b76253a895b754a7b7a587a582a581a5ba75a375b765b26575a265a2 box30498_9_gram83_run0_eq (box30498_9_gram83_run32_eq)

def box30498_9_gram83 : Tree 12 := .close 50 0x504140212150214050a8549740a6a0424051504142a0428095b7549742a640a684a56475975350a2a08260825471405171b0712053a895b72185a37580739753b0a270a250a2a082b76253a895b754a7b7a587a582a581a5ba75a375b765b26575a265a2
private theorem box30498_9_gram83_checked : box30498_9_gram83.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram81_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram83_run (by decide +kernel)

def box30498_9_gram81 : Tree 12 := .split 22 0x53a8a37553a8a37553a8a37553a8a37553a8a37553a8a37553a8b762a375b265807387a253a865a776a275a2 5 10 (111556894592708) box30498_9_gram82 box30498_9_gram83
private theorem box30498_9_gram81_checked : box30498_9_gram81.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram79_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram81_run box30498_9_gram81_left_eq box30498_9_gram81_right_eq box30498_9_gram82_checked box30498_9_gram83_checked

def box30498_9_gram79 : Tree 12 := .split 4 0x75a887a2b7a582a5 2 10 (-74817066523812) box30498_9_gram80 box30498_9_gram81
private theorem box30498_9_gram79_checked : box30498_9_gram79.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram71_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram79_run box30498_9_gram79_left_eq box30498_9_gram79_right_eq box30498_9_gram80_checked box30498_9_gram81_checked

def box30498_9_gram71 : Tree 12 := .split 0 0x0 5 10 (107406298048654) box30498_9_gram72 box30498_9_gram79
private theorem box30498_9_gram71_checked : box30498_9_gram71.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram65_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram71_run box30498_9_gram71_left_eq box30498_9_gram71_right_eq box30498_9_gram72_checked box30498_9_gram79_checked

def box30498_9_gram65 : Tree 12 := .split 0 0x0 2 10 (-80539250930689) box30498_9_gram66 box30498_9_gram71
theorem box30498_9_gram65_checked : box30498_9_gram65.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram64_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram65_run box30498_9_gram65_left_eq box30498_9_gram65_right_eq box30498_9_gram66_checked box30498_9_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

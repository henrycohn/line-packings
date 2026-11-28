module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram1730_run : box17503_10_gram1729_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1729_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1729_left

private def box17503_10_gram1730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1729_left 0 0 8 10 (-23591716447108) false).map Grid.toRows)
private def box17503_10_gram1730_left : Option (Grid 11) := box17503_10_gram1730_leftRows.map Grid.ofRows
private theorem box17503_10_gram1730_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1729_left 0 0 8 10 (-23591716447108) false = box17503_10_gram1730_left := by decide +kernel

private def box17503_10_gram1730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1729_left 0 0 8 10 (-23591716447108) true).map Grid.toRows)
private def box17503_10_gram1730_right : Option (Grid 11) := box17503_10_gram1730_rightRows.map Grid.ofRows
private theorem box17503_10_gram1730_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1729_left 0 0 8 10 (-23591716447108) true = box17503_10_gram1730_right := by decide +kernel

private theorem box17503_10_gram1731_run : box17503_10_gram1730_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1730_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1730_left

private def box17503_10_gram1731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1730_left 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1731_left : Option (Grid 11) := box17503_10_gram1731_leftRows.map Grid.ofRows
private theorem box17503_10_gram1731_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1730_left 0 0 1 8 (126034387028458) false = box17503_10_gram1731_left := by decide +kernel

private def box17503_10_gram1731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1730_left 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1731_right : Option (Grid 11) := box17503_10_gram1731_rightRows.map Grid.ofRows
private theorem box17503_10_gram1731_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1730_left 0 0 1 8 (126034387028458) true = box17503_10_gram1731_right := by decide +kernel

private def box17503_10_gram1732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1731_left.bind (run row17503Orientation.signs 8 0x918490844381904184a0918484a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram1732_run0 : Option (Grid 11) := box17503_10_gram1732_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1732_run0_eq : (box17503_10_gram1731_left.bind (run row17503Orientation.signs 8 0x918490844381904184a0918484a140a1a0818031)) = box17503_10_gram1732_run0 := by decide +kernel

private def box17503_10_gram1732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1732_run0.bind (run row17503Orientation.signs 2 0x91849084))).map Grid.toRows)
private def box17503_10_gram1732_run8 : Option (Grid 11) := box17503_10_gram1732_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1732_run8_eq : (box17503_10_gram1732_run0.bind (run row17503Orientation.signs 2 0x91849084)) = box17503_10_gram1732_run8 := by decide +kernel

private theorem box17503_10_gram1732_run : box17503_10_gram1731_left.bind (run row17503Orientation.signs 10 0x918490844381904184a0918484a140a1a0818031) = box17503_10_gram1732_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x918490844381904184a0918484a140a1a0818031 box17503_10_gram1732_run0_eq (box17503_10_gram1732_run8_eq)

private def box17503_10_gram1732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1732_run8 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1732_left : Option (Grid 11) := box17503_10_gram1732_leftRows.map Grid.ofRows
private theorem box17503_10_gram1732_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1732_run8 0 0 1 10 (161370278254329) false = box17503_10_gram1732_left := by decide +kernel

private def box17503_10_gram1732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1732_run8 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1732_right : Option (Grid 11) := box17503_10_gram1732_rightRows.map Grid.ofRows
private theorem box17503_10_gram1732_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1732_run8 0 0 1 10 (161370278254329) true = box17503_10_gram1732_right := by decide +kernel

private def box17503_10_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1732_left.bind (run row17503Orientation.signs 8 0xa940a920a2859052a98190819231403182a032a021a09580a28591849084438184a082a0a250a310431050a840a19381a081))).map Grid.toRows)
private def box17503_10_gram1733_run0 : Option (Grid 11) := box17503_10_gram1733_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1733_run0_eq : (box17503_10_gram1732_left.bind (run row17503Orientation.signs 8 0xa940a920a2859052a98190819231403182a032a021a09580a28591849084438184a082a0a250a310431050a840a19381a081)) = box17503_10_gram1733_run0 := by decide +kernel

private def box17503_10_gram1733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1733_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859052a98190819231403182a032a021a09580a28591849084438184a0))).map Grid.toRows)
private def box17503_10_gram1733_run8 : Option (Grid 11) := box17503_10_gram1733_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1733_run8_eq : (box17503_10_gram1733_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859052a98190819231403182a032a021a09580a28591849084438184a0)) = box17503_10_gram1733_run8 := by decide +kernel

private def box17503_10_gram1733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1733_run8.bind (run row17503Orientation.signs 8 0xa940a920a2859052a98190819231403182a0))).map Grid.toRows)
private def box17503_10_gram1733_run16 : Option (Grid 11) := box17503_10_gram1733_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1733_run16_eq : (box17503_10_gram1733_run8.bind (run row17503Orientation.signs 8 0xa940a920a2859052a98190819231403182a0)) = box17503_10_gram1733_run16 := by decide +kernel

private def box17503_10_gram1733_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1733_run16.bind (run row17503Orientation.signs 1 0xa940))).map Grid.toRows)
private def box17503_10_gram1733_run24 : Option (Grid 11) := box17503_10_gram1733_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1733_run24_eq : (box17503_10_gram1733_run16.bind (run row17503Orientation.signs 1 0xa940)) = box17503_10_gram1733_run24 := by decide +kernel

private theorem box17503_10_gram1733_run : box17503_10_gram1732_left.bind (run row17503Orientation.signs 25 0xa940a920a2859052a98190819231403182a032a021a09580a28591849084438184a082a0a250a310431050a840a19381a081) = box17503_10_gram1733_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa940a920a2859052a98190819231403182a032a021a09580a28591849084438184a082a0a250a310431050a840a19381a081 box17503_10_gram1733_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa940a920a2859052a98190819231403182a032a021a09580a28591849084438184a0 box17503_10_gram1733_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa940a920a2859052a98190819231403182a0 box17503_10_gram1733_run16_eq (box17503_10_gram1733_run24_eq)))

def box17503_10_gram1733 : Tree 11 := .close 25 0xa940a920a2859052a98190819231403182a032a021a09580a28591849084438184a082a0a250a310431050a840a19381a081
private theorem box17503_10_gram1733_checked : box17503_10_gram1733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1732_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1733_run (by decide +kernel)

private def box17503_10_gram1734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1732_right.bind (run row17503Orientation.signs 8 0x4098809490529231403184a021a09580324043104298a2859582938190819231403182a042a032a0a285918484a082a0a250a310431050a89381a04140314310))).map Grid.toRows)
private def box17503_10_gram1734_run0 : Option (Grid 11) := box17503_10_gram1734_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1734_run0_eq : (box17503_10_gram1732_right.bind (run row17503Orientation.signs 8 0x4098809490529231403184a021a09580324043104298a2859582938190819231403182a042a032a0a285918484a082a0a250a310431050a89381a04140314310)) = box17503_10_gram1734_run0 := by decide +kernel

private def box17503_10_gram1734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1734_run0.bind (run row17503Orientation.signs 8 0x4098809490529231403184a021a09580324043104298a2859582938190819231403182a042a032a0a285918484a082a0))).map Grid.toRows)
private def box17503_10_gram1734_run8 : Option (Grid 11) := box17503_10_gram1734_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1734_run8_eq : (box17503_10_gram1734_run0.bind (run row17503Orientation.signs 8 0x4098809490529231403184a021a09580324043104298a2859582938190819231403182a042a032a0a285918484a082a0)) = box17503_10_gram1734_run8 := by decide +kernel

private def box17503_10_gram1734_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1734_run8.bind (run row17503Orientation.signs 8 0x4098809490529231403184a021a09580324043104298a2859582938190819231))).map Grid.toRows)
private def box17503_10_gram1734_run16 : Option (Grid 11) := box17503_10_gram1734_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1734_run16_eq : (box17503_10_gram1734_run8.bind (run row17503Orientation.signs 8 0x4098809490529231403184a021a09580324043104298a2859582938190819231)) = box17503_10_gram1734_run16 := by decide +kernel

private def box17503_10_gram1734_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1734_run16.bind (run row17503Orientation.signs 8 0x4098809490529231403184a021a09580))).map Grid.toRows)
private def box17503_10_gram1734_run24 : Option (Grid 11) := box17503_10_gram1734_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1734_run24_eq : (box17503_10_gram1734_run16.bind (run row17503Orientation.signs 8 0x4098809490529231403184a021a09580)) = box17503_10_gram1734_run24 := by decide +kernel

private theorem box17503_10_gram1734_run : box17503_10_gram1732_right.bind (run row17503Orientation.signs 32 0x4098809490529231403184a021a09580324043104298a2859582938190819231403182a042a032a0a285918484a082a0a250a310431050a89381a04140314310) = box17503_10_gram1734_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x4098809490529231403184a021a09580324043104298a2859582938190819231403182a042a032a0a285918484a082a0a250a310431050a89381a04140314310 box17503_10_gram1734_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x4098809490529231403184a021a09580324043104298a2859582938190819231403182a042a032a0a285918484a082a0 box17503_10_gram1734_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x4098809490529231403184a021a09580324043104298a2859582938190819231 box17503_10_gram1734_run16_eq (box17503_10_gram1734_run24_eq)))

def box17503_10_gram1734 : Tree 11 := .close 32 0x4098809490529231403184a021a09580324043104298a2859582938190819231403182a042a032a0a285918484a082a0a250a310431050a89381a04140314310
private theorem box17503_10_gram1734_checked : box17503_10_gram1734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1732_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1734_run (by decide +kernel)

def box17503_10_gram1732 : Tree 11 := .split 10 0x918490844381904184a0918484a140a1a0818031 1 10 (161370278254329) box17503_10_gram1733 box17503_10_gram1734
private theorem box17503_10_gram1732_checked : box17503_10_gram1732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1731_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1732_run box17503_10_gram1732_left_eq box17503_10_gram1732_right_eq box17503_10_gram1733_checked box17503_10_gram1734_checked

private def box17503_10_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1731_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_10_gram1735_run0 : Option (Grid 11) := box17503_10_gram1735_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1735_run0_eq : (box17503_10_gram1731_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_10_gram1735_run0 := by decide +kernel

private theorem box17503_10_gram1735_run : box17503_10_gram1731_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_10_gram1735_run0 :=
  box17503_10_gram1735_run0_eq

private def box17503_10_gram1735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1735_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1735_left : Option (Grid 11) := box17503_10_gram1735_leftRows.map Grid.ofRows
private theorem box17503_10_gram1735_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1735_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1735_left := by decide +kernel

private def box17503_10_gram1735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1735_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1735_right : Option (Grid 11) := box17503_10_gram1735_rightRows.map Grid.ofRows
private theorem box17503_10_gram1735_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1735_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1735_right := by decide +kernel

private def box17503_10_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1735_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251904151a851a4918484a140a1a081))).map Grid.toRows)
private def box17503_10_gram1736_run0 : Option (Grid 11) := box17503_10_gram1736_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1736_run0_eq : (box17503_10_gram1735_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251904151a851a4918484a140a1a081)) = box17503_10_gram1736_run0 := by decide +kernel

private def box17503_10_gram1736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1736_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1736_run8 : Option (Grid 11) := box17503_10_gram1736_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1736_run8_eq : (box17503_10_gram1736_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_10_gram1736_run8 := by decide +kernel

private def box17503_10_gram1736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1736_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1736_run16 : Option (Grid 11) := box17503_10_gram1736_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1736_run16_eq : (box17503_10_gram1736_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_10_gram1736_run16 := by decide +kernel

private theorem box17503_10_gram1736_run : box17503_10_gram1735_left.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251904151a851a4918484a140a1a081) = box17503_10_gram1736_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251904151a851a4918484a140a1a081 box17503_10_gram1736_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_10_gram1736_run8_eq (box17503_10_gram1736_run16_eq))

private def box17503_10_gram1736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1736_run16 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1736_left : Option (Grid 11) := box17503_10_gram1736_leftRows.map Grid.ofRows
private theorem box17503_10_gram1736_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1736_run16 0 0 8 10 (-36117040247765) false = box17503_10_gram1736_left := by decide +kernel

private def box17503_10_gram1736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1736_run16 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1736_right : Option (Grid 11) := box17503_10_gram1736_rightRows.map Grid.ofRows
private theorem box17503_10_gram1736_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1736_run16 0 0 8 10 (-36117040247765) true = box17503_10_gram1736_right := by decide +kernel

private def box17503_10_gram1737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1736_left.bind (run row17503Orientation.signs 6 0xa28554a182a053a8a285a381))).map Grid.toRows)
private def box17503_10_gram1737_run0 : Option (Grid 11) := box17503_10_gram1737_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1737_run0_eq : (box17503_10_gram1736_left.bind (run row17503Orientation.signs 6 0xa28554a182a053a8a285a381)) = box17503_10_gram1737_run0 := by decide +kernel

private theorem box17503_10_gram1737_run : box17503_10_gram1736_left.bind (run row17503Orientation.signs 6 0xa28554a182a053a8a285a381) = box17503_10_gram1737_run0 :=
  box17503_10_gram1737_run0_eq

private def box17503_10_gram1737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1737_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1737_left : Option (Grid 11) := box17503_10_gram1737_leftRows.map Grid.ofRows
private theorem box17503_10_gram1737_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1737_run0 0 0 1 8 (138186364133098) false = box17503_10_gram1737_left := by decide +kernel

private def box17503_10_gram1737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1737_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1737_right : Option (Grid 11) := box17503_10_gram1737_rightRows.map Grid.ofRows
private theorem box17503_10_gram1737_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1737_run0 0 0 1 8 (138186364133098) true = box17503_10_gram1737_right := by decide +kernel

private def box17503_10_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1737_left.bind (run row17503Orientation.signs 8 0x93212130321021a993a82198a985a285928591a43294a9439543a982958254a192a1a9819381438184a082a042a021a053a851a8429892859184954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1738_run0 : Option (Grid 11) := box17503_10_gram1738_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1738_run0_eq : (box17503_10_gram1737_left.bind (run row17503Orientation.signs 8 0x93212130321021a993a82198a985a285928591a43294a9439543a982958254a192a1a9819381438184a082a042a021a053a851a8429892859184954384a140a1a38193814381a0818031)) = box17503_10_gram1738_run0 := by decide +kernel

private def box17503_10_gram1738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1738_run0.bind (run row17503Orientation.signs 8 0x93212130321021a993a82198a985a285928591a43294a9439543a982958254a192a1a9819381438184a082a042a021a053a851a8429892859184))).map Grid.toRows)
private def box17503_10_gram1738_run8 : Option (Grid 11) := box17503_10_gram1738_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1738_run8_eq : (box17503_10_gram1738_run0.bind (run row17503Orientation.signs 8 0x93212130321021a993a82198a985a285928591a43294a9439543a982958254a192a1a9819381438184a082a042a021a053a851a8429892859184)) = box17503_10_gram1738_run8 := by decide +kernel

private def box17503_10_gram1738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1738_run8.bind (run row17503Orientation.signs 8 0x93212130321021a993a82198a985a285928591a43294a9439543a982958254a192a1a9819381438184a0))).map Grid.toRows)
private def box17503_10_gram1738_run16 : Option (Grid 11) := box17503_10_gram1738_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1738_run16_eq : (box17503_10_gram1738_run8.bind (run row17503Orientation.signs 8 0x93212130321021a993a82198a985a285928591a43294a9439543a982958254a192a1a9819381438184a0)) = box17503_10_gram1738_run16 := by decide +kernel

private def box17503_10_gram1738_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1738_run16.bind (run row17503Orientation.signs 8 0x93212130321021a993a82198a985a285928591a43294a9439543))).map Grid.toRows)
private def box17503_10_gram1738_run24 : Option (Grid 11) := box17503_10_gram1738_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1738_run24_eq : (box17503_10_gram1738_run16.bind (run row17503Orientation.signs 8 0x93212130321021a993a82198a985a285928591a43294a9439543)) = box17503_10_gram1738_run24 := by decide +kernel

private def box17503_10_gram1738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1738_run24.bind (run row17503Orientation.signs 5 0x93212130321021a993a8))).map Grid.toRows)
private def box17503_10_gram1738_run32 : Option (Grid 11) := box17503_10_gram1738_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1738_run32_eq : (box17503_10_gram1738_run24.bind (run row17503Orientation.signs 5 0x93212130321021a993a8)) = box17503_10_gram1738_run32 := by decide +kernel

private theorem box17503_10_gram1738_run : box17503_10_gram1737_left.bind (run row17503Orientation.signs 37 0x93212130321021a993a82198a985a285928591a43294a9439543a982958254a192a1a9819381438184a082a042a021a053a851a8429892859184954384a140a1a38193814381a0818031) = box17503_10_gram1738_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x93212130321021a993a82198a985a285928591a43294a9439543a982958254a192a1a9819381438184a082a042a021a053a851a8429892859184954384a140a1a38193814381a0818031 box17503_10_gram1738_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x93212130321021a993a82198a985a285928591a43294a9439543a982958254a192a1a9819381438184a082a042a021a053a851a8429892859184 box17503_10_gram1738_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x93212130321021a993a82198a985a285928591a43294a9439543a982958254a192a1a9819381438184a0 box17503_10_gram1738_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x93212130321021a993a82198a985a285928591a43294a9439543 box17503_10_gram1738_run24_eq (box17503_10_gram1738_run32_eq))))

def box17503_10_gram1738 : Tree 11 := .close 37 0x93212130321021a993a82198a985a285928591a43294a9439543a982958254a192a1a9819381438184a082a042a021a053a851a8429892859184954384a140a1a38193814381a0818031
private theorem box17503_10_gram1738_checked : box17503_10_gram1738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1737_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1738_run (by decide +kernel)

private def box17503_10_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1737_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a081))).map Grid.toRows)
private def box17503_10_gram1739_run0 : Option (Grid 11) := box17503_10_gram1739_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1739_run0_eq : (box17503_10_gram1737_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a081)) = box17503_10_gram1739_run0 := by decide +kernel

private def box17503_10_gram1739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1739_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1938143814081))).map Grid.toRows)
private def box17503_10_gram1739_run8 : Option (Grid 11) := box17503_10_gram1739_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1739_run8_eq : (box17503_10_gram1739_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1938143814081)) = box17503_10_gram1739_run8 := by decide +kernel

private theorem box17503_10_gram1739_run : box17503_10_gram1737_right.bind (run row17503Orientation.signs 16 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a081) = box17503_10_gram1739_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a081 box17503_10_gram1739_run0_eq (box17503_10_gram1739_run8_eq)

def box17503_10_gram1739 : Tree 11 := .close 16 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a081
private theorem box17503_10_gram1739_checked : box17503_10_gram1739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1737_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1739_run (by decide +kernel)

def box17503_10_gram1737 : Tree 11 := .split 6 0xa28554a182a053a8a285a381 1 8 (138186364133098) box17503_10_gram1738 box17503_10_gram1739
private theorem box17503_10_gram1737_checked : box17503_10_gram1737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1736_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1737_run box17503_10_gram1737_left_eq box17503_10_gram1737_right_eq box17503_10_gram1738_checked box17503_10_gram1739_checked

private def box17503_10_gram1740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1736_right.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285924382a042a032a84298a285928591849381438184a082a09580431051a850a8a2859184908484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_10_gram1740_run0 : Option (Grid 11) := box17503_10_gram1740_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1740_run0_eq : (box17503_10_gram1736_right.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285924382a042a032a84298a285928591849381438184a082a09580431051a850a8a2859184908484a140a1a381a08182a0)) = box17503_10_gram1740_run0 := by decide +kernel

private def box17503_10_gram1740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1740_run0.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285924382a042a032a84298a285928591849381438184a082a09580431051a850a8))).map Grid.toRows)
private def box17503_10_gram1740_run8 : Option (Grid 11) := box17503_10_gram1740_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1740_run8_eq : (box17503_10_gram1740_run0.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285924382a042a032a84298a285928591849381438184a082a09580431051a850a8)) = box17503_10_gram1740_run8 := by decide +kernel

private def box17503_10_gram1740_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1740_run8.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285924382a042a032a84298a28592859184))).map Grid.toRows)
private def box17503_10_gram1740_run16 : Option (Grid 11) := box17503_10_gram1740_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1740_run16_eq : (box17503_10_gram1740_run8.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285924382a042a032a84298a28592859184)) = box17503_10_gram1740_run16 := by decide +kernel

private def box17503_10_gram1740_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1740_run16.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285))).map Grid.toRows)
private def box17503_10_gram1740_run24 : Option (Grid 11) := box17503_10_gram1740_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1740_run24_eq : (box17503_10_gram1740_run16.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285)) = box17503_10_gram1740_run24 := by decide +kernel

private def box17503_10_gram1740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1740_run24.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a982))).map Grid.toRows)
private def box17503_10_gram1740_run32 : Option (Grid 11) := box17503_10_gram1740_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1740_run32_eq : (box17503_10_gram1740_run24.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a982)) = box17503_10_gram1740_run32 := by decide +kernel

private def box17503_10_gram1740_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1740_run32.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052))).map Grid.toRows)
private def box17503_10_gram1740_run40 : Option (Grid 11) := box17503_10_gram1740_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1740_run40_eq : (box17503_10_gram1740_run32.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052)) = box17503_10_gram1740_run40 := by decide +kernel

private def box17503_10_gram1740_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1740_run40.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a0))).map Grid.toRows)
private def box17503_10_gram1740_run48 : Option (Grid 11) := box17503_10_gram1740_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1740_run48_eq : (box17503_10_gram1740_run40.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a0)) = box17503_10_gram1740_run48 := by decide +kernel

private def box17503_10_gram1740_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1740_run48.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920))).map Grid.toRows)
private def box17503_10_gram1740_run56 : Option (Grid 11) := box17503_10_gram1740_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1740_run56_eq : (box17503_10_gram1740_run48.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920)) = box17503_10_gram1740_run56 := by decide +kernel

private def box17503_10_gram1740_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1740_run56.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581))).map Grid.toRows)
private def box17503_10_gram1740_run64 : Option (Grid 11) := box17503_10_gram1740_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1740_run64_eq : (box17503_10_gram1740_run56.bind (run row17503Orientation.signs 8 0x9321219091803240214043104298409891a49052a9819581)) = box17503_10_gram1740_run64 := by decide +kernel

private def box17503_10_gram1740_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1740_run64.bind (run row17503Orientation.signs 4 0x9321219091803240))).map Grid.toRows)
private def box17503_10_gram1740_run72 : Option (Grid 11) := box17503_10_gram1740_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1740_run72_eq : (box17503_10_gram1740_run64.bind (run row17503Orientation.signs 4 0x9321219091803240)) = box17503_10_gram1740_run72 := by decide +kernel

private theorem box17503_10_gram1740_run : box17503_10_gram1736_right.bind (run row17503Orientation.signs 76 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285924382a042a032a84298a285928591849381438184a082a09580431051a850a8a2859184908484a140a1a381a08182a0) = box17503_10_gram1740_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285924382a042a032a84298a285928591849381438184a082a09580431051a850a8a2859184908484a140a1a381a08182a0 box17503_10_gram1740_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285924382a042a032a84298a285928591849381438184a082a09580431051a850a8 box17503_10_gram1740_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285924382a042a032a84298a28592859184 box17503_10_gram1740_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285 box17503_10_gram1740_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a982 box17503_10_gram1740_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052 box17503_10_gram1740_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a0 box17503_10_gram1740_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920 box17503_10_gram1740_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x9321219091803240214043104298409891a49052a9819581 box17503_10_gram1740_run64_eq (box17503_10_gram1740_run72_eq)))))))))

def box17503_10_gram1740 : Tree 11 := .close 76 0x9321219091803240214043104298409891a49052a9819581938192319031a92191a4a9819381a920a28591a4a9829052a9819081923182a042a021a0958032a8a28591a4a9829052a9819381908182a0a28591a49243a9829582a981938182a042a032a84298a285924382a042a032a84298a285928591849381438184a082a09580431051a850a8a2859184908484a140a1a381a08182a0
private theorem box17503_10_gram1740_checked : box17503_10_gram1740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1736_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1740_run (by decide +kernel)

def box17503_10_gram1736 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251904151a851a4918484a140a1a081 8 10 (-36117040247765) box17503_10_gram1737 box17503_10_gram1740
private theorem box17503_10_gram1736_checked : box17503_10_gram1736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1735_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1736_run box17503_10_gram1736_left_eq box17503_10_gram1736_right_eq box17503_10_gram1737_checked box17503_10_gram1740_checked

private def box17503_10_gram1741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1735_right.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a041))).map Grid.toRows)
private def box17503_10_gram1741_run0 : Option (Grid 11) := box17503_10_gram1741_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1741_run0_eq : (box17503_10_gram1735_right.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a041)) = box17503_10_gram1741_run0 := by decide +kernel

private theorem box17503_10_gram1741_run : box17503_10_gram1735_right.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a041) = box17503_10_gram1741_run0 :=
  box17503_10_gram1741_run0_eq

private def box17503_10_gram1741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1741_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1741_left : Option (Grid 11) := box17503_10_gram1741_leftRows.map Grid.ofRows
private theorem box17503_10_gram1741_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1741_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1741_left := by decide +kernel

private def box17503_10_gram1741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1741_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1741_right : Option (Grid 11) := box17503_10_gram1741_rightRows.map Grid.ofRows
private theorem box17503_10_gram1741_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1741_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1741_right := by decide +kernel

private def box17503_10_gram1742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1741_left.bind (run row17503Orientation.signs 4 0xa28582a0a25151a8))).map Grid.toRows)
private def box17503_10_gram1742_run0 : Option (Grid 11) := box17503_10_gram1742_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1742_run0_eq : (box17503_10_gram1741_left.bind (run row17503Orientation.signs 4 0xa28582a0a25151a8)) = box17503_10_gram1742_run0 := by decide +kernel

private theorem box17503_10_gram1742_run : box17503_10_gram1741_left.bind (run row17503Orientation.signs 4 0xa28582a0a25151a8) = box17503_10_gram1742_run0 :=
  box17503_10_gram1742_run0_eq

private def box17503_10_gram1742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1742_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1742_left : Option (Grid 11) := box17503_10_gram1742_leftRows.map Grid.ofRows
private theorem box17503_10_gram1742_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1742_run0 0 0 1 8 (138186364133098) false = box17503_10_gram1742_left := by decide +kernel

private def box17503_10_gram1742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1742_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1742_right : Option (Grid 11) := box17503_10_gram1742_rightRows.map Grid.ofRows
private theorem box17503_10_gram1742_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1742_run0 0 0 1 8 (138186364133098) true = box17503_10_gram1742_right := by decide +kernel

private def box17503_10_gram1743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1742_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a851a850a8a381a0818031))).map Grid.toRows)
private def box17503_10_gram1743_run0 : Option (Grid 11) := box17503_10_gram1743_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1743_run0_eq : (box17503_10_gram1742_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a851a850a8a381a0818031)) = box17503_10_gram1743_run0 := by decide +kernel

private def box17503_10_gram1743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1743_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1938143814081))).map Grid.toRows)
private def box17503_10_gram1743_run8 : Option (Grid 11) := box17503_10_gram1743_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1743_run8_eq : (box17503_10_gram1743_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1938143814081)) = box17503_10_gram1743_run8 := by decide +kernel

private theorem box17503_10_gram1743_run : box17503_10_gram1742_left.bind (run row17503Orientation.signs 16 0x809490529285954354a193814381408184a082a053a851a850a8a381a0818031) = box17503_10_gram1743_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490529285954354a193814381408184a082a053a851a850a8a381a0818031 box17503_10_gram1743_run0_eq (box17503_10_gram1743_run8_eq)

def box17503_10_gram1743 : Tree 11 := .close 16 0x809490529285954354a193814381408184a082a053a851a850a8a381a0818031
private theorem box17503_10_gram1743_checked : box17503_10_gram1743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1742_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1743_run (by decide +kernel)

private def box17503_10_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1742_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1744_run0 : Option (Grid 11) := box17503_10_gram1744_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1744_run0_eq : (box17503_10_gram1742_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_10_gram1744_run0 := by decide +kernel

private def box17503_10_gram1744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1744_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_10_gram1744_run8 : Option (Grid 11) := box17503_10_gram1744_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1744_run8_eq : (box17503_10_gram1744_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981938143814081)) = box17503_10_gram1744_run8 := by decide +kernel

private def box17503_10_gram1744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1744_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285))).map Grid.toRows)
private def box17503_10_gram1744_run16 : Option (Grid 11) := box17503_10_gram1744_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1744_run16_eq : (box17503_10_gram1744_run8.bind (run row17503Orientation.signs 4 0x8094905292a8a285)) = box17503_10_gram1744_run16 := by decide +kernel

private theorem box17503_10_gram1744_run : box17503_10_gram1742_right.bind (run row17503Orientation.signs 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_10_gram1744_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_10_gram1744_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a8a2859285a943954354a1a981938143814081 box17503_10_gram1744_run8_eq (box17503_10_gram1744_run16_eq))

def box17503_10_gram1744 : Tree 11 := .close 20 0x8094905292a8a2859285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_10_gram1744_checked : box17503_10_gram1744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1742_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1744_run (by decide +kernel)

def box17503_10_gram1742 : Tree 11 := .split 4 0xa28582a0a25151a8 1 8 (138186364133098) box17503_10_gram1743 box17503_10_gram1744
private theorem box17503_10_gram1742_checked : box17503_10_gram1742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1741_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1742_run box17503_10_gram1742_left_eq box17503_10_gram1742_right_eq box17503_10_gram1743_checked box17503_10_gram1744_checked

private def box17503_10_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1741_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8918484a1a081))).map Grid.toRows)
private def box17503_10_gram1745_run0 : Option (Grid 11) := box17503_10_gram1745_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1745_run0_eq : (box17503_10_gram1741_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8918484a1a081)) = box17503_10_gram1745_run0 := by decide +kernel

private def box17503_10_gram1745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1745_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_10_gram1745_run8 : Option (Grid 11) := box17503_10_gram1745_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1745_run8_eq : (box17503_10_gram1745_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_10_gram1745_run8 := by decide +kernel

private theorem box17503_10_gram1745_run : box17503_10_gram1741_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a0a28582a0a25151a8918484a1a081) = box17503_10_gram1745_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a25151a8918484a1a081 box17503_10_gram1745_run0_eq (box17503_10_gram1745_run8_eq)

private def box17503_10_gram1745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1745_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1745_left : Option (Grid 11) := box17503_10_gram1745_leftRows.map Grid.ofRows
private theorem box17503_10_gram1745_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1745_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1745_left := by decide +kernel

private def box17503_10_gram1745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1745_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1745_right : Option (Grid 11) := box17503_10_gram1745_rightRows.map Grid.ofRows
private theorem box17503_10_gram1745_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1745_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1745_right := by decide +kernel

private def box17503_10_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1745_left.bind (run row17503Orientation.signs 8 0xa9419180a92092a8a28591a4a943a9829052a981938143819081923182a032a021a0958050a89184908484a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1746_run0 : Option (Grid 11) := box17503_10_gram1746_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1746_run0_eq : (box17503_10_gram1745_left.bind (run row17503Orientation.signs 8 0xa9419180a92092a8a28591a4a943a9829052a981938143819081923182a032a021a0958050a89184908484a140a1a3819381a0818031)) = box17503_10_gram1746_run0 := by decide +kernel

private def box17503_10_gram1746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1746_run0.bind (run row17503Orientation.signs 8 0xa9419180a92092a8a28591a4a943a9829052a981938143819081923182a032a021a0958050a8))).map Grid.toRows)
private def box17503_10_gram1746_run8 : Option (Grid 11) := box17503_10_gram1746_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1746_run8_eq : (box17503_10_gram1746_run0.bind (run row17503Orientation.signs 8 0xa9419180a92092a8a28591a4a943a9829052a981938143819081923182a032a021a0958050a8)) = box17503_10_gram1746_run8 := by decide +kernel

private def box17503_10_gram1746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1746_run8.bind (run row17503Orientation.signs 8 0xa9419180a92092a8a28591a4a943a9829052a9819381))).map Grid.toRows)
private def box17503_10_gram1746_run16 : Option (Grid 11) := box17503_10_gram1746_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1746_run16_eq : (box17503_10_gram1746_run8.bind (run row17503Orientation.signs 8 0xa9419180a92092a8a28591a4a943a9829052a9819381)) = box17503_10_gram1746_run16 := by decide +kernel

private def box17503_10_gram1746_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1746_run16.bind (run row17503Orientation.signs 3 0xa9419180a920))).map Grid.toRows)
private def box17503_10_gram1746_run24 : Option (Grid 11) := box17503_10_gram1746_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1746_run24_eq : (box17503_10_gram1746_run16.bind (run row17503Orientation.signs 3 0xa9419180a920)) = box17503_10_gram1746_run24 := by decide +kernel

private theorem box17503_10_gram1746_run : box17503_10_gram1745_left.bind (run row17503Orientation.signs 27 0xa9419180a92092a8a28591a4a943a9829052a981938143819081923182a032a021a0958050a89184908484a140a1a3819381a0818031) = box17503_10_gram1746_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa9419180a92092a8a28591a4a943a9829052a981938143819081923182a032a021a0958050a89184908484a140a1a3819381a0818031 box17503_10_gram1746_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa9419180a92092a8a28591a4a943a9829052a981938143819081923182a032a021a0958050a8 box17503_10_gram1746_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa9419180a92092a8a28591a4a943a9829052a9819381 box17503_10_gram1746_run16_eq (box17503_10_gram1746_run24_eq)))

def box17503_10_gram1746 : Tree 11 := .close 27 0xa9419180a92092a8a28591a4a943a9829052a981938143819081923182a032a021a0958050a89184908484a140a1a3819381a0818031
private theorem box17503_10_gram1746_checked : box17503_10_gram1746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1745_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1746_run (by decide +kernel)

private def box17503_10_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1745_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1747_run0 : Option (Grid 11) := box17503_10_gram1747_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1747_run0_eq : (box17503_10_gram1745_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031)) = box17503_10_gram1747_run0 := by decide +kernel

private def box17503_10_gram1747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1747_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1938143814081))).map Grid.toRows)
private def box17503_10_gram1747_run8 : Option (Grid 11) := box17503_10_gram1747_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1747_run8_eq : (box17503_10_gram1747_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1938143814081)) = box17503_10_gram1747_run8 := by decide +kernel

private theorem box17503_10_gram1747_run : box17503_10_gram1745_right.bind (run row17503Orientation.signs 16 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031) = box17503_10_gram1747_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031 box17503_10_gram1747_run0_eq (box17503_10_gram1747_run8_eq)

def box17503_10_gram1747 : Tree 11 := .close 16 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031
private theorem box17503_10_gram1747_checked : box17503_10_gram1747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1745_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1747_run (by decide +kernel)

def box17503_10_gram1745 : Tree 11 := .split 11 0xa28582a0a28582a0a28582a0a25151a8918484a1a081 1 8 (138186364133098) box17503_10_gram1746 box17503_10_gram1747
private theorem box17503_10_gram1745_checked : box17503_10_gram1745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1741_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1745_run box17503_10_gram1745_left_eq box17503_10_gram1745_right_eq box17503_10_gram1746_checked box17503_10_gram1747_checked

def box17503_10_gram1741 : Tree 11 := .split 6 0x904151a4918484a140a1a041 8 10 (-36117040247765) box17503_10_gram1742 box17503_10_gram1745
private theorem box17503_10_gram1741_checked : box17503_10_gram1741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1735_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1741_run box17503_10_gram1741_left_eq box17503_10_gram1741_right_eq box17503_10_gram1742_checked box17503_10_gram1745_checked

def box17503_10_gram1735 : Tree 11 := .split 2 0xa0818031 1 10 (161370278254329) box17503_10_gram1736 box17503_10_gram1741
private theorem box17503_10_gram1735_checked : box17503_10_gram1735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1731_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1735_run box17503_10_gram1735_left_eq box17503_10_gram1735_right_eq box17503_10_gram1736_checked box17503_10_gram1741_checked

def box17503_10_gram1731 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram1732 box17503_10_gram1735
private theorem box17503_10_gram1731_checked : box17503_10_gram1731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1730_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1731_run box17503_10_gram1731_left_eq box17503_10_gram1731_right_eq box17503_10_gram1732_checked box17503_10_gram1735_checked

private def box17503_10_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1730_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_10_gram1748_run0 : Option (Grid 11) := box17503_10_gram1748_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1748_run0_eq : (box17503_10_gram1730_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_10_gram1748_run0 := by decide +kernel

private theorem box17503_10_gram1748_run : box17503_10_gram1730_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_10_gram1748_run0 :=
  box17503_10_gram1748_run0_eq

private def box17503_10_gram1748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1748_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1748_left : Option (Grid 11) := box17503_10_gram1748_leftRows.map Grid.ofRows
private theorem box17503_10_gram1748_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1748_run0 0 0 1 8 (126034387028458) false = box17503_10_gram1748_left := by decide +kernel

private def box17503_10_gram1748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1748_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1748_right : Option (Grid 11) := box17503_10_gram1748_rightRows.map Grid.ofRows
private theorem box17503_10_gram1748_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1748_run0 0 0 1 8 (126034387028458) true = box17503_10_gram1748_right := by decide +kernel

private def box17503_10_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1748_left.bind (run row17503Orientation.signs 8 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840431093a8918487a3a943a3418431403184a0431093814381a941403184a04310403143109184438184a0a08140818031))).map Grid.toRows)
private def box17503_10_gram1749_run0 : Option (Grid 11) := box17503_10_gram1749_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1749_run0_eq : (box17503_10_gram1748_left.bind (run row17503Orientation.signs 8 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840431093a8918487a3a943a3418431403184a0431093814381a941403184a04310403143109184438184a0a08140818031)) = box17503_10_gram1749_run0 := by decide +kernel

private def box17503_10_gram1749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1749_run0.bind (run row17503Orientation.signs 8 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840431093a8918487a3a943a3418431403184a0431093814381a941403184a04310))).map Grid.toRows)
private def box17503_10_gram1749_run8 : Option (Grid 11) := box17503_10_gram1749_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1749_run8_eq : (box17503_10_gram1749_run0.bind (run row17503Orientation.signs 8 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840431093a8918487a3a943a3418431403184a0431093814381a941403184a04310)) = box17503_10_gram1749_run8 := by decide +kernel

private def box17503_10_gram1749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1749_run8.bind (run row17503Orientation.signs 8 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840431093a8918487a3a943a34184314031))).map Grid.toRows)
private def box17503_10_gram1749_run16 : Option (Grid 11) := box17503_10_gram1749_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1749_run16_eq : (box17503_10_gram1749_run8.bind (run row17503Orientation.signs 8 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840431093a8918487a3a943a34184314031)) = box17503_10_gram1749_run16 := by decide +kernel

private def box17503_10_gram1749_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1749_run16.bind (run row17503Orientation.signs 8 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840))).map Grid.toRows)
private def box17503_10_gram1749_run24 : Option (Grid 11) := box17503_10_gram1749_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1749_run24_eq : (box17503_10_gram1749_run16.bind (run row17503Orientation.signs 8 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840)) = box17503_10_gram1749_run24 := by decide +kernel

private def box17503_10_gram1749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1749_run24.bind (run row17503Orientation.signs 8 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a840431072969184))).map Grid.toRows)
private def box17503_10_gram1749_run32 : Option (Grid 11) := box17503_10_gram1749_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1749_run32_eq : (box17503_10_gram1749_run24.bind (run row17503Orientation.signs 8 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a840431072969184)) = box17503_10_gram1749_run32 := by decide +kernel

private def box17503_10_gram1749_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1749_run32.bind (run row17503Orientation.signs 8 0x90629231903121a0a290a94093a89076a94360729031972170a87296))).map Grid.toRows)
private def box17503_10_gram1749_run40 : Option (Grid 11) := box17503_10_gram1749_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1749_run40_eq : (box17503_10_gram1749_run32.bind (run row17503Orientation.signs 8 0x90629231903121a0a290a94093a89076a94360729031972170a87296)) = box17503_10_gram1749_run40 := by decide +kernel

private def box17503_10_gram1749_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1749_run40.bind (run row17503Orientation.signs 6 0x90629231903121a0a290a940))).map Grid.toRows)
private def box17503_10_gram1749_run48 : Option (Grid 11) := box17503_10_gram1749_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1749_run48_eq : (box17503_10_gram1749_run40.bind (run row17503Orientation.signs 6 0x90629231903121a0a290a940)) = box17503_10_gram1749_run48 := by decide +kernel

private theorem box17503_10_gram1749_run : box17503_10_gram1748_left.bind (run row17503Orientation.signs 54 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840431093a8918487a3a943a3418431403184a0431093814381a941403184a04310403143109184438184a0a08140818031) = box17503_10_gram1749_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840431093a8918487a3a943a3418431403184a0431093814381a941403184a04310403143109184438184a0a08140818031 box17503_10_gram1749_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840431093a8918487a3a943a3418431403184a0431093814381a941403184a04310 box17503_10_gram1749_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840431093a8918487a3a943a34184314031 box17503_10_gram1749_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840 box17503_10_gram1749_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a840431072969184 box17503_10_gram1749_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x90629231903121a0a290a94093a89076a94360729031972170a87296 box17503_10_gram1749_run40_eq (box17503_10_gram1749_run48_eq))))))

def box17503_10_gram1749 : Tree 11 := .close 54 0x90629231903121a0a290a94093a89076a94360729031972170a872969184978192718431a84043107296918487a371839781a341843192314031a840431093a8918487a3a943a3418431403184a0431093814381a941403184a04310403143109184438184a0a08140818031
private theorem box17503_10_gram1749_checked : box17503_10_gram1749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1748_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1749_run (by decide +kernel)

private def box17503_10_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1748_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_10_gram1750_run0 : Option (Grid 11) := box17503_10_gram1750_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1750_run0_eq : (box17503_10_gram1748_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_10_gram1750_run0 := by decide +kernel

private theorem box17503_10_gram1750_run : box17503_10_gram1748_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_10_gram1750_run0 :=
  box17503_10_gram1750_run0_eq

private def box17503_10_gram1750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1750_run0 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1750_left : Option (Grid 11) := box17503_10_gram1750_leftRows.map Grid.ofRows
private theorem box17503_10_gram1750_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1750_run0 0 0 8 10 (-11066392646451) false = box17503_10_gram1750_left := by decide +kernel

private def box17503_10_gram1750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1750_run0 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1750_right : Option (Grid 11) := box17503_10_gram1750_rightRows.map Grid.ofRows
private theorem box17503_10_gram1750_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1750_run0 0 0 8 10 (-11066392646451) true = box17503_10_gram1750_right := by decide +kernel

private def box17503_10_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1750_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_10_gram1751_run0 : Option (Grid 11) := box17503_10_gram1751_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1751_run0_eq : (box17503_10_gram1750_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_10_gram1751_run0 := by decide +kernel

private theorem box17503_10_gram1751_run : box17503_10_gram1750_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_10_gram1751_run0 :=
  box17503_10_gram1751_run0_eq

private def box17503_10_gram1751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1751_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1751_left : Option (Grid 11) := box17503_10_gram1751_leftRows.map Grid.ofRows
private theorem box17503_10_gram1751_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1751_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1751_left := by decide +kernel

private def box17503_10_gram1751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1751_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1751_right : Option (Grid 11) := box17503_10_gram1751_rightRows.map Grid.ofRows
private theorem box17503_10_gram1751_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1751_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1751_right := by decide +kernel

private def box17503_10_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1751_left.bind (run row17503Orientation.signs 8 0x8094906260329231321021a44293923132402130429882a032404298a285923182a042a032a8a28582a0a28582a0a285938182a091844381a25184a0431051a840a1a081))).map Grid.toRows)
private def box17503_10_gram1752_run0 : Option (Grid 11) := box17503_10_gram1752_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1752_run0_eq : (box17503_10_gram1751_left.bind (run row17503Orientation.signs 8 0x8094906260329231321021a44293923132402130429882a032404298a285923182a042a032a8a28582a0a28582a0a285938182a091844381a25184a0431051a840a1a081)) = box17503_10_gram1752_run0 := by decide +kernel

private def box17503_10_gram1752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1752_run0.bind (run row17503Orientation.signs 8 0x8094906260329231321021a44293923132402130429882a032404298a285923182a042a032a8a28582a0a28582a0a285938182a0))).map Grid.toRows)
private def box17503_10_gram1752_run8 : Option (Grid 11) := box17503_10_gram1752_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1752_run8_eq : (box17503_10_gram1752_run0.bind (run row17503Orientation.signs 8 0x8094906260329231321021a44293923132402130429882a032404298a285923182a042a032a8a28582a0a28582a0a285938182a0)) = box17503_10_gram1752_run8 := by decide +kernel

private def box17503_10_gram1752_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1752_run8.bind (run row17503Orientation.signs 8 0x8094906260329231321021a44293923132402130429882a032404298a285923182a042a0))).map Grid.toRows)
private def box17503_10_gram1752_run16 : Option (Grid 11) := box17503_10_gram1752_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1752_run16_eq : (box17503_10_gram1752_run8.bind (run row17503Orientation.signs 8 0x8094906260329231321021a44293923132402130429882a032404298a285923182a042a0)) = box17503_10_gram1752_run16 := by decide +kernel

private def box17503_10_gram1752_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1752_run16.bind (run row17503Orientation.signs 8 0x8094906260329231321021a44293923132402130))).map Grid.toRows)
private def box17503_10_gram1752_run24 : Option (Grid 11) := box17503_10_gram1752_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1752_run24_eq : (box17503_10_gram1752_run16.bind (run row17503Orientation.signs 8 0x8094906260329231321021a44293923132402130)) = box17503_10_gram1752_run24 := by decide +kernel

private def box17503_10_gram1752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1752_run24.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_10_gram1752_run32 : Option (Grid 11) := box17503_10_gram1752_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1752_run32_eq : (box17503_10_gram1752_run24.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_10_gram1752_run32 := by decide +kernel

private theorem box17503_10_gram1752_run : box17503_10_gram1751_left.bind (run row17503Orientation.signs 34 0x8094906260329231321021a44293923132402130429882a032404298a285923182a042a032a8a28582a0a28582a0a285938182a091844381a25184a0431051a840a1a081) = box17503_10_gram1752_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8094906260329231321021a44293923132402130429882a032404298a285923182a042a032a8a28582a0a28582a0a285938182a091844381a25184a0431051a840a1a081 box17503_10_gram1752_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8094906260329231321021a44293923132402130429882a032404298a285923182a042a032a8a28582a0a28582a0a285938182a0 box17503_10_gram1752_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8094906260329231321021a44293923132402130429882a032404298a285923182a042a0 box17503_10_gram1752_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8094906260329231321021a44293923132402130 box17503_10_gram1752_run24_eq (box17503_10_gram1752_run32_eq))))

def box17503_10_gram1752 : Tree 11 := .close 34 0x8094906260329231321021a44293923132402130429882a032404298a285923182a042a032a8a28582a0a28582a0a285938182a091844381a25184a0431051a840a1a081
private theorem box17503_10_gram1752_checked : box17503_10_gram1752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1751_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1752_run (by decide +kernel)

private def box17503_10_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1751_right.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a0a285923182a021a0a28582a0a285328582a0a28582a0a285938182a053a891844381a25184a051a851a454a140a1a041))).map Grid.toRows)
private def box17503_10_gram1753_run0 : Option (Grid 11) := box17503_10_gram1753_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1753_run0_eq : (box17503_10_gram1751_right.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a0a285923182a021a0a28582a0a285328582a0a28582a0a285938182a053a891844381a25184a051a851a454a140a1a041)) = box17503_10_gram1753_run0 := by decide +kernel

private def box17503_10_gram1753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1753_run0.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a0a285923182a021a0a28582a0a285328582a0a28582a0a285938182a053a89184))).map Grid.toRows)
private def box17503_10_gram1753_run8 : Option (Grid 11) := box17503_10_gram1753_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1753_run8_eq : (box17503_10_gram1753_run0.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a0a285923182a021a0a28582a0a285328582a0a28582a0a285938182a053a89184)) = box17503_10_gram1753_run8 := by decide +kernel

private def box17503_10_gram1753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1753_run8.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a0a285923182a021a0a28582a0a2853285))).map Grid.toRows)
private def box17503_10_gram1753_run16 : Option (Grid 11) := box17503_10_gram1753_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1753_run16_eq : (box17503_10_gram1753_run8.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a0a285923182a021a0a28582a0a2853285)) = box17503_10_gram1753_run16 := by decide +kernel

private def box17503_10_gram1753_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1753_run16.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1753_run24 : Option (Grid 11) := box17503_10_gram1753_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1753_run24_eq : (box17503_10_gram1753_run16.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a0)) = box17503_10_gram1753_run24 := by decide +kernel

private def box17503_10_gram1753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1753_run24.bind (run row17503Orientation.signs 2 0x4298a285))).map Grid.toRows)
private def box17503_10_gram1753_run32 : Option (Grid 11) := box17503_10_gram1753_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1753_run32_eq : (box17503_10_gram1753_run24.bind (run row17503Orientation.signs 2 0x4298a285)) = box17503_10_gram1753_run32 := by decide +kernel

private theorem box17503_10_gram1753_run : box17503_10_gram1751_right.bind (run row17503Orientation.signs 34 0x4298a28582a042a0a28582a0a28582a0a28582a0a285923182a021a0a28582a0a285328582a0a28582a0a285938182a053a891844381a25184a051a851a454a140a1a041) = box17503_10_gram1753_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x4298a28582a042a0a28582a0a28582a0a28582a0a285923182a021a0a28582a0a285328582a0a28582a0a285938182a053a891844381a25184a051a851a454a140a1a041 box17503_10_gram1753_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x4298a28582a042a0a28582a0a28582a0a28582a0a285923182a021a0a28582a0a285328582a0a28582a0a285938182a053a89184 box17503_10_gram1753_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x4298a28582a042a0a28582a0a28582a0a28582a0a285923182a021a0a28582a0a2853285 box17503_10_gram1753_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x4298a28582a042a0a28582a0a28582a0a28582a0 box17503_10_gram1753_run24_eq (box17503_10_gram1753_run32_eq))))

private def box17503_10_gram1753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1753_run32 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1753_left : Option (Grid 11) := box17503_10_gram1753_leftRows.map Grid.ofRows
private theorem box17503_10_gram1753_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1753_run32 0 0 1 8 (138186364133098) false = box17503_10_gram1753_left := by decide +kernel

private def box17503_10_gram1753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1753_run32 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1753_right : Option (Grid 11) := box17503_10_gram1753_rightRows.map Grid.ofRows
private theorem box17503_10_gram1753_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1753_run32 0 0 1 8 (138186364133098) true = box17503_10_gram1753_right := by decide +kernel

private def box17503_10_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1753_left.bind (run row17503Orientation.signs 8 0x80949062603290814081923184a032a021a0a380a285918484a19381a081803182a0))).map Grid.toRows)
private def box17503_10_gram1754_run0 : Option (Grid 11) := box17503_10_gram1754_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1754_run0_eq : (box17503_10_gram1753_left.bind (run row17503Orientation.signs 8 0x80949062603290814081923184a032a021a0a380a285918484a19381a081803182a0)) = box17503_10_gram1754_run0 := by decide +kernel

private def box17503_10_gram1754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1754_run0.bind (run row17503Orientation.signs 8 0x80949062603290814081923184a032a021a0))).map Grid.toRows)
private def box17503_10_gram1754_run8 : Option (Grid 11) := box17503_10_gram1754_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1754_run8_eq : (box17503_10_gram1754_run0.bind (run row17503Orientation.signs 8 0x80949062603290814081923184a032a021a0)) = box17503_10_gram1754_run8 := by decide +kernel

private def box17503_10_gram1754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1754_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram1754_run16 : Option (Grid 11) := box17503_10_gram1754_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1754_run16_eq : (box17503_10_gram1754_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram1754_run16 := by decide +kernel

private theorem box17503_10_gram1754_run : box17503_10_gram1753_left.bind (run row17503Orientation.signs 17 0x80949062603290814081923184a032a021a0a380a285918484a19381a081803182a0) = box17503_10_gram1754_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x80949062603290814081923184a032a021a0a380a285918484a19381a081803182a0 box17503_10_gram1754_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x80949062603290814081923184a032a021a0 box17503_10_gram1754_run8_eq (box17503_10_gram1754_run16_eq))

def box17503_10_gram1754 : Tree 11 := .close 17 0x80949062603290814081923184a032a021a0a380a285918484a19381a081803182a0
private theorem box17503_10_gram1754_checked : box17503_10_gram1754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1753_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1754_run (by decide +kernel)

private def box17503_10_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1753_right.bind (run row17503Orientation.signs 8 0x21a4a293429342a021a0324093a84298a9439243a981a38193814381a081408180313240))).map Grid.toRows)
private def box17503_10_gram1755_run0 : Option (Grid 11) := box17503_10_gram1755_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1755_run0_eq : (box17503_10_gram1753_right.bind (run row17503Orientation.signs 8 0x21a4a293429342a021a0324093a84298a9439243a981a38193814381a081408180313240)) = box17503_10_gram1755_run0 := by decide +kernel

private def box17503_10_gram1755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1755_run0.bind (run row17503Orientation.signs 8 0x21a4a293429342a021a0324093a84298a9439243))).map Grid.toRows)
private def box17503_10_gram1755_run8 : Option (Grid 11) := box17503_10_gram1755_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1755_run8_eq : (box17503_10_gram1755_run0.bind (run row17503Orientation.signs 8 0x21a4a293429342a021a0324093a84298a9439243)) = box17503_10_gram1755_run8 := by decide +kernel

private def box17503_10_gram1755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1755_run8.bind (run row17503Orientation.signs 2 0x21a4a293))).map Grid.toRows)
private def box17503_10_gram1755_run16 : Option (Grid 11) := box17503_10_gram1755_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1755_run16_eq : (box17503_10_gram1755_run8.bind (run row17503Orientation.signs 2 0x21a4a293)) = box17503_10_gram1755_run16 := by decide +kernel

private theorem box17503_10_gram1755_run : box17503_10_gram1753_right.bind (run row17503Orientation.signs 18 0x21a4a293429342a021a0324093a84298a9439243a981a38193814381a081408180313240) = box17503_10_gram1755_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a4a293429342a021a0324093a84298a9439243a981a38193814381a081408180313240 box17503_10_gram1755_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a4a293429342a021a0324093a84298a9439243 box17503_10_gram1755_run8_eq (box17503_10_gram1755_run16_eq))

def box17503_10_gram1755 : Tree 11 := .close 18 0x21a4a293429342a021a0324093a84298a9439243a981a38193814381a081408180313240
private theorem box17503_10_gram1755_checked : box17503_10_gram1755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1753_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1755_run (by decide +kernel)

def box17503_10_gram1753 : Tree 11 := .split 34 0x4298a28582a042a0a28582a0a28582a0a28582a0a285923182a021a0a28582a0a285328582a0a28582a0a285938182a053a891844381a25184a051a851a454a140a1a041 1 8 (138186364133098) box17503_10_gram1754 box17503_10_gram1755
private theorem box17503_10_gram1753_checked : box17503_10_gram1753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1751_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1753_run box17503_10_gram1753_left_eq box17503_10_gram1753_right_eq box17503_10_gram1754_checked box17503_10_gram1755_checked

def box17503_10_gram1751 : Tree 11 := .split 1 0x51a4 1 10 (161370278254329) box17503_10_gram1752 box17503_10_gram1753
private theorem box17503_10_gram1751_checked : box17503_10_gram1751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1750_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1751_run box17503_10_gram1751_left_eq box17503_10_gram1751_right_eq box17503_10_gram1752_checked box17503_10_gram1753_checked

private def box17503_10_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1750_right.bind (run row17503Orientation.signs 7 0x51a454a884a04031a2854381a081))).map Grid.toRows)
private def box17503_10_gram1756_run0 : Option (Grid 11) := box17503_10_gram1756_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1756_run0_eq : (box17503_10_gram1750_right.bind (run row17503Orientation.signs 7 0x51a454a884a04031a2854381a081)) = box17503_10_gram1756_run0 := by decide +kernel

private theorem box17503_10_gram1756_run : box17503_10_gram1750_right.bind (run row17503Orientation.signs 7 0x51a454a884a04031a2854381a081) = box17503_10_gram1756_run0 :=
  box17503_10_gram1756_run0_eq

private def box17503_10_gram1756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1756_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1756_left : Option (Grid 11) := box17503_10_gram1756_leftRows.map Grid.ofRows
private theorem box17503_10_gram1756_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1756_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1756_left := by decide +kernel

private def box17503_10_gram1756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1756_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1756_right : Option (Grid 11) := box17503_10_gram1756_rightRows.map Grid.ofRows
private theorem box17503_10_gram1756_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1756_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1756_right := by decide +kernel

private def box17503_10_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1756_left.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381a251403182a0213075a851a4918432544381a251425184a054a021a0a380431095a853a851a850a840a1a981a381a081))).map Grid.toRows)
private def box17503_10_gram1757_run0 : Option (Grid 11) := box17503_10_gram1757_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1757_run0_eq : (box17503_10_gram1756_left.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381a251403182a0213075a851a4918432544381a251425184a054a021a0a380431095a853a851a850a840a1a981a381a081)) = box17503_10_gram1757_run0 := by decide +kernel

private def box17503_10_gram1757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1757_run0.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381a251403182a0213075a851a4918432544381a251425184a054a021a0a3804310))).map Grid.toRows)
private def box17503_10_gram1757_run8 : Option (Grid 11) := box17503_10_gram1757_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1757_run8_eq : (box17503_10_gram1757_run0.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381a251403182a0213075a851a4918432544381a251425184a054a021a0a3804310)) = box17503_10_gram1757_run8 := by decide +kernel

private def box17503_10_gram1757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1757_run8.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381a251403182a0213075a851a491843254))).map Grid.toRows)
private def box17503_10_gram1757_run16 : Option (Grid 11) := box17503_10_gram1757_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1757_run16_eq : (box17503_10_gram1757_run8.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381a251403182a0213075a851a491843254)) = box17503_10_gram1757_run16 := by decide +kernel

private def box17503_10_gram1757_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1757_run16.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381))).map Grid.toRows)
private def box17503_10_gram1757_run24 : Option (Grid 11) := box17503_10_gram1757_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1757_run24_eq : (box17503_10_gram1757_run16.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381)) = box17503_10_gram1757_run24 := by decide +kernel

private def box17503_10_gram1757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1757_run24.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251))).map Grid.toRows)
private def box17503_10_gram1757_run32 : Option (Grid 11) := box17503_10_gram1757_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1757_run32_eq : (box17503_10_gram1757_run24.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251)) = box17503_10_gram1757_run32 := by decide +kernel

private def box17503_10_gram1757_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1757_run32.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251))).map Grid.toRows)
private def box17503_10_gram1757_run40 : Option (Grid 11) := box17503_10_gram1757_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1757_run40_eq : (box17503_10_gram1757_run32.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251)) = box17503_10_gram1757_run40 := by decide +kernel

private def box17503_10_gram1757_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1757_run40.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a2514251))).map Grid.toRows)
private def box17503_10_gram1757_run48 : Option (Grid 11) := box17503_10_gram1757_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1757_run48_eq : (box17503_10_gram1757_run40.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a2514251)) = box17503_10_gram1757_run48 := by decide +kernel

private def box17503_10_gram1757_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1757_run48.bind (run row17503Orientation.signs 8 0x973272919761726193212130612032106198605421938692659260329581923132402130431042987251))).map Grid.toRows)
private def box17503_10_gram1757_run56 : Option (Grid 11) := box17503_10_gram1757_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1757_run56_eq : (box17503_10_gram1757_run48.bind (run row17503Orientation.signs 8 0x973272919761726193212130612032106198605421938692659260329581923132402130431042987251)) = box17503_10_gram1757_run56 := by decide +kernel

private def box17503_10_gram1757_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1757_run56.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592))).map Grid.toRows)
private def box17503_10_gram1757_run64 : Option (Grid 11) := box17503_10_gram1757_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1757_run64_eq : (box17503_10_gram1757_run56.bind (run row17503Orientation.signs 8 0x9732729197617261932121306120321061986054219386926592)) = box17503_10_gram1757_run64 := by decide +kernel

private def box17503_10_gram1757_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1757_run64.bind (run row17503Orientation.signs 5 0x97327291976172619321))).map Grid.toRows)
private def box17503_10_gram1757_run72 : Option (Grid 11) := box17503_10_gram1757_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1757_run72_eq : (box17503_10_gram1757_run64.bind (run row17503Orientation.signs 5 0x97327291976172619321)) = box17503_10_gram1757_run72 := by decide +kernel

private theorem box17503_10_gram1757_run : box17503_10_gram1756_left.bind (run row17503Orientation.signs 77 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381a251403182a0213075a851a4918432544381a251425184a054a021a0a380431095a853a851a850a840a1a981a381a081) = box17503_10_gram1757_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381a251403182a0213075a851a4918432544381a251425184a054a021a0a380431095a853a851a850a840a1a981a381a081 box17503_10_gram1757_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381a251403182a0213075a851a4918432544381a251425184a054a021a0a3804310 box17503_10_gram1757_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381a251403182a0213075a851a491843254 box17503_10_gram1757_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381 box17503_10_gram1757_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251 box17503_10_gram1757_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251 box17503_10_gram1757_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a2514251 box17503_10_gram1757_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x973272919761726193212130612032106198605421938692659260329581923132402130431042987251 box17503_10_gram1757_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x9732729197617261932121306120321061986054219386926592 box17503_10_gram1757_run64_eq (box17503_10_gram1757_run72_eq)))))))))

def box17503_10_gram1757 : Tree 11 := .close 77 0x9732729197617261932121306120321061986054219386926592603295819231324021304310429872514251923182a0324021304298a25142519231403154a082a032a021304310a251403132a021304310328551a49184a251403184a054a082a02130431032859381a251403182a0213075a851a4918432544381a251425184a054a021a0a380431095a853a851a850a840a1a981a381a081
private theorem box17503_10_gram1757_checked : box17503_10_gram1757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1756_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1757_run (by decide +kernel)

private def box17503_10_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1756_right.bind (run row17503Orientation.signs 8 0x32a0a251213032a0328582a0a2512130328551a454a1938182a053a851a4918454a1a25184a0a38051a851a440a1a041))).map Grid.toRows)
private def box17503_10_gram1758_run0 : Option (Grid 11) := box17503_10_gram1758_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1758_run0_eq : (box17503_10_gram1756_right.bind (run row17503Orientation.signs 8 0x32a0a251213032a0328582a0a2512130328551a454a1938182a053a851a4918454a1a25184a0a38051a851a440a1a041)) = box17503_10_gram1758_run0 := by decide +kernel

private def box17503_10_gram1758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1758_run0.bind (run row17503Orientation.signs 8 0x32a0a251213032a0328582a0a2512130328551a454a1938182a053a851a49184))).map Grid.toRows)
private def box17503_10_gram1758_run8 : Option (Grid 11) := box17503_10_gram1758_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1758_run8_eq : (box17503_10_gram1758_run0.bind (run row17503Orientation.signs 8 0x32a0a251213032a0328582a0a2512130328551a454a1938182a053a851a49184)) = box17503_10_gram1758_run8 := by decide +kernel

private def box17503_10_gram1758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1758_run8.bind (run row17503Orientation.signs 8 0x32a0a251213032a0328582a0a2512130))).map Grid.toRows)
private def box17503_10_gram1758_run16 : Option (Grid 11) := box17503_10_gram1758_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1758_run16_eq : (box17503_10_gram1758_run8.bind (run row17503Orientation.signs 8 0x32a0a251213032a0328582a0a2512130)) = box17503_10_gram1758_run16 := by decide +kernel

private theorem box17503_10_gram1758_run : box17503_10_gram1756_right.bind (run row17503Orientation.signs 24 0x32a0a251213032a0328582a0a2512130328551a454a1938182a053a851a4918454a1a25184a0a38051a851a440a1a041) = box17503_10_gram1758_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x32a0a251213032a0328582a0a2512130328551a454a1938182a053a851a4918454a1a25184a0a38051a851a440a1a041 box17503_10_gram1758_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x32a0a251213032a0328582a0a2512130328551a454a1938182a053a851a49184 box17503_10_gram1758_run8_eq (box17503_10_gram1758_run16_eq))

private def box17503_10_gram1758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1758_run16 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1758_left : Option (Grid 11) := box17503_10_gram1758_leftRows.map Grid.ofRows
private theorem box17503_10_gram1758_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1758_run16 0 0 1 8 (138186364133098) false = box17503_10_gram1758_left := by decide +kernel

private def box17503_10_gram1758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1758_run16 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1758_right : Option (Grid 11) := box17503_10_gram1758_rightRows.map Grid.ofRows
private theorem box17503_10_gram1758_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1758_run16 0 0 1 8 (138186364133098) true = box17503_10_gram1758_right := by decide +kernel

private def box17503_10_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1758_left.bind (run row17503Orientation.signs 8 0x8094906260329231403184a032a0a38093814381a08180312130))).map Grid.toRows)
private def box17503_10_gram1759_run0 : Option (Grid 11) := box17503_10_gram1759_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1759_run0_eq : (box17503_10_gram1758_left.bind (run row17503Orientation.signs 8 0x8094906260329231403184a032a0a38093814381a08180312130)) = box17503_10_gram1759_run0 := by decide +kernel

private def box17503_10_gram1759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1759_run0.bind (run row17503Orientation.signs 5 0x80949062603292314031))).map Grid.toRows)
private def box17503_10_gram1759_run8 : Option (Grid 11) := box17503_10_gram1759_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1759_run8_eq : (box17503_10_gram1759_run0.bind (run row17503Orientation.signs 5 0x80949062603292314031)) = box17503_10_gram1759_run8 := by decide +kernel

private theorem box17503_10_gram1759_run : box17503_10_gram1758_left.bind (run row17503Orientation.signs 13 0x8094906260329231403184a032a0a38093814381a08180312130) = box17503_10_gram1759_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8094906260329231403184a032a0a38093814381a08180312130 box17503_10_gram1759_run0_eq (box17503_10_gram1759_run8_eq)

def box17503_10_gram1759 : Tree 11 := .close 13 0x8094906260329231403184a032a0a38093814381a08180312130
private theorem box17503_10_gram1759_checked : box17503_10_gram1759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1758_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1759_run (by decide +kernel)

private def box17503_10_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1758_right.bind (run row17503Orientation.signs 8 0x943242a13291a251a24192312130432032109184215442939231403184a054a032a0a38093a851a850a84298a943a981a3814381a081a25142519231803182a02130))).map Grid.toRows)
private def box17503_10_gram1760_run0 : Option (Grid 11) := box17503_10_gram1760_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1760_run0_eq : (box17503_10_gram1758_right.bind (run row17503Orientation.signs 8 0x943242a13291a251a24192312130432032109184215442939231403184a054a032a0a38093a851a850a84298a943a981a3814381a081a25142519231803182a02130)) = box17503_10_gram1760_run0 := by decide +kernel

private def box17503_10_gram1760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1760_run0.bind (run row17503Orientation.signs 8 0x943242a13291a251a24192312130432032109184215442939231403184a054a032a0a38093a851a850a84298a943a981a381))).map Grid.toRows)
private def box17503_10_gram1760_run8 : Option (Grid 11) := box17503_10_gram1760_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1760_run8_eq : (box17503_10_gram1760_run0.bind (run row17503Orientation.signs 8 0x943242a13291a251a24192312130432032109184215442939231403184a054a032a0a38093a851a850a84298a943a981a381)) = box17503_10_gram1760_run8 := by decide +kernel

private def box17503_10_gram1760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1760_run8.bind (run row17503Orientation.signs 8 0x943242a13291a251a24192312130432032109184215442939231403184a054a032a0))).map Grid.toRows)
private def box17503_10_gram1760_run16 : Option (Grid 11) := box17503_10_gram1760_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1760_run16_eq : (box17503_10_gram1760_run8.bind (run row17503Orientation.signs 8 0x943242a13291a251a24192312130432032109184215442939231403184a054a032a0)) = box17503_10_gram1760_run16 := by decide +kernel

private def box17503_10_gram1760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1760_run16.bind (run row17503Orientation.signs 8 0x943242a13291a251a2419231213043203210))).map Grid.toRows)
private def box17503_10_gram1760_run24 : Option (Grid 11) := box17503_10_gram1760_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1760_run24_eq : (box17503_10_gram1760_run16.bind (run row17503Orientation.signs 8 0x943242a13291a251a2419231213043203210)) = box17503_10_gram1760_run24 := by decide +kernel

private def box17503_10_gram1760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1760_run24.bind (run row17503Orientation.signs 1 0x9432))).map Grid.toRows)
private def box17503_10_gram1760_run32 : Option (Grid 11) := box17503_10_gram1760_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1760_run32_eq : (box17503_10_gram1760_run24.bind (run row17503Orientation.signs 1 0x9432)) = box17503_10_gram1760_run32 := by decide +kernel

private theorem box17503_10_gram1760_run : box17503_10_gram1758_right.bind (run row17503Orientation.signs 33 0x943242a13291a251a24192312130432032109184215442939231403184a054a032a0a38093a851a850a84298a943a981a3814381a081a25142519231803182a02130) = box17503_10_gram1760_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x943242a13291a251a24192312130432032109184215442939231403184a054a032a0a38093a851a850a84298a943a981a3814381a081a25142519231803182a02130 box17503_10_gram1760_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x943242a13291a251a24192312130432032109184215442939231403184a054a032a0a38093a851a850a84298a943a981a381 box17503_10_gram1760_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x943242a13291a251a24192312130432032109184215442939231403184a054a032a0 box17503_10_gram1760_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x943242a13291a251a2419231213043203210 box17503_10_gram1760_run24_eq (box17503_10_gram1760_run32_eq))))

def box17503_10_gram1760 : Tree 11 := .close 33 0x943242a13291a251a24192312130432032109184215442939231403184a054a032a0a38093a851a850a84298a943a981a3814381a081a25142519231803182a02130
private theorem box17503_10_gram1760_checked : box17503_10_gram1760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1758_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1760_run (by decide +kernel)

def box17503_10_gram1758 : Tree 11 := .split 24 0x32a0a251213032a0328582a0a2512130328551a454a1938182a053a851a4918454a1a25184a0a38051a851a440a1a041 1 8 (138186364133098) box17503_10_gram1759 box17503_10_gram1760
private theorem box17503_10_gram1758_checked : box17503_10_gram1758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1756_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1758_run box17503_10_gram1758_left_eq box17503_10_gram1758_right_eq box17503_10_gram1759_checked box17503_10_gram1760_checked

def box17503_10_gram1756 : Tree 11 := .split 7 0x51a454a884a04031a2854381a081 1 10 (161370278254329) box17503_10_gram1757 box17503_10_gram1758
private theorem box17503_10_gram1756_checked : box17503_10_gram1756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1750_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1756_run box17503_10_gram1756_left_eq box17503_10_gram1756_right_eq box17503_10_gram1757_checked box17503_10_gram1758_checked

def box17503_10_gram1750 : Tree 11 := .split 2 0xa0818031 8 10 (-11066392646451) box17503_10_gram1751 box17503_10_gram1756
private theorem box17503_10_gram1750_checked : box17503_10_gram1750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1748_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1750_run box17503_10_gram1750_left_eq box17503_10_gram1750_right_eq box17503_10_gram1751_checked box17503_10_gram1756_checked

def box17503_10_gram1748 : Tree 11 := .split 1 0x84a1 1 8 (126034387028458) box17503_10_gram1749 box17503_10_gram1750
private theorem box17503_10_gram1748_checked : box17503_10_gram1748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1730_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1748_run box17503_10_gram1748_left_eq box17503_10_gram1748_right_eq box17503_10_gram1749_checked box17503_10_gram1750_checked

def box17503_10_gram1730 : Tree 11 := .split 0 0x0 8 10 (-23591716447108) box17503_10_gram1731 box17503_10_gram1748
theorem box17503_10_gram1730_checked : box17503_10_gram1730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1729_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1730_run box17503_10_gram1730_left_eq box17503_10_gram1730_right_eq box17503_10_gram1731_checked box17503_10_gram1748_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

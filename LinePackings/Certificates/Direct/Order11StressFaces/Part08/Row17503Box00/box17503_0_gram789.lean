module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram788_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram789_run0 : Option (Grid 11) := box17503_0_gram789_run0Rows.map Grid.ofRows
private theorem box17503_0_gram789_run0_eq : (box17503_0_gram788_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram789_run0 := by decide +kernel

private theorem box17503_0_gram789_run : box17503_0_gram788_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram789_run0 :=
  box17503_0_gram789_run0_eq

private def box17503_0_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram789_run0 0 0 1 10 (168634836135957) false).map Grid.toRows)
private def box17503_0_gram789_left : Option (Grid 11) := box17503_0_gram789_leftRows.map Grid.ofRows
private theorem box17503_0_gram789_left_eq : splitChild? row17503Orientation.signs box17503_0_gram789_run0 0 0 1 10 (168634836135957) false = box17503_0_gram789_left := by decide +kernel

private def box17503_0_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram789_run0 0 0 1 10 (168634836135957) true).map Grid.toRows)
private def box17503_0_gram789_right : Option (Grid 11) := box17503_0_gram789_rightRows.map Grid.ofRows
private theorem box17503_0_gram789_right_eq : splitChild? row17503Orientation.signs box17503_0_gram789_run0 0 0 1 10 (168634836135957) true = box17503_0_gram789_right := by decide +kernel

private theorem box17503_0_gram790_run : box17503_0_gram789_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram789_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram789_left

private def box17503_0_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram789_left 0 0 8 10 (-12558258973618) false).map Grid.toRows)
private def box17503_0_gram790_left : Option (Grid 11) := box17503_0_gram790_leftRows.map Grid.ofRows
private theorem box17503_0_gram790_left_eq : splitChild? row17503Orientation.signs box17503_0_gram789_left 0 0 8 10 (-12558258973618) false = box17503_0_gram790_left := by decide +kernel

private def box17503_0_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram789_left 0 0 8 10 (-12558258973618) true).map Grid.toRows)
private def box17503_0_gram790_right : Option (Grid 11) := box17503_0_gram790_rightRows.map Grid.ofRows
private theorem box17503_0_gram790_right_eq : splitChild? row17503Orientation.signs box17503_0_gram789_left 0 0 8 10 (-12558258973618) true = box17503_0_gram790_right := by decide +kernel

private def box17503_0_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram790_left.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_0_gram791_run0 : Option (Grid 11) := box17503_0_gram791_run0Rows.map Grid.ofRows
private theorem box17503_0_gram791_run0_eq : (box17503_0_gram790_left.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_0_gram791_run0 := by decide +kernel

private theorem box17503_0_gram791_run : box17503_0_gram790_left.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_0_gram791_run0 :=
  box17503_0_gram791_run0_eq

private def box17503_0_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram791_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram791_left : Option (Grid 11) := box17503_0_gram791_leftRows.map Grid.ofRows
private theorem box17503_0_gram791_left_eq : splitChild? row17503Orientation.signs box17503_0_gram791_run0 0 0 1 8 (119229662738392) false = box17503_0_gram791_left := by decide +kernel

private def box17503_0_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram791_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram791_right : Option (Grid 11) := box17503_0_gram791_rightRows.map Grid.ofRows
private theorem box17503_0_gram791_right_eq : splitChild? row17503Orientation.signs box17503_0_gram791_run0 0 0 1 8 (119229662738392) true = box17503_0_gram791_right := by decide +kernel

private def box17503_0_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram791_left.bind (run row17503Orientation.signs 8 0x943232919381923142a032a021a0a24043104298a285928591849381408184a082a042a09580a380a25050a891a490a440a1a981a0818031))).map Grid.toRows)
private def box17503_0_gram792_run0 : Option (Grid 11) := box17503_0_gram792_run0Rows.map Grid.ofRows
private theorem box17503_0_gram792_run0_eq : (box17503_0_gram791_left.bind (run row17503Orientation.signs 8 0x943232919381923142a032a021a0a24043104298a285928591849381408184a082a042a09580a380a25050a891a490a440a1a981a0818031)) = box17503_0_gram792_run0 := by decide +kernel

private def box17503_0_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram792_run0.bind (run row17503Orientation.signs 8 0x943232919381923142a032a021a0a24043104298a285928591849381408184a082a042a09580a380))).map Grid.toRows)
private def box17503_0_gram792_run8 : Option (Grid 11) := box17503_0_gram792_run8Rows.map Grid.ofRows
private theorem box17503_0_gram792_run8_eq : (box17503_0_gram792_run0.bind (run row17503Orientation.signs 8 0x943232919381923142a032a021a0a24043104298a285928591849381408184a082a042a09580a380)) = box17503_0_gram792_run8 := by decide +kernel

private def box17503_0_gram792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram792_run8.bind (run row17503Orientation.signs 8 0x943232919381923142a032a021a0a24043104298a2859285))).map Grid.toRows)
private def box17503_0_gram792_run16 : Option (Grid 11) := box17503_0_gram792_run16Rows.map Grid.ofRows
private theorem box17503_0_gram792_run16_eq : (box17503_0_gram792_run8.bind (run row17503Orientation.signs 8 0x943232919381923142a032a021a0a24043104298a2859285)) = box17503_0_gram792_run16 := by decide +kernel

private def box17503_0_gram792_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram792_run16.bind (run row17503Orientation.signs 4 0x9432329193819231))).map Grid.toRows)
private def box17503_0_gram792_run24 : Option (Grid 11) := box17503_0_gram792_run24Rows.map Grid.ofRows
private theorem box17503_0_gram792_run24_eq : (box17503_0_gram792_run16.bind (run row17503Orientation.signs 4 0x9432329193819231)) = box17503_0_gram792_run24 := by decide +kernel

private theorem box17503_0_gram792_run : box17503_0_gram791_left.bind (run row17503Orientation.signs 28 0x943232919381923142a032a021a0a24043104298a285928591849381408184a082a042a09580a380a25050a891a490a440a1a981a0818031) = box17503_0_gram792_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x943232919381923142a032a021a0a24043104298a285928591849381408184a082a042a09580a380a25050a891a490a440a1a981a0818031 box17503_0_gram792_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x943232919381923142a032a021a0a24043104298a285928591849381408184a082a042a09580a380 box17503_0_gram792_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x943232919381923142a032a021a0a24043104298a2859285 box17503_0_gram792_run16_eq (box17503_0_gram792_run24_eq)))

def box17503_0_gram792 : Tree 11 := .close 28 0x943232919381923142a032a021a0a24043104298a285928591849381408184a082a042a09580a380a25050a891a490a440a1a981a0818031
private theorem box17503_0_gram792_checked : box17503_0_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram791_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram792_run (by decide +kernel)

private def box17503_0_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram791_right.bind (run row17503Orientation.signs 5 0x51a490319381a0818031))).map Grid.toRows)
private def box17503_0_gram793_run0 : Option (Grid 11) := box17503_0_gram793_run0Rows.map Grid.ofRows
private theorem box17503_0_gram793_run0_eq : (box17503_0_gram791_right.bind (run row17503Orientation.signs 5 0x51a490319381a0818031)) = box17503_0_gram793_run0 := by decide +kernel

private theorem box17503_0_gram793_run : box17503_0_gram791_right.bind (run row17503Orientation.signs 5 0x51a490319381a0818031) = box17503_0_gram793_run0 :=
  box17503_0_gram793_run0_eq

private def box17503_0_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram793_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram793_left : Option (Grid 11) := box17503_0_gram793_leftRows.map Grid.ofRows
private theorem box17503_0_gram793_left_eq : splitChild? row17503Orientation.signs box17503_0_gram793_run0 0 0 1 10 (155628454705762) false = box17503_0_gram793_left := by decide +kernel

private def box17503_0_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram793_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram793_right : Option (Grid 11) := box17503_0_gram793_rightRows.map Grid.ofRows
private theorem box17503_0_gram793_right_eq : splitChild? row17503Orientation.signs box17503_0_gram793_run0 0 0 1 10 (155628454705762) true = box17503_0_gram793_right := by decide +kernel

private def box17503_0_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram793_left.bind (run row17503Orientation.signs 8 0x94329381923142a0a24032402140431042984098a28591a4a9829052923182a042a032a021a0a285938182a091844381a25184a09580a38051a850a8908484a140a1a081))).map Grid.toRows)
private def box17503_0_gram794_run0 : Option (Grid 11) := box17503_0_gram794_run0Rows.map Grid.ofRows
private theorem box17503_0_gram794_run0_eq : (box17503_0_gram793_left.bind (run row17503Orientation.signs 8 0x94329381923142a0a24032402140431042984098a28591a4a9829052923182a042a032a021a0a285938182a091844381a25184a09580a38051a850a8908484a140a1a081)) = box17503_0_gram794_run0 := by decide +kernel

private def box17503_0_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram794_run0.bind (run row17503Orientation.signs 8 0x94329381923142a0a24032402140431042984098a28591a4a9829052923182a042a032a021a0a285938182a091844381a25184a0))).map Grid.toRows)
private def box17503_0_gram794_run8 : Option (Grid 11) := box17503_0_gram794_run8Rows.map Grid.ofRows
private theorem box17503_0_gram794_run8_eq : (box17503_0_gram794_run0.bind (run row17503Orientation.signs 8 0x94329381923142a0a24032402140431042984098a28591a4a9829052923182a042a032a021a0a285938182a091844381a25184a0)) = box17503_0_gram794_run8 := by decide +kernel

private def box17503_0_gram794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram794_run8.bind (run row17503Orientation.signs 8 0x94329381923142a0a24032402140431042984098a28591a4a9829052923182a042a032a0))).map Grid.toRows)
private def box17503_0_gram794_run16 : Option (Grid 11) := box17503_0_gram794_run16Rows.map Grid.ofRows
private theorem box17503_0_gram794_run16_eq : (box17503_0_gram794_run8.bind (run row17503Orientation.signs 8 0x94329381923142a0a24032402140431042984098a28591a4a9829052923182a042a032a0)) = box17503_0_gram794_run16 := by decide +kernel

private def box17503_0_gram794_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram794_run16.bind (run row17503Orientation.signs 8 0x94329381923142a0a24032402140431042984098))).map Grid.toRows)
private def box17503_0_gram794_run24 : Option (Grid 11) := box17503_0_gram794_run24Rows.map Grid.ofRows
private theorem box17503_0_gram794_run24_eq : (box17503_0_gram794_run16.bind (run row17503Orientation.signs 8 0x94329381923142a0a24032402140431042984098)) = box17503_0_gram794_run24 := by decide +kernel

private def box17503_0_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram794_run24.bind (run row17503Orientation.signs 2 0x94329381))).map Grid.toRows)
private def box17503_0_gram794_run32 : Option (Grid 11) := box17503_0_gram794_run32Rows.map Grid.ofRows
private theorem box17503_0_gram794_run32_eq : (box17503_0_gram794_run24.bind (run row17503Orientation.signs 2 0x94329381)) = box17503_0_gram794_run32 := by decide +kernel

private theorem box17503_0_gram794_run : box17503_0_gram793_left.bind (run row17503Orientation.signs 34 0x94329381923142a0a24032402140431042984098a28591a4a9829052923182a042a032a021a0a285938182a091844381a25184a09580a38051a850a8908484a140a1a081) = box17503_0_gram794_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x94329381923142a0a24032402140431042984098a28591a4a9829052923182a042a032a021a0a285938182a091844381a25184a09580a38051a850a8908484a140a1a081 box17503_0_gram794_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x94329381923142a0a24032402140431042984098a28591a4a9829052923182a042a032a021a0a285938182a091844381a25184a0 box17503_0_gram794_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x94329381923142a0a24032402140431042984098a28591a4a9829052923182a042a032a0 box17503_0_gram794_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x94329381923142a0a24032402140431042984098 box17503_0_gram794_run24_eq (box17503_0_gram794_run32_eq))))

def box17503_0_gram794 : Tree 11 := .close 34 0x94329381923142a0a24032402140431042984098a28591a4a9829052923182a042a032a021a0a285938182a091844381a25184a09580a38051a850a8908484a140a1a081
private theorem box17503_0_gram794_checked : box17503_0_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram793_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram794_run (by decide +kernel)

private def box17503_0_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram793_right.bind (run row17503Orientation.signs 8 0xa14221a04298a285928582a042a0a285954382a053a8a28554a1438184a082a0a38051a851a454a140a1a041))).map Grid.toRows)
private def box17503_0_gram795_run0 : Option (Grid 11) := box17503_0_gram795_run0Rows.map Grid.ofRows
private theorem box17503_0_gram795_run0_eq : (box17503_0_gram793_right.bind (run row17503Orientation.signs 8 0xa14221a04298a285928582a042a0a285954382a053a8a28554a1438184a082a0a38051a851a454a140a1a041)) = box17503_0_gram795_run0 := by decide +kernel

private def box17503_0_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram795_run0.bind (run row17503Orientation.signs 8 0xa14221a04298a285928582a042a0a285954382a053a8a28554a14381))).map Grid.toRows)
private def box17503_0_gram795_run8 : Option (Grid 11) := box17503_0_gram795_run8Rows.map Grid.ofRows
private theorem box17503_0_gram795_run8_eq : (box17503_0_gram795_run0.bind (run row17503Orientation.signs 8 0xa14221a04298a285928582a042a0a285954382a053a8a28554a14381)) = box17503_0_gram795_run8 := by decide +kernel

private def box17503_0_gram795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram795_run8.bind (run row17503Orientation.signs 6 0xa14221a04298a285928582a0))).map Grid.toRows)
private def box17503_0_gram795_run16 : Option (Grid 11) := box17503_0_gram795_run16Rows.map Grid.ofRows
private theorem box17503_0_gram795_run16_eq : (box17503_0_gram795_run8.bind (run row17503Orientation.signs 6 0xa14221a04298a285928582a0)) = box17503_0_gram795_run16 := by decide +kernel

private theorem box17503_0_gram795_run : box17503_0_gram793_right.bind (run row17503Orientation.signs 22 0xa14221a04298a285928582a042a0a285954382a053a8a28554a1438184a082a0a38051a851a454a140a1a041) = box17503_0_gram795_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa14221a04298a285928582a042a0a285954382a053a8a28554a1438184a082a0a38051a851a454a140a1a041 box17503_0_gram795_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa14221a04298a285928582a042a0a285954382a053a8a28554a14381 box17503_0_gram795_run8_eq (box17503_0_gram795_run16_eq))

def box17503_0_gram795 : Tree 11 := .close 22 0xa14221a04298a285928582a042a0a285954382a053a8a28554a1438184a082a0a38051a851a454a140a1a041
private theorem box17503_0_gram795_checked : box17503_0_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram793_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram795_run (by decide +kernel)

def box17503_0_gram793 : Tree 11 := .split 5 0x51a490319381a0818031 1 10 (155628454705762) box17503_0_gram794 box17503_0_gram795
private theorem box17503_0_gram793_checked : box17503_0_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram791_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram793_run box17503_0_gram793_left_eq box17503_0_gram793_right_eq box17503_0_gram794_checked box17503_0_gram795_checked

def box17503_0_gram791 : Tree 11 := .split 2 0x918484a1 1 8 (119229662738392) box17503_0_gram792 box17503_0_gram793
private theorem box17503_0_gram791_checked : box17503_0_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram790_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram791_run box17503_0_gram791_left_eq box17503_0_gram791_right_eq box17503_0_gram792_checked box17503_0_gram793_checked

private def box17503_0_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram790_right.bind (run row17503Orientation.signs 8 0x4031431040314398918484a0431040a1a081a083))).map Grid.toRows)
private def box17503_0_gram796_run0 : Option (Grid 11) := box17503_0_gram796_run0Rows.map Grid.ofRows
private theorem box17503_0_gram796_run0_eq : (box17503_0_gram790_right.bind (run row17503Orientation.signs 8 0x4031431040314398918484a0431040a1a081a083)) = box17503_0_gram796_run0 := by decide +kernel

private def box17503_0_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram796_run0.bind (run row17503Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box17503_0_gram796_run8 : Option (Grid 11) := box17503_0_gram796_run8Rows.map Grid.ofRows
private theorem box17503_0_gram796_run8_eq : (box17503_0_gram796_run0.bind (run row17503Orientation.signs 2 0x40314310)) = box17503_0_gram796_run8 := by decide +kernel

private theorem box17503_0_gram796_run : box17503_0_gram790_right.bind (run row17503Orientation.signs 10 0x4031431040314398918484a0431040a1a081a083) = box17503_0_gram796_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4031431040314398918484a0431040a1a081a083 box17503_0_gram796_run0_eq (box17503_0_gram796_run8_eq)

private def box17503_0_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram796_run8 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram796_left : Option (Grid 11) := box17503_0_gram796_leftRows.map Grid.ofRows
private theorem box17503_0_gram796_left_eq : splitChild? row17503Orientation.signs box17503_0_gram796_run8 0 0 1 8 (119229662738392) false = box17503_0_gram796_left := by decide +kernel

private def box17503_0_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram796_run8 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram796_right : Option (Grid 11) := box17503_0_gram796_rightRows.map Grid.ofRows
private theorem box17503_0_gram796_right_eq : splitChild? row17503Orientation.signs box17503_0_gram796_run8 0 0 1 8 (119229662738392) true = box17503_0_gram796_right := by decide +kernel

private def box17503_0_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram796_left.bind (run row17503Orientation.signs 8 0x5280825050a8a081a0418041403184a082a081a0a180a840a14043104381a0818031403184a04310))).map Grid.toRows)
private def box17503_0_gram797_run0 : Option (Grid 11) := box17503_0_gram797_run0Rows.map Grid.ofRows
private theorem box17503_0_gram797_run0_eq : (box17503_0_gram796_left.bind (run row17503Orientation.signs 8 0x5280825050a8a081a0418041403184a082a081a0a180a840a14043104381a0818031403184a04310)) = box17503_0_gram797_run0 := by decide +kernel

private def box17503_0_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram797_run0.bind (run row17503Orientation.signs 8 0x5280825050a8a081a0418041403184a082a081a0a180a840))).map Grid.toRows)
private def box17503_0_gram797_run8 : Option (Grid 11) := box17503_0_gram797_run8Rows.map Grid.ofRows
private theorem box17503_0_gram797_run8_eq : (box17503_0_gram797_run0.bind (run row17503Orientation.signs 8 0x5280825050a8a081a0418041403184a082a081a0a180a840)) = box17503_0_gram797_run8 := by decide +kernel

private def box17503_0_gram797_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram797_run8.bind (run row17503Orientation.signs 4 0x5280825050a8a081))).map Grid.toRows)
private def box17503_0_gram797_run16 : Option (Grid 11) := box17503_0_gram797_run16Rows.map Grid.ofRows
private theorem box17503_0_gram797_run16_eq : (box17503_0_gram797_run8.bind (run row17503Orientation.signs 4 0x5280825050a8a081)) = box17503_0_gram797_run16 := by decide +kernel

private theorem box17503_0_gram797_run : box17503_0_gram796_left.bind (run row17503Orientation.signs 20 0x5280825050a8a081a0418041403184a082a081a0a180a840a14043104381a0818031403184a04310) = box17503_0_gram797_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x5280825050a8a081a0418041403184a082a081a0a180a840a14043104381a0818031403184a04310 box17503_0_gram797_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x5280825050a8a081a0418041403184a082a081a0a180a840 box17503_0_gram797_run8_eq (box17503_0_gram797_run16_eq))

def box17503_0_gram797 : Tree 11 := .close 20 0x5280825050a8a081a0418041403184a082a081a0a180a840a14043104381a0818031403184a04310
private theorem box17503_0_gram797_checked : box17503_0_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram796_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram797_run (by decide +kernel)

private def box17503_0_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram796_right.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0a840431043989184403184a043104398403184a043104398403184a0a380a8404310a9814381a0818031403184a04310))).map Grid.toRows)
private def box17503_0_gram798_run0 : Option (Grid 11) := box17503_0_gram798_run0Rows.map Grid.ofRows
private theorem box17503_0_gram798_run0_eq : (box17503_0_gram796_right.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0a840431043989184403184a043104398403184a043104398403184a0a380a8404310a9814381a0818031403184a04310)) = box17503_0_gram798_run0 := by decide +kernel

private def box17503_0_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram798_run0.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0a840431043989184403184a043104398403184a043104398403184a0a380a840))).map Grid.toRows)
private def box17503_0_gram798_run8 : Option (Grid 11) := box17503_0_gram798_run8Rows.map Grid.ofRows
private theorem box17503_0_gram798_run8_eq : (box17503_0_gram798_run0.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0a840431043989184403184a043104398403184a043104398403184a0a380a840)) = box17503_0_gram798_run8 := by decide +kernel

private def box17503_0_gram798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram798_run8.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0a840431043989184403184a043104398))).map Grid.toRows)
private def box17503_0_gram798_run16 : Option (Grid 11) := box17503_0_gram798_run16Rows.map Grid.ofRows
private theorem box17503_0_gram798_run16_eq : (box17503_0_gram798_run8.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0a840431043989184403184a043104398)) = box17503_0_gram798_run16 := by decide +kernel

private def box17503_0_gram798_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram798_run16.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0))).map Grid.toRows)
private def box17503_0_gram798_run24 : Option (Grid 11) := box17503_0_gram798_run24Rows.map Grid.ofRows
private theorem box17503_0_gram798_run24_eq : (box17503_0_gram798_run16.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0)) = box17503_0_gram798_run24 := by decide +kernel

private def box17503_0_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram798_run24.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8))).map Grid.toRows)
private def box17503_0_gram798_run32 : Option (Grid 11) := box17503_0_gram798_run32Rows.map Grid.ofRows
private theorem box17503_0_gram798_run32_eq : (box17503_0_gram798_run24.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8)) = box17503_0_gram798_run32 := by decide +kernel

private def box17503_0_gram798_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram798_run32.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a8404310439872969184))).map Grid.toRows)
private def box17503_0_gram798_run40 : Option (Grid 11) := box17503_0_gram798_run40Rows.map Grid.ofRows
private theorem box17503_0_gram798_run40_eq : (box17503_0_gram798_run32.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a8404310439872969184)) = box17503_0_gram798_run40 := by decide +kernel

private def box17503_0_gram798_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram798_run40.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271))).map Grid.toRows)
private def box17503_0_gram798_run48 : Option (Grid 11) := box17503_0_gram798_run48Rows.map Grid.ofRows
private theorem box17503_0_gram798_run48_eq : (box17503_0_gram798_run40.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271)) = box17503_0_gram798_run48 := by decide +kernel

private def box17503_0_gram798_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram798_run48.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a341))).map Grid.toRows)
private def box17503_0_gram798_run56 : Option (Grid 11) := box17503_0_gram798_run56Rows.map Grid.ofRows
private theorem box17503_0_gram798_run56_eq : (box17503_0_gram798_run48.bind (run row17503Orientation.signs 8 0x4098809490629271729660729781927170a8729687a397819271a341)) = box17503_0_gram798_run56 := by decide +kernel

private def box17503_0_gram798_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram798_run56.bind (run row17503Orientation.signs 6 0x409880949062927172966072))).map Grid.toRows)
private def box17503_0_gram798_run64 : Option (Grid 11) := box17503_0_gram798_run64Rows.map Grid.ofRows
private theorem box17503_0_gram798_run64_eq : (box17503_0_gram798_run56.bind (run row17503Orientation.signs 6 0x409880949062927172966072)) = box17503_0_gram798_run64 := by decide +kernel

private theorem box17503_0_gram798_run : box17503_0_gram796_right.bind (run row17503Orientation.signs 70 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0a840431043989184403184a043104398403184a043104398403184a0a380a8404310a9814381a0818031403184a04310) = box17503_0_gram798_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0a840431043989184403184a043104398403184a043104398403184a0a380a8404310a9814381a0818031403184a04310 box17503_0_gram798_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0a840431043989184403184a043104398403184a043104398403184a0a380a840 box17503_0_gram798_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0a840431043989184403184a043104398 box17503_0_gram798_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0 box17503_0_gram798_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8 box17503_0_gram798_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a8404310439872969184 box17503_0_gram798_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271 box17503_0_gram798_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x4098809490629271729660729781927170a8729687a397819271a341 box17503_0_gram798_run56_eq (box17503_0_gram798_run64_eq))))))))

def box17503_0_gram798 : Tree 11 := .close 70 0x4098809490629271729660729781927170a8729687a397819271a3419031431043987296918487a397819271a341403184a0a840431043987296918487a39781a3419231403184a0431093a8439887a3a9439381a941a341403184a0a840431043989184403184a043104398403184a043104398403184a0a380a8404310a9814381a0818031403184a04310
private theorem box17503_0_gram798_checked : box17503_0_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram796_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram798_run (by decide +kernel)

def box17503_0_gram796 : Tree 11 := .split 10 0x4031431040314398918484a0431040a1a081a083 1 8 (119229662738392) box17503_0_gram797 box17503_0_gram798
private theorem box17503_0_gram796_checked : box17503_0_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram790_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram796_run box17503_0_gram796_left_eq box17503_0_gram796_right_eq box17503_0_gram797_checked box17503_0_gram798_checked

def box17503_0_gram790 : Tree 11 := .split 0 0x0 8 10 (-12558258973618) box17503_0_gram791 box17503_0_gram796
private theorem box17503_0_gram790_checked : box17503_0_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram789_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram790_run box17503_0_gram790_left_eq box17503_0_gram790_right_eq box17503_0_gram791_checked box17503_0_gram796_checked

private def box17503_0_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram789_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_0_gram799_run0 : Option (Grid 11) := box17503_0_gram799_run0Rows.map Grid.ofRows
private theorem box17503_0_gram799_run0_eq : (box17503_0_gram789_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_0_gram799_run0 := by decide +kernel

private theorem box17503_0_gram799_run : box17503_0_gram789_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_0_gram799_run0 :=
  box17503_0_gram799_run0_eq

private def box17503_0_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram799_run0 0 0 8 10 (-12558258973618) false).map Grid.toRows)
private def box17503_0_gram799_left : Option (Grid 11) := box17503_0_gram799_leftRows.map Grid.ofRows
private theorem box17503_0_gram799_left_eq : splitChild? row17503Orientation.signs box17503_0_gram799_run0 0 0 8 10 (-12558258973618) false = box17503_0_gram799_left := by decide +kernel

private def box17503_0_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram799_run0 0 0 8 10 (-12558258973618) true).map Grid.toRows)
private def box17503_0_gram799_right : Option (Grid 11) := box17503_0_gram799_rightRows.map Grid.ofRows
private theorem box17503_0_gram799_right_eq : splitChild? row17503Orientation.signs box17503_0_gram799_run0 0 0 8 10 (-12558258973618) true = box17503_0_gram799_right := by decide +kernel

private theorem box17503_0_gram800_run : box17503_0_gram799_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram799_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram799_left

private def box17503_0_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram799_left 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram800_left : Option (Grid 11) := box17503_0_gram800_leftRows.map Grid.ofRows
private theorem box17503_0_gram800_left_eq : splitChild? row17503Orientation.signs box17503_0_gram799_left 0 0 1 8 (119229662738392) false = box17503_0_gram800_left := by decide +kernel

private def box17503_0_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram799_left 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram800_right : Option (Grid 11) := box17503_0_gram800_rightRows.map Grid.ofRows
private theorem box17503_0_gram800_right_eq : splitChild? row17503Orientation.signs box17503_0_gram799_left 0 0 1 8 (119229662738392) true = box17503_0_gram800_right := by decide +kernel

private def box17503_0_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram800_left.bind (run row17503Orientation.signs 8 0xa042403142a043104298a2859231403182a032a0a28591849381438184a082a0a380918484a1a08140818031))).map Grid.toRows)
private def box17503_0_gram801_run0 : Option (Grid 11) := box17503_0_gram801_run0Rows.map Grid.ofRows
private theorem box17503_0_gram801_run0_eq : (box17503_0_gram800_left.bind (run row17503Orientation.signs 8 0xa042403142a043104298a2859231403182a032a0a28591849381438184a082a0a380918484a1a08140818031)) = box17503_0_gram801_run0 := by decide +kernel

private def box17503_0_gram801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram801_run0.bind (run row17503Orientation.signs 8 0xa042403142a043104298a2859231403182a032a0a285918493814381))).map Grid.toRows)
private def box17503_0_gram801_run8 : Option (Grid 11) := box17503_0_gram801_run8Rows.map Grid.ofRows
private theorem box17503_0_gram801_run8_eq : (box17503_0_gram801_run0.bind (run row17503Orientation.signs 8 0xa042403142a043104298a2859231403182a032a0a285918493814381)) = box17503_0_gram801_run8 := by decide +kernel

private def box17503_0_gram801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram801_run8.bind (run row17503Orientation.signs 6 0xa042403142a043104298a285))).map Grid.toRows)
private def box17503_0_gram801_run16 : Option (Grid 11) := box17503_0_gram801_run16Rows.map Grid.ofRows
private theorem box17503_0_gram801_run16_eq : (box17503_0_gram801_run8.bind (run row17503Orientation.signs 6 0xa042403142a043104298a285)) = box17503_0_gram801_run16 := by decide +kernel

private theorem box17503_0_gram801_run : box17503_0_gram800_left.bind (run row17503Orientation.signs 22 0xa042403142a043104298a2859231403182a032a0a28591849381438184a082a0a380918484a1a08140818031) = box17503_0_gram801_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa042403142a043104298a2859231403182a032a0a28591849381438184a082a0a380918484a1a08140818031 box17503_0_gram801_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa042403142a043104298a2859231403182a032a0a285918493814381 box17503_0_gram801_run8_eq (box17503_0_gram801_run16_eq))

def box17503_0_gram801 : Tree 11 := .close 22 0xa042403142a043104298a2859231403182a032a0a28591849381438184a082a0a380918484a1a08140818031
private theorem box17503_0_gram801_checked : box17503_0_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram800_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram801_run (by decide +kernel)

private def box17503_0_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram800_right.bind (run row17503Orientation.signs 6 0x51a4904151a840a1a0818031))).map Grid.toRows)
private def box17503_0_gram802_run0 : Option (Grid 11) := box17503_0_gram802_run0Rows.map Grid.ofRows
private theorem box17503_0_gram802_run0_eq : (box17503_0_gram800_right.bind (run row17503Orientation.signs 6 0x51a4904151a840a1a0818031)) = box17503_0_gram802_run0 := by decide +kernel

private theorem box17503_0_gram802_run : box17503_0_gram800_right.bind (run row17503Orientation.signs 6 0x51a4904151a840a1a0818031) = box17503_0_gram802_run0 :=
  box17503_0_gram802_run0_eq

private def box17503_0_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram802_run0 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram802_left : Option (Grid 11) := box17503_0_gram802_leftRows.map Grid.ofRows
private theorem box17503_0_gram802_left_eq : splitChild? row17503Orientation.signs box17503_0_gram802_run0 0 0 1 10 (181641217566152) false = box17503_0_gram802_left := by decide +kernel

private def box17503_0_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram802_run0 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram802_right : Option (Grid 11) := box17503_0_gram802_rightRows.map Grid.ofRows
private theorem box17503_0_gram802_right_eq : splitChild? row17503Orientation.signs box17503_0_gram802_run0 0 0 1 10 (181641217566152) true = box17503_0_gram802_right := by decide +kernel

private def box17503_0_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram802_left.bind (run row17503Orientation.signs 8 0x809490525042924342a032404298a285928582a042a0a285954382a053a850a854a150a193814381a251a31051a851a4918484a154a140a1a081))).map Grid.toRows)
private def box17503_0_gram803_run0 : Option (Grid 11) := box17503_0_gram803_run0Rows.map Grid.ofRows
private theorem box17503_0_gram803_run0_eq : (box17503_0_gram802_left.bind (run row17503Orientation.signs 8 0x809490525042924342a032404298a285928582a042a0a285954382a053a850a854a150a193814381a251a31051a851a4918484a154a140a1a081)) = box17503_0_gram803_run0 := by decide +kernel

private def box17503_0_gram803_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram803_run0.bind (run row17503Orientation.signs 8 0x809490525042924342a032404298a285928582a042a0a285954382a053a850a854a150a193814381a251))).map Grid.toRows)
private def box17503_0_gram803_run8 : Option (Grid 11) := box17503_0_gram803_run8Rows.map Grid.ofRows
private theorem box17503_0_gram803_run8_eq : (box17503_0_gram803_run0.bind (run row17503Orientation.signs 8 0x809490525042924342a032404298a285928582a042a0a285954382a053a850a854a150a193814381a251)) = box17503_0_gram803_run8 := by decide +kernel

private def box17503_0_gram803_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram803_run8.bind (run row17503Orientation.signs 8 0x809490525042924342a032404298a285928582a042a0a2859543))).map Grid.toRows)
private def box17503_0_gram803_run16 : Option (Grid 11) := box17503_0_gram803_run16Rows.map Grid.ofRows
private theorem box17503_0_gram803_run16_eq : (box17503_0_gram803_run8.bind (run row17503Orientation.signs 8 0x809490525042924342a032404298a285928582a042a0a2859543)) = box17503_0_gram803_run16 := by decide +kernel

private def box17503_0_gram803_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram803_run16.bind (run row17503Orientation.signs 5 0x809490525042924342a0))).map Grid.toRows)
private def box17503_0_gram803_run24 : Option (Grid 11) := box17503_0_gram803_run24Rows.map Grid.ofRows
private theorem box17503_0_gram803_run24_eq : (box17503_0_gram803_run16.bind (run row17503Orientation.signs 5 0x809490525042924342a0)) = box17503_0_gram803_run24 := by decide +kernel

private theorem box17503_0_gram803_run : box17503_0_gram802_left.bind (run row17503Orientation.signs 29 0x809490525042924342a032404298a285928582a042a0a285954382a053a850a854a150a193814381a251a31051a851a4918484a154a140a1a081) = box17503_0_gram803_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x809490525042924342a032404298a285928582a042a0a285954382a053a850a854a150a193814381a251a31051a851a4918484a154a140a1a081 box17503_0_gram803_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x809490525042924342a032404298a285928582a042a0a285954382a053a850a854a150a193814381a251 box17503_0_gram803_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x809490525042924342a032404298a285928582a042a0a2859543 box17503_0_gram803_run16_eq (box17503_0_gram803_run24_eq)))

def box17503_0_gram803 : Tree 11 := .close 29 0x809490525042924342a032404298a285928582a042a0a285954382a053a850a854a150a193814381a251a31051a851a4918484a154a140a1a081
private theorem box17503_0_gram803_checked : box17503_0_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram802_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram803_run (by decide +kernel)

private def box17503_0_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram802_right.bind (run row17503Orientation.signs 8 0x50a182a051a8a28551a454a19381438182a0a31051a851a4918484a154a1a041))).map Grid.toRows)
private def box17503_0_gram804_run0 : Option (Grid 11) := box17503_0_gram804_run0Rows.map Grid.ofRows
private theorem box17503_0_gram804_run0_eq : (box17503_0_gram802_right.bind (run row17503Orientation.signs 8 0x50a182a051a8a28551a454a19381438182a0a31051a851a4918484a154a1a041)) = box17503_0_gram804_run0 := by decide +kernel

private def box17503_0_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram804_run0.bind (run row17503Orientation.signs 8 0x50a182a051a8a28551a454a193814381))).map Grid.toRows)
private def box17503_0_gram804_run8 : Option (Grid 11) := box17503_0_gram804_run8Rows.map Grid.ofRows
private theorem box17503_0_gram804_run8_eq : (box17503_0_gram804_run0.bind (run row17503Orientation.signs 8 0x50a182a051a8a28551a454a193814381)) = box17503_0_gram804_run8 := by decide +kernel

private theorem box17503_0_gram804_run : box17503_0_gram802_right.bind (run row17503Orientation.signs 16 0x50a182a051a8a28551a454a19381438182a0a31051a851a4918484a154a1a041) = box17503_0_gram804_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x50a182a051a8a28551a454a19381438182a0a31051a851a4918484a154a1a041 box17503_0_gram804_run0_eq (box17503_0_gram804_run8_eq)

private def box17503_0_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram804_run8 0 0 8 10 (-25564640403813) false).map Grid.toRows)
private def box17503_0_gram804_left : Option (Grid 11) := box17503_0_gram804_leftRows.map Grid.ofRows
private theorem box17503_0_gram804_left_eq : splitChild? row17503Orientation.signs box17503_0_gram804_run8 0 0 8 10 (-25564640403813) false = box17503_0_gram804_left := by decide +kernel

private def box17503_0_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram804_run8 0 0 8 10 (-25564640403813) true).map Grid.toRows)
private def box17503_0_gram804_right : Option (Grid 11) := box17503_0_gram804_rightRows.map Grid.ofRows
private theorem box17503_0_gram804_right_eq : splitChild? row17503Orientation.signs box17503_0_gram804_run8 0 0 8 10 (-25564640403813) true = box17503_0_gram804_right := by decide +kernel

private def box17503_0_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram804_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943938182a0a310431091a440a1a041a980409890529285954354a153a851a850a8a285a981))).map Grid.toRows)
private def box17503_0_gram805_run0 : Option (Grid 11) := box17503_0_gram805_run0Rows.map Grid.ofRows
private theorem box17503_0_gram805_run0_eq : (box17503_0_gram804_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943938182a0a310431091a440a1a041a980409890529285954354a153a851a850a8a285a981)) = box17503_0_gram805_run0 := by decide +kernel

private def box17503_0_gram805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram805_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943938182a0a310431091a440a1a041a98040989052))).map Grid.toRows)
private def box17503_0_gram805_run8 : Option (Grid 11) := box17503_0_gram805_run8Rows.map Grid.ofRows
private theorem box17503_0_gram805_run8_eq : (box17503_0_gram805_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943938182a0a310431091a440a1a041a98040989052)) = box17503_0_gram805_run8 := by decide +kernel

private def box17503_0_gram805_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram805_run8.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943938182a0))).map Grid.toRows)
private def box17503_0_gram805_run16 : Option (Grid 11) := box17503_0_gram805_run16Rows.map Grid.ofRows
private theorem box17503_0_gram805_run16_eq : (box17503_0_gram805_run8.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a943938182a0)) = box17503_0_gram805_run16 := by decide +kernel

private theorem box17503_0_gram805_run : box17503_0_gram804_left.bind (run row17503Orientation.signs 24 0x82a992a8a298a28592a3a943938182a0a310431091a440a1a041a980409890529285954354a153a851a850a8a285a981) = box17503_0_gram805_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x82a992a8a298a28592a3a943938182a0a310431091a440a1a041a980409890529285954354a153a851a850a8a285a981 box17503_0_gram805_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x82a992a8a298a28592a3a943938182a0a310431091a440a1a041a98040989052 box17503_0_gram805_run8_eq (box17503_0_gram805_run16_eq))

def box17503_0_gram805 : Tree 11 := .close 24 0x82a992a8a298a28592a3a943938182a0a310431091a440a1a041a980409890529285954354a153a851a850a8a285a981
private theorem box17503_0_gram805_checked : box17503_0_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram804_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram805_run (by decide +kernel)

private def box17503_0_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram804_right.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a0431053a851a850a884a140a1a081))).map Grid.toRows)
private def box17503_0_gram806_run0 : Option (Grid 11) := box17503_0_gram806_run0Rows.map Grid.ofRows
private theorem box17503_0_gram806_run0_eq : (box17503_0_gram804_right.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a0431053a851a850a884a140a1a081)) = box17503_0_gram806_run0 := by decide +kernel

private def box17503_0_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram806_run0.bind (run row17503Orientation.signs 6 0x809490529285954354a14381))).map Grid.toRows)
private def box17503_0_gram806_run8 : Option (Grid 11) := box17503_0_gram806_run8Rows.map Grid.ofRows
private theorem box17503_0_gram806_run8_eq : (box17503_0_gram806_run0.bind (run row17503Orientation.signs 6 0x809490529285954354a14381)) = box17503_0_gram806_run8 := by decide +kernel

private theorem box17503_0_gram806_run : box17503_0_gram804_right.bind (run row17503Orientation.signs 14 0x809490529285954354a1438182a0431053a851a850a884a140a1a081) = box17503_0_gram806_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490529285954354a1438182a0431053a851a850a884a140a1a081 box17503_0_gram806_run0_eq (box17503_0_gram806_run8_eq)

def box17503_0_gram806 : Tree 11 := .close 14 0x809490529285954354a1438182a0431053a851a850a884a140a1a081
private theorem box17503_0_gram806_checked : box17503_0_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram804_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram806_run (by decide +kernel)

def box17503_0_gram804 : Tree 11 := .split 16 0x50a182a051a8a28551a454a19381438182a0a31051a851a4918484a154a1a041 8 10 (-25564640403813) box17503_0_gram805 box17503_0_gram806
private theorem box17503_0_gram804_checked : box17503_0_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram802_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram804_run box17503_0_gram804_left_eq box17503_0_gram804_right_eq box17503_0_gram805_checked box17503_0_gram806_checked

def box17503_0_gram802 : Tree 11 := .split 6 0x51a4904151a840a1a0818031 1 10 (181641217566152) box17503_0_gram803 box17503_0_gram804
private theorem box17503_0_gram802_checked : box17503_0_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram800_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram802_run box17503_0_gram802_left_eq box17503_0_gram802_right_eq box17503_0_gram803_checked box17503_0_gram804_checked

def box17503_0_gram800 : Tree 11 := .split 0 0x0 1 8 (119229662738392) box17503_0_gram801 box17503_0_gram802
private theorem box17503_0_gram800_checked : box17503_0_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram799_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram800_run box17503_0_gram800_left_eq box17503_0_gram800_right_eq box17503_0_gram801_checked box17503_0_gram802_checked

private def box17503_0_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram799_right.bind (run row17503Orientation.signs 6 0x90319381918484a184a0a083))).map Grid.toRows)
private def box17503_0_gram807_run0 : Option (Grid 11) := box17503_0_gram807_run0Rows.map Grid.ofRows
private theorem box17503_0_gram807_run0_eq : (box17503_0_gram799_right.bind (run row17503Orientation.signs 6 0x90319381918484a184a0a083)) = box17503_0_gram807_run0 := by decide +kernel

private theorem box17503_0_gram807_run : box17503_0_gram799_right.bind (run row17503Orientation.signs 6 0x90319381918484a184a0a083) = box17503_0_gram807_run0 :=
  box17503_0_gram807_run0_eq

private def box17503_0_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram807_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram807_left : Option (Grid 11) := box17503_0_gram807_leftRows.map Grid.ofRows
private theorem box17503_0_gram807_left_eq : splitChild? row17503Orientation.signs box17503_0_gram807_run0 0 0 1 8 (119229662738392) false = box17503_0_gram807_left := by decide +kernel

private def box17503_0_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram807_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram807_right : Option (Grid 11) := box17503_0_gram807_rightRows.map Grid.ofRows
private theorem box17503_0_gram807_right_eq : splitChild? row17503Orientation.signs box17503_0_gram807_run0 0 0 1 8 (119229662738392) true = box17503_0_gram807_right := by decide +kernel

private def box17503_0_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram807_left.bind (run row17503Orientation.signs 8 0x90766092906297819231903132a093a870a8a285918487a3a94393814381a94184a082a0a3804310918484a1a08140818031))).map Grid.toRows)
private def box17503_0_gram808_run0 : Option (Grid 11) := box17503_0_gram808_run0Rows.map Grid.ofRows
private theorem box17503_0_gram808_run0_eq : (box17503_0_gram807_left.bind (run row17503Orientation.signs 8 0x90766092906297819231903132a093a870a8a285918487a3a94393814381a94184a082a0a3804310918484a1a08140818031)) = box17503_0_gram808_run0 := by decide +kernel

private def box17503_0_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram808_run0.bind (run row17503Orientation.signs 8 0x90766092906297819231903132a093a870a8a285918487a3a94393814381a94184a0))).map Grid.toRows)
private def box17503_0_gram808_run8 : Option (Grid 11) := box17503_0_gram808_run8Rows.map Grid.ofRows
private theorem box17503_0_gram808_run8_eq : (box17503_0_gram808_run0.bind (run row17503Orientation.signs 8 0x90766092906297819231903132a093a870a8a285918487a3a94393814381a94184a0)) = box17503_0_gram808_run8 := by decide +kernel

private def box17503_0_gram808_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram808_run8.bind (run row17503Orientation.signs 8 0x90766092906297819231903132a093a870a8))).map Grid.toRows)
private def box17503_0_gram808_run16 : Option (Grid 11) := box17503_0_gram808_run16Rows.map Grid.ofRows
private theorem box17503_0_gram808_run16_eq : (box17503_0_gram808_run8.bind (run row17503Orientation.signs 8 0x90766092906297819231903132a093a870a8)) = box17503_0_gram808_run16 := by decide +kernel

private def box17503_0_gram808_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram808_run16.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_0_gram808_run24 : Option (Grid 11) := box17503_0_gram808_run24Rows.map Grid.ofRows
private theorem box17503_0_gram808_run24_eq : (box17503_0_gram808_run16.bind (run row17503Orientation.signs 1 0x9076)) = box17503_0_gram808_run24 := by decide +kernel

private theorem box17503_0_gram808_run : box17503_0_gram807_left.bind (run row17503Orientation.signs 25 0x90766092906297819231903132a093a870a8a285918487a3a94393814381a94184a082a0a3804310918484a1a08140818031) = box17503_0_gram808_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90766092906297819231903132a093a870a8a285918487a3a94393814381a94184a082a0a3804310918484a1a08140818031 box17503_0_gram808_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90766092906297819231903132a093a870a8a285918487a3a94393814381a94184a0 box17503_0_gram808_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90766092906297819231903132a093a870a8 box17503_0_gram808_run16_eq (box17503_0_gram808_run24_eq)))

def box17503_0_gram808 : Tree 11 := .close 25 0x90766092906297819231903132a093a870a8a285918487a3a94393814381a94184a082a0a3804310918484a1a08140818031
private theorem box17503_0_gram808_checked : box17503_0_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram807_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram808_run (by decide +kernel)

private def box17503_0_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram807_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_0_gram809_run0 : Option (Grid 11) := box17503_0_gram809_run0Rows.map Grid.ofRows
private theorem box17503_0_gram809_run0_eq : (box17503_0_gram807_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_0_gram809_run0 := by decide +kernel

private theorem box17503_0_gram809_run : box17503_0_gram807_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_0_gram809_run0 :=
  box17503_0_gram809_run0_eq

private def box17503_0_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram809_run0 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram809_left : Option (Grid 11) := box17503_0_gram809_leftRows.map Grid.ofRows
private theorem box17503_0_gram809_left_eq : splitChild? row17503Orientation.signs box17503_0_gram809_run0 0 0 1 10 (181641217566152) false = box17503_0_gram809_left := by decide +kernel

private def box17503_0_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram809_run0 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram809_right : Option (Grid 11) := box17503_0_gram809_rightRows.map Grid.ofRows
private theorem box17503_0_gram809_right_eq : splitChild? row17503Orientation.signs box17503_0_gram809_run0 0 0 1 10 (181641217566152) true = box17503_0_gram809_right := by decide +kernel

private def box17503_0_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram809_left.bind (run row17503Orientation.signs 8 0xa25151a4a9439381a94154a0a380431051a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_0_gram810_run0 : Option (Grid 11) := box17503_0_gram810_run0Rows.map Grid.ofRows
private theorem box17503_0_gram810_run0_eq : (box17503_0_gram809_left.bind (run row17503Orientation.signs 8 0xa25151a4a9439381a94154a0a380431051a850a8918484a140a1a081)) = box17503_0_gram810_run0 := by decide +kernel

private def box17503_0_gram810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram810_run0.bind (run row17503Orientation.signs 6 0xa25151a4a9439381a94154a0))).map Grid.toRows)
private def box17503_0_gram810_run8 : Option (Grid 11) := box17503_0_gram810_run8Rows.map Grid.ofRows
private theorem box17503_0_gram810_run8_eq : (box17503_0_gram810_run0.bind (run row17503Orientation.signs 6 0xa25151a4a9439381a94154a0)) = box17503_0_gram810_run8 := by decide +kernel

private theorem box17503_0_gram810_run : box17503_0_gram809_left.bind (run row17503Orientation.signs 14 0xa25151a4a9439381a94154a0a380431051a850a8918484a140a1a081) = box17503_0_gram810_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25151a4a9439381a94154a0a380431051a850a8918484a140a1a081 box17503_0_gram810_run0_eq (box17503_0_gram810_run8_eq)

private def box17503_0_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram810_run8 0 0 8 10 (448122456577) false).map Grid.toRows)
private def box17503_0_gram810_left : Option (Grid 11) := box17503_0_gram810_leftRows.map Grid.ofRows
private theorem box17503_0_gram810_left_eq : splitChild? row17503Orientation.signs box17503_0_gram810_run8 0 0 8 10 (448122456577) false = box17503_0_gram810_left := by decide +kernel

private def box17503_0_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram810_run8 0 0 8 10 (448122456577) true).map Grid.toRows)
private def box17503_0_gram810_right : Option (Grid 11) := box17503_0_gram810_rightRows.map Grid.ofRows
private theorem box17503_0_gram810_right_eq : splitChild? row17503Orientation.signs box17503_0_gram810_run8 0 0 8 10 (448122456577) true = box17503_0_gram810_right := by decide +kernel

private def box17503_0_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram810_left.bind (run row17503Orientation.signs 8 0xa29882a5a285a293923182a032a093a8a28582a0))).map Grid.toRows)
private def box17503_0_gram811_run0 : Option (Grid 11) := box17503_0_gram811_run0Rows.map Grid.ofRows
private theorem box17503_0_gram811_run0_eq : (box17503_0_gram810_left.bind (run row17503Orientation.signs 8 0xa29882a5a285a293923182a032a093a8a28582a0)) = box17503_0_gram811_run0 := by decide +kernel

private def box17503_0_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram811_run0.bind (run row17503Orientation.signs 2 0xa29882a5))).map Grid.toRows)
private def box17503_0_gram811_run8 : Option (Grid 11) := box17503_0_gram811_run8Rows.map Grid.ofRows
private theorem box17503_0_gram811_run8_eq : (box17503_0_gram811_run0.bind (run row17503Orientation.signs 2 0xa29882a5)) = box17503_0_gram811_run8 := by decide +kernel

private theorem box17503_0_gram811_run : box17503_0_gram810_left.bind (run row17503Orientation.signs 10 0xa29882a5a285a293923182a032a093a8a28582a0) = box17503_0_gram811_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa29882a5a285a293923182a032a093a8a28582a0 box17503_0_gram811_run0_eq (box17503_0_gram811_run8_eq)

def box17503_0_gram811 : Tree 11 := .close 10 0xa29882a5a285a293923182a032a093a8a28582a0
private theorem box17503_0_gram811_checked : box17503_0_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram810_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram811_run (by decide +kernel)

private def box17503_0_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram810_right.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_0_gram812_run0 : Option (Grid 11) := box17503_0_gram812_run0Rows.map Grid.ofRows
private theorem box17503_0_gram812_run0_eq : (box17503_0_gram810_right.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_0_gram812_run0 := by decide +kernel

private theorem box17503_0_gram812_run : box17503_0_gram810_right.bind (run row17503Orientation.signs 1 0x41a8) = box17503_0_gram812_run0 :=
  box17503_0_gram812_run0_eq

def box17503_0_gram812 : Tree 11 := .close 1 0x41a8
private theorem box17503_0_gram812_checked : box17503_0_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram810_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram812_run (by decide +kernel)

def box17503_0_gram810 : Tree 11 := .split 14 0xa25151a4a9439381a94154a0a380431051a850a8918484a140a1a081 8 10 (448122456577) box17503_0_gram811 box17503_0_gram812
private theorem box17503_0_gram810_checked : box17503_0_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram809_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram810_run box17503_0_gram810_left_eq box17503_0_gram810_right_eq box17503_0_gram811_checked box17503_0_gram812_checked

private def box17503_0_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram809_right.bind (run row17503Orientation.signs 8 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a454a182a0a28551a454a182a093a890a8a28551a4a943923182a093a8a285a94182a0a380431051a8918484a140a1a041))).map Grid.toRows)
private def box17503_0_gram813_run0 : Option (Grid 11) := box17503_0_gram813_run0Rows.map Grid.ofRows
private theorem box17503_0_gram813_run0_eq : (box17503_0_gram809_right.bind (run row17503Orientation.signs 8 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a454a182a0a28551a454a182a093a890a8a28551a4a943923182a093a8a285a94182a0a380431051a8918484a140a1a041)) = box17503_0_gram813_run0 := by decide +kernel

private def box17503_0_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram813_run0.bind (run row17503Orientation.signs 8 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a454a182a0a28551a454a182a093a890a8a28551a4a943923182a093a8a285a941))).map Grid.toRows)
private def box17503_0_gram813_run8 : Option (Grid 11) := box17503_0_gram813_run8Rows.map Grid.ofRows
private theorem box17503_0_gram813_run8_eq : (box17503_0_gram813_run0.bind (run row17503Orientation.signs 8 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a454a182a0a28551a454a182a093a890a8a28551a4a943923182a093a8a285a941)) = box17503_0_gram813_run8 := by decide +kernel

private def box17503_0_gram813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram813_run8.bind (run row17503Orientation.signs 8 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a454a182a0a28551a454a182a093a890a8))).map Grid.toRows)
private def box17503_0_gram813_run16 : Option (Grid 11) := box17503_0_gram813_run16Rows.map Grid.ofRows
private theorem box17503_0_gram813_run16_eq : (box17503_0_gram813_run8.bind (run row17503Orientation.signs 8 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a454a182a0a28551a454a182a093a890a8)) = box17503_0_gram813_run16 := by decide +kernel

private def box17503_0_gram813_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram813_run16.bind (run row17503Orientation.signs 8 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a4))).map Grid.toRows)
private def box17503_0_gram813_run24 : Option (Grid 11) := box17503_0_gram813_run24Rows.map Grid.ofRows
private theorem box17503_0_gram813_run24_eq : (box17503_0_gram813_run16.bind (run row17503Orientation.signs 8 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a4)) = box17503_0_gram813_run24 := by decide +kernel

private def box17503_0_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram813_run24.bind (run row17503Orientation.signs 8 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1))).map Grid.toRows)
private def box17503_0_gram813_run32 : Option (Grid 11) := box17503_0_gram813_run32Rows.map Grid.ofRows
private theorem box17503_0_gram813_run32_eq : (box17503_0_gram813_run24.bind (run row17503Orientation.signs 8 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1)) = box17503_0_gram813_run32 := by decide +kernel

private def box17503_0_gram813_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram813_run32.bind (run row17503Orientation.signs 8 0x90626032321092a3219332403210429821a5))).map Grid.toRows)
private def box17503_0_gram813_run40 : Option (Grid 11) := box17503_0_gram813_run40Rows.map Grid.ofRows
private theorem box17503_0_gram813_run40_eq : (box17503_0_gram813_run32.bind (run row17503Orientation.signs 8 0x90626032321092a3219332403210429821a5)) = box17503_0_gram813_run40 := by decide +kernel

private def box17503_0_gram813_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram813_run40.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_0_gram813_run48 : Option (Grid 11) := box17503_0_gram813_run48Rows.map Grid.ofRows
private theorem box17503_0_gram813_run48_eq : (box17503_0_gram813_run40.bind (run row17503Orientation.signs 1 0x9062)) = box17503_0_gram813_run48 := by decide +kernel

private theorem box17503_0_gram813_run : box17503_0_gram809_right.bind (run row17503Orientation.signs 49 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a454a182a0a28551a454a182a093a890a8a28551a4a943923182a093a8a285a94182a0a380431051a8918484a140a1a041) = box17503_0_gram813_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a454a182a0a28551a454a182a093a890a8a28551a4a943923182a093a8a285a94182a0a380431051a8918484a140a1a041 box17503_0_gram813_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a454a182a0a28551a454a182a093a890a8a28551a4a943923182a093a8a285a941 box17503_0_gram813_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a454a182a0a28551a454a182a093a890a8 box17503_0_gram813_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a4 box17503_0_gram813_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1 box17503_0_gram813_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x90626032321092a3219332403210429821a5 box17503_0_gram813_run40_eq (box17503_0_gram813_run48_eq))))))

def box17503_0_gram813 : Tree 11 := .close 49 0x90626032321092a3219332403210429821a5a293328082a0a28582a0a28551a454a1425182a0a28551a454a182a0a28551a454a182a0a28551a454a182a093a890a8a28551a4a943923182a093a8a285a94182a0a380431051a8918484a140a1a041
private theorem box17503_0_gram813_checked : box17503_0_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram809_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram813_run (by decide +kernel)

def box17503_0_gram809 : Tree 11 := .split 2 0xa0818031 1 10 (181641217566152) box17503_0_gram810 box17503_0_gram813
private theorem box17503_0_gram809_checked : box17503_0_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram807_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram809_run box17503_0_gram809_left_eq box17503_0_gram809_right_eq box17503_0_gram810_checked box17503_0_gram813_checked

def box17503_0_gram807 : Tree 11 := .split 6 0x90319381918484a184a0a083 1 8 (119229662738392) box17503_0_gram808 box17503_0_gram809
private theorem box17503_0_gram807_checked : box17503_0_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram799_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram807_run box17503_0_gram807_left_eq box17503_0_gram807_right_eq box17503_0_gram808_checked box17503_0_gram809_checked

def box17503_0_gram799 : Tree 11 := .split 1 0xa041 8 10 (-12558258973618) box17503_0_gram800 box17503_0_gram807
private theorem box17503_0_gram799_checked : box17503_0_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram789_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram799_run box17503_0_gram799_left_eq box17503_0_gram799_right_eq box17503_0_gram800_checked box17503_0_gram807_checked

def box17503_0_gram789 : Tree 11 := .split 1 0x8031 1 10 (168634836135957) box17503_0_gram790 box17503_0_gram799
theorem box17503_0_gram789_checked : box17503_0_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram788_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram789_run box17503_0_gram789_left_eq box17503_0_gram789_right_eq box17503_0_gram790_checked box17503_0_gram799_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram590_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_15_gram591_run0 : Option (Grid 11) := box17503_15_gram591_run0Rows.map Grid.ofRows
private theorem box17503_15_gram591_run0_eq : (box17503_15_gram590_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_15_gram591_run0 := by decide +kernel

private theorem box17503_15_gram591_run : box17503_15_gram590_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_15_gram591_run0 :=
  box17503_15_gram591_run0_eq

private def box17503_15_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram591_run0 0 0 1 10 (78309170554478) false).map Grid.toRows)
private def box17503_15_gram591_left : Option (Grid 11) := box17503_15_gram591_leftRows.map Grid.ofRows
private theorem box17503_15_gram591_left_eq : splitChild? row17503Orientation.signs box17503_15_gram591_run0 0 0 1 10 (78309170554478) false = box17503_15_gram591_left := by decide +kernel

private def box17503_15_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram591_run0 0 0 1 10 (78309170554478) true).map Grid.toRows)
private def box17503_15_gram591_right : Option (Grid 11) := box17503_15_gram591_rightRows.map Grid.ofRows
private theorem box17503_15_gram591_right_eq : splitChild? row17503Orientation.signs box17503_15_gram591_run0 0 0 1 10 (78309170554478) true = box17503_15_gram591_right := by decide +kernel

private theorem box17503_15_gram592_run : box17503_15_gram591_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram591_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram591_left

private def box17503_15_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram591_left 0 0 8 10 (-78309170554478) false).map Grid.toRows)
private def box17503_15_gram592_left : Option (Grid 11) := box17503_15_gram592_leftRows.map Grid.ofRows
private theorem box17503_15_gram592_left_eq : splitChild? row17503Orientation.signs box17503_15_gram591_left 0 0 8 10 (-78309170554478) false = box17503_15_gram592_left := by decide +kernel

private def box17503_15_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram591_left 0 0 8 10 (-78309170554478) true).map Grid.toRows)
private def box17503_15_gram592_right : Option (Grid 11) := box17503_15_gram592_rightRows.map Grid.ofRows
private theorem box17503_15_gram592_right_eq : splitChild? row17503Orientation.signs box17503_15_gram591_left 0 0 8 10 (-78309170554478) true = box17503_15_gram592_right := by decide +kernel

private def box17503_15_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram592_left.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_15_gram593_run0 : Option (Grid 11) := box17503_15_gram593_run0Rows.map Grid.ofRows
private theorem box17503_15_gram593_run0_eq : (box17503_15_gram592_left.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_15_gram593_run0 := by decide +kernel

private theorem box17503_15_gram593_run : box17503_15_gram592_left.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_15_gram593_run0 :=
  box17503_15_gram593_run0_eq

private def box17503_15_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram593_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram593_left : Option (Grid 11) := box17503_15_gram593_leftRows.map Grid.ofRows
private theorem box17503_15_gram593_left_eq : splitChild? row17503Orientation.signs box17503_15_gram593_run0 0 0 1 8 (129488755795221) false = box17503_15_gram593_left := by decide +kernel

private def box17503_15_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram593_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram593_right : Option (Grid 11) := box17503_15_gram593_rightRows.map Grid.ofRows
private theorem box17503_15_gram593_right_eq : splitChild? row17503Orientation.signs box17503_15_gram593_run0 0 0 1 8 (129488755795221) true = box17503_15_gram593_right := by decide +kernel

private def box17503_15_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram593_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381))).map Grid.toRows)
private def box17503_15_gram594_run0 : Option (Grid 11) := box17503_15_gram594_run0Rows.map Grid.ofRows
private theorem box17503_15_gram594_run0_eq : (box17503_15_gram593_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381)) = box17503_15_gram594_run0 := by decide +kernel

private theorem box17503_15_gram594_run : box17503_15_gram593_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381) = box17503_15_gram594_run0 :=
  box17503_15_gram594_run0_eq

def box17503_15_gram594 : Tree 11 := .close 5 0x87a1873171a887a3a381
private theorem box17503_15_gram594_checked : box17503_15_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram593_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram594_run (by decide +kernel)

private def box17503_15_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram593_right.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285918471837083904387a14381408184a082a0a08787a575a14081a251904175a851a870a887a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram595_run0 : Option (Grid 11) := box17503_15_gram595_run0Rows.map Grid.ofRows
private theorem box17503_15_gram595_run0_eq : (box17503_15_gram593_right.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285918471837083904387a14381408184a082a0a08787a575a14081a251904175a851a870a887a3518384a1a381a0818031)) = box17503_15_gram595_run0 := by decide +kernel

private def box17503_15_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram595_run0.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285918471837083904387a14381408184a082a0a08787a575a14081a251904175a8))).map Grid.toRows)
private def box17503_15_gram595_run8 : Option (Grid 11) := box17503_15_gram595_run8Rows.map Grid.ofRows
private theorem box17503_15_gram595_run8_eq : (box17503_15_gram595_run0.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285918471837083904387a14381408184a082a0a08787a575a14081a251904175a8)) = box17503_15_gram595_run8 := by decide +kernel

private def box17503_15_gram595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram595_run8.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285918471837083904387a14381408184a0))).map Grid.toRows)
private def box17503_15_gram595_run16 : Option (Grid 11) := box17503_15_gram595_run16Rows.map Grid.ofRows
private theorem box17503_15_gram595_run16_eq : (box17503_15_gram595_run8.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285918471837083904387a14381408184a0)) = box17503_15_gram595_run16 := by decide +kernel

private def box17503_15_gram595_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram595_run16.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285))).map Grid.toRows)
private def box17503_15_gram595_run24 : Option (Grid 11) := box17503_15_gram595_run24Rows.map Grid.ofRows
private theorem box17503_15_gram595_run24_eq : (box17503_15_gram595_run16.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285)) = box17503_15_gram595_run24 := by decide +kernel

private def box17503_15_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram595_run24.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a95187a08750879276a2857285))).map Grid.toRows)
private def box17503_15_gram595_run32 : Option (Grid 11) := box17503_15_gram595_run32Rows.map Grid.ofRows
private theorem box17503_15_gram595_run32_eq : (box17503_15_gram595_run24.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a95187a08750879276a2857285)) = box17503_15_gram595_run32 := by decide +kernel

private def box17503_15_gram595_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram595_run32.bind (run row17503Orientation.signs 4 0xa52121a0a1205120))).map Grid.toRows)
private def box17503_15_gram595_run40 : Option (Grid 11) := box17503_15_gram595_run40Rows.map Grid.ofRows
private theorem box17503_15_gram595_run40_eq : (box17503_15_gram595_run32.bind (run row17503Orientation.signs 4 0xa52121a0a1205120)) = box17503_15_gram595_run40 := by decide +kernel

private theorem box17503_15_gram595_run : box17503_15_gram593_right.bind (run row17503Orientation.signs 44 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285918471837083904387a14381408184a082a0a08787a575a14081a251904175a851a870a887a3518384a1a381a0818031) = box17503_15_gram595_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285918471837083904387a14381408184a082a0a08787a575a14081a251904175a851a870a887a3518384a1a381a0818031 box17503_15_gram595_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285918471837083904387a14381408184a082a0a08787a575a14081a251904175a8 box17503_15_gram595_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285918471837083904387a14381408184a0 box17503_15_gram595_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285 box17503_15_gram595_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa52121a0a1205120a21021a95187a08750879276a2857285 box17503_15_gram595_run32_eq (box17503_15_gram595_run40_eq)))))

def box17503_15_gram595 : Tree 11 := .close 44 0xa52121a0a1205120a21021a95187a08750879276a285728591849781873184a082a0a980a087a285918471837083904387a14381408184a082a0a08787a575a14081a251904175a851a870a887a3518384a1a381a0818031
private theorem box17503_15_gram595_checked : box17503_15_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram593_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram595_run (by decide +kernel)

def box17503_15_gram593 : Tree 11 := .split 3 0x53a8a083a381 1 8 (129488755795221) box17503_15_gram594 box17503_15_gram595
private theorem box17503_15_gram593_checked : box17503_15_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram592_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram593_run box17503_15_gram593_left_eq box17503_15_gram593_right_eq box17503_15_gram594_checked box17503_15_gram595_checked

private theorem box17503_15_gram596_run : box17503_15_gram592_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram592_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram592_right

private def box17503_15_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram592_right 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram596_left : Option (Grid 11) := box17503_15_gram596_leftRows.map Grid.ofRows
private theorem box17503_15_gram596_left_eq : splitChild? row17503Orientation.signs box17503_15_gram592_right 0 0 1 8 (129488755795221) false = box17503_15_gram596_left := by decide +kernel

private def box17503_15_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram592_right 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram596_right : Option (Grid 11) := box17503_15_gram596_rightRows.map Grid.ofRows
private theorem box17503_15_gram596_right_eq : splitChild? row17503Orientation.signs box17503_15_gram592_right 0 0 1 8 (129488755795221) true = box17503_15_gram596_right := by decide +kernel

private def box17503_15_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram596_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_15_gram597_run0 : Option (Grid 11) := box17503_15_gram597_run0Rows.map Grid.ofRows
private theorem box17503_15_gram597_run0_eq : (box17503_15_gram596_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_15_gram597_run0 := by decide +kernel

private theorem box17503_15_gram597_run : box17503_15_gram596_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_15_gram597_run0 :=
  box17503_15_gram597_run0_eq

def box17503_15_gram597 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_15_gram597_checked : box17503_15_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram596_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram597_run (by decide +kernel)

private def box17503_15_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram596_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_15_gram598_run0 : Option (Grid 11) := box17503_15_gram598_run0Rows.map Grid.ofRows
private theorem box17503_15_gram598_run0_eq : (box17503_15_gram596_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_15_gram598_run0 := by decide +kernel

private theorem box17503_15_gram598_run : box17503_15_gram596_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_15_gram598_run0 :=
  box17503_15_gram598_run0_eq

def box17503_15_gram598 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_15_gram598_checked : box17503_15_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram596_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram598_run (by decide +kernel)

def box17503_15_gram596 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram597 box17503_15_gram598
private theorem box17503_15_gram596_checked : box17503_15_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram592_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram596_run box17503_15_gram596_left_eq box17503_15_gram596_right_eq box17503_15_gram597_checked box17503_15_gram598_checked

def box17503_15_gram592 : Tree 11 := .split 0 0x0 8 10 (-78309170554478) box17503_15_gram593 box17503_15_gram596
private theorem box17503_15_gram592_checked : box17503_15_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram591_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram592_run box17503_15_gram592_left_eq box17503_15_gram592_right_eq box17503_15_gram593_checked box17503_15_gram596_checked

private def box17503_15_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram591_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_15_gram599_run0 : Option (Grid 11) := box17503_15_gram599_run0Rows.map Grid.ofRows
private theorem box17503_15_gram599_run0_eq : (box17503_15_gram591_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_15_gram599_run0 := by decide +kernel

private theorem box17503_15_gram599_run : box17503_15_gram591_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_15_gram599_run0 :=
  box17503_15_gram599_run0_eq

private def box17503_15_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram599_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
private def box17503_15_gram599_left : Option (Grid 11) := box17503_15_gram599_leftRows.map Grid.ofRows
private theorem box17503_15_gram599_left_eq : splitChild? row17503Orientation.signs box17503_15_gram599_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram599_left := by decide +kernel

private def box17503_15_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram599_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
private def box17503_15_gram599_right : Option (Grid 11) := box17503_15_gram599_rightRows.map Grid.ofRows
private theorem box17503_15_gram599_right_eq : splitChild? row17503Orientation.signs box17503_15_gram599_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram599_right := by decide +kernel

private def box17503_15_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram599_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_15_gram600_run0 : Option (Grid 11) := box17503_15_gram600_run0Rows.map Grid.ofRows
private theorem box17503_15_gram600_run0_eq : (box17503_15_gram599_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_15_gram600_run0 := by decide +kernel

private theorem box17503_15_gram600_run : box17503_15_gram599_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_15_gram600_run0 :=
  box17503_15_gram600_run0_eq

private def box17503_15_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram600_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram600_left : Option (Grid 11) := box17503_15_gram600_leftRows.map Grid.ofRows
private theorem box17503_15_gram600_left_eq : splitChild? row17503Orientation.signs box17503_15_gram600_run0 0 0 1 8 (129488755795221) false = box17503_15_gram600_left := by decide +kernel

private def box17503_15_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram600_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram600_right : Option (Grid 11) := box17503_15_gram600_rightRows.map Grid.ofRows
private theorem box17503_15_gram600_right_eq : splitChild? row17503Orientation.signs box17503_15_gram600_run0 0 0 1 8 (129488755795221) true = box17503_15_gram600_right := by decide +kernel

private def box17503_15_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram600_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a25151a85183408153a8a381a08187318031))).map Grid.toRows)
private def box17503_15_gram601_run0 : Option (Grid 11) := box17503_15_gram601_run0Rows.map Grid.ofRows
private theorem box17503_15_gram601_run0_eq : (box17503_15_gram600_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a25151a85183408153a8a381a08187318031)) = box17503_15_gram601_run0 := by decide +kernel

private def box17503_15_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram601_run0.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a251))).map Grid.toRows)
private def box17503_15_gram601_run8 : Option (Grid 11) := box17503_15_gram601_run8Rows.map Grid.ofRows
private theorem box17503_15_gram601_run8_eq : (box17503_15_gram601_run0.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a251)) = box17503_15_gram601_run8 := by decide +kernel

private def box17503_15_gram601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram601_run8.bind (run row17503Orientation.signs 5 0xa28582a1a28582a1a285))).map Grid.toRows)
private def box17503_15_gram601_run16 : Option (Grid 11) := box17503_15_gram601_run16Rows.map Grid.ofRows
private theorem box17503_15_gram601_run16_eq : (box17503_15_gram601_run8.bind (run row17503Orientation.signs 5 0xa28582a1a28582a1a285)) = box17503_15_gram601_run16 := by decide +kernel

private theorem box17503_15_gram601_run : box17503_15_gram600_left.bind (run row17503Orientation.signs 21 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a25151a85183408153a8a381a08187318031) = box17503_15_gram601_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a25151a85183408153a8a381a08187318031 box17503_15_gram601_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a251 box17503_15_gram601_run8_eq (box17503_15_gram601_run16_eq))

private def box17503_15_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram601_run16 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram601_left : Option (Grid 11) := box17503_15_gram601_leftRows.map Grid.ofRows
private theorem box17503_15_gram601_left_eq : splitChild? row17503Orientation.signs box17503_15_gram601_run16 0 0 1 10 (90587810997658) false = box17503_15_gram601_left := by decide +kernel

private def box17503_15_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram601_run16 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram601_right : Option (Grid 11) := box17503_15_gram601_rightRows.map Grid.ofRows
private theorem box17503_15_gram601_right_eq : splitChild? row17503Orientation.signs box17503_15_gram601_run16 0 0 1 10 (90587810997658) true = box17503_15_gram601_right := by decide +kernel

private def box17503_15_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram601_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_15_gram602_run0 : Option (Grid 11) := box17503_15_gram602_run0Rows.map Grid.ofRows
private theorem box17503_15_gram602_run0_eq : (box17503_15_gram601_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_15_gram602_run0 := by decide +kernel

private theorem box17503_15_gram602_run : box17503_15_gram601_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_15_gram602_run0 :=
  box17503_15_gram602_run0_eq

def box17503_15_gram602 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_15_gram602_checked : box17503_15_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram601_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram602_run (by decide +kernel)

private def box17503_15_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram601_right.bind (run row17503Orientation.signs 8 0x92769285728575a19781873182a0958050a85187a087a285908471837083817387a175a14081904184a082a075a8a285918487a384a182a1a381a041))).map Grid.toRows)
private def box17503_15_gram603_run0 : Option (Grid 11) := box17503_15_gram603_run0Rows.map Grid.ofRows
private theorem box17503_15_gram603_run0_eq : (box17503_15_gram601_right.bind (run row17503Orientation.signs 8 0x92769285728575a19781873182a0958050a85187a087a285908471837083817387a175a14081904184a082a075a8a285918487a384a182a1a381a041)) = box17503_15_gram603_run0 := by decide +kernel

private def box17503_15_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram603_run0.bind (run row17503Orientation.signs 8 0x92769285728575a19781873182a0958050a85187a087a285908471837083817387a175a14081904184a082a0))).map Grid.toRows)
private def box17503_15_gram603_run8 : Option (Grid 11) := box17503_15_gram603_run8Rows.map Grid.ofRows
private theorem box17503_15_gram603_run8_eq : (box17503_15_gram603_run0.bind (run row17503Orientation.signs 8 0x92769285728575a19781873182a0958050a85187a087a285908471837083817387a175a14081904184a082a0)) = box17503_15_gram603_run8 := by decide +kernel

private def box17503_15_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram603_run8.bind (run row17503Orientation.signs 8 0x92769285728575a19781873182a0958050a85187a087a28590847183))).map Grid.toRows)
private def box17503_15_gram603_run16 : Option (Grid 11) := box17503_15_gram603_run16Rows.map Grid.ofRows
private theorem box17503_15_gram603_run16_eq : (box17503_15_gram603_run8.bind (run row17503Orientation.signs 8 0x92769285728575a19781873182a0958050a85187a087a28590847183)) = box17503_15_gram603_run16 := by decide +kernel

private def box17503_15_gram603_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram603_run16.bind (run row17503Orientation.signs 6 0x92769285728575a197818731))).map Grid.toRows)
private def box17503_15_gram603_run24 : Option (Grid 11) := box17503_15_gram603_run24Rows.map Grid.ofRows
private theorem box17503_15_gram603_run24_eq : (box17503_15_gram603_run16.bind (run row17503Orientation.signs 6 0x92769285728575a197818731)) = box17503_15_gram603_run24 := by decide +kernel

private theorem box17503_15_gram603_run : box17503_15_gram601_right.bind (run row17503Orientation.signs 30 0x92769285728575a19781873182a0958050a85187a087a285908471837083817387a175a14081904184a082a075a8a285918487a384a182a1a381a041) = box17503_15_gram603_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x92769285728575a19781873182a0958050a85187a087a285908471837083817387a175a14081904184a082a075a8a285918487a384a182a1a381a041 box17503_15_gram603_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x92769285728575a19781873182a0958050a85187a087a285908471837083817387a175a14081904184a082a0 box17503_15_gram603_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x92769285728575a19781873182a0958050a85187a087a28590847183 box17503_15_gram603_run16_eq (box17503_15_gram603_run24_eq)))

def box17503_15_gram603 : Tree 11 := .close 30 0x92769285728575a19781873182a0958050a85187a087a285908471837083817387a175a14081904184a082a075a8a285918487a384a182a1a381a041
private theorem box17503_15_gram603_checked : box17503_15_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram601_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram603_run (by decide +kernel)

def box17503_15_gram601 : Tree 11 := .split 21 0xa28582a1a28582a1a28582a1a28582a1a28582a1a28582a1a25151a85183408153a8a381a08187318031 1 10 (90587810997658) box17503_15_gram602 box17503_15_gram603
private theorem box17503_15_gram601_checked : box17503_15_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram600_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram601_run box17503_15_gram601_left_eq box17503_15_gram601_right_eq box17503_15_gram602_checked box17503_15_gram603_checked

private def box17503_15_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram600_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031))).map Grid.toRows)
private def box17503_15_gram604_run0 : Option (Grid 11) := box17503_15_gram604_run0Rows.map Grid.ofRows
private theorem box17503_15_gram604_run0_eq : (box17503_15_gram600_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031)) = box17503_15_gram604_run0 := by decide +kernel

private theorem box17503_15_gram604_run : box17503_15_gram600_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031) = box17503_15_gram604_run0 :=
  box17503_15_gram604_run0_eq

private def box17503_15_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram604_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram604_left : Option (Grid 11) := box17503_15_gram604_leftRows.map Grid.ofRows
private theorem box17503_15_gram604_left_eq : splitChild? row17503Orientation.signs box17503_15_gram604_run0 0 0 1 10 (90587810997658) false = box17503_15_gram604_left := by decide +kernel

private def box17503_15_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram604_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram604_right : Option (Grid 11) := box17503_15_gram604_rightRows.map Grid.ofRows
private theorem box17503_15_gram604_right_eq : splitChild? row17503Orientation.signs box17503_15_gram604_run0 0 0 1 10 (90587810997658) true = box17503_15_gram604_right := by decide +kernel

private def box17503_15_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram604_left.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a28572859184a97475a174a19781748184a082a050a85187a087718387a175a14081a25151a870a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram605_run0 : Option (Grid 11) := box17503_15_gram605_run0Rows.map Grid.ofRows
private theorem box17503_15_gram605_run0_eq : (box17503_15_gram604_left.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a28572859184a97475a174a19781748184a082a050a85187a087718387a175a14081a25151a870a8918487a384a1a381a081)) = box17503_15_gram605_run0 := by decide +kernel

private def box17503_15_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram605_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a28572859184a97475a174a19781748184a082a050a85187a087718387a175a14081))).map Grid.toRows)
private def box17503_15_gram605_run8 : Option (Grid 11) := box17503_15_gram605_run8Rows.map Grid.ofRows
private theorem box17503_15_gram605_run8_eq : (box17503_15_gram605_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a28572859184a97475a174a19781748184a082a050a85187a087718387a175a14081)) = box17503_15_gram605_run8 := by decide +kernel

private def box17503_15_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram605_run8.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a28572859184a97475a174a19781748184a0))).map Grid.toRows)
private def box17503_15_gram605_run16 : Option (Grid 11) := box17503_15_gram605_run16Rows.map Grid.ofRows
private theorem box17503_15_gram605_run16_eq : (box17503_15_gram605_run8.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a28572859184a97475a174a19781748184a0)) = box17503_15_gram605_run16 := by decide +kernel

private def box17503_15_gram605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram605_run16.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a285))).map Grid.toRows)
private def box17503_15_gram605_run24 : Option (Grid 11) := box17503_15_gram605_run24Rows.map Grid.ofRows
private theorem box17503_15_gram605_run24_eq : (box17503_15_gram605_run16.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92121a09276a285)) = box17503_15_gram605_run24 := by decide +kernel

private def box17503_15_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram605_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram605_run32 : Option (Grid 11) := box17503_15_gram605_run32Rows.map Grid.ofRows
private theorem box17503_15_gram605_run32_eq : (box17503_15_gram605_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram605_run32 := by decide +kernel

private theorem box17503_15_gram605_run : box17503_15_gram604_left.bind (run row17503Orientation.signs 33 0x8094905295a192a19041a92121a09276a28572859184a97475a174a19781748184a082a050a85187a087718387a175a14081a25151a870a8918487a384a1a381a081) = box17503_15_gram605_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8094905295a192a19041a92121a09276a28572859184a97475a174a19781748184a082a050a85187a087718387a175a14081a25151a870a8918487a384a1a381a081 box17503_15_gram605_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8094905295a192a19041a92121a09276a28572859184a97475a174a19781748184a082a050a85187a087718387a175a14081 box17503_15_gram605_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8094905295a192a19041a92121a09276a28572859184a97475a174a19781748184a0 box17503_15_gram605_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905295a192a19041a92121a09276a285 box17503_15_gram605_run24_eq (box17503_15_gram605_run32_eq))))

def box17503_15_gram605 : Tree 11 := .close 33 0x8094905295a192a19041a92121a09276a28572859184a97475a174a19781748184a082a050a85187a087718387a175a14081a25151a870a8918487a384a1a381a081
private theorem box17503_15_gram605_checked : box17503_15_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram604_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram605_run (by decide +kernel)

private def box17503_15_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram604_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_15_gram606_run0 : Option (Grid 11) := box17503_15_gram606_run0Rows.map Grid.ofRows
private theorem box17503_15_gram606_run0_eq : (box17503_15_gram604_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_15_gram606_run0 := by decide +kernel

private theorem box17503_15_gram606_run : box17503_15_gram604_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_15_gram606_run0 :=
  box17503_15_gram606_run0_eq

private def box17503_15_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram606_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram606_left : Option (Grid 11) := box17503_15_gram606_leftRows.map Grid.ofRows
private theorem box17503_15_gram606_left_eq : splitChild? row17503Orientation.signs box17503_15_gram606_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram606_left := by decide +kernel

private def box17503_15_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram606_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram606_right : Option (Grid 11) := box17503_15_gram606_rightRows.map Grid.ofRows
private theorem box17503_15_gram606_right_eq : splitChild? row17503Orientation.signs box17503_15_gram606_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram606_right := by decide +kernel

private def box17503_15_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram606_left.bind (run row17503Orientation.signs 8 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276a2857285a981978182a0a087a285918484a082a070a8a08782a587a175a14081a25184a051a870a887a3a381a0814081))).map Grid.toRows)
private def box17503_15_gram607_run0 : Option (Grid 11) := box17503_15_gram607_run0Rows.map Grid.ofRows
private theorem box17503_15_gram607_run0_eq : (box17503_15_gram606_left.bind (run row17503Orientation.signs 8 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276a2857285a981978182a0a087a285918484a082a070a8a08782a587a175a14081a25184a051a870a887a3a381a0814081)) = box17503_15_gram607_run0 := by decide +kernel

private def box17503_15_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram607_run0.bind (run row17503Orientation.signs 8 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276a2857285a981978182a0a087a285918484a082a070a8a08782a587a175a14081))).map Grid.toRows)
private def box17503_15_gram607_run8 : Option (Grid 11) := box17503_15_gram607_run8Rows.map Grid.ofRows
private theorem box17503_15_gram607_run8_eq : (box17503_15_gram607_run0.bind (run row17503Orientation.signs 8 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276a2857285a981978182a0a087a285918484a082a070a8a08782a587a175a14081)) = box17503_15_gram607_run8 := by decide +kernel

private def box17503_15_gram607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram607_run8.bind (run row17503Orientation.signs 8 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276a2857285a981978182a0a087a2859184))).map Grid.toRows)
private def box17503_15_gram607_run16 : Option (Grid 11) := box17503_15_gram607_run16Rows.map Grid.ofRows
private theorem box17503_15_gram607_run16_eq : (box17503_15_gram607_run8.bind (run row17503Orientation.signs 8 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276a2857285a981978182a0a087a2859184)) = box17503_15_gram607_run16 := by decide +kernel

private def box17503_15_gram607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram607_run16.bind (run row17503Orientation.signs 8 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276))).map Grid.toRows)
private def box17503_15_gram607_run24 : Option (Grid 11) := box17503_15_gram607_run24Rows.map Grid.ofRows
private theorem box17503_15_gram607_run24_eq : (box17503_15_gram607_run16.bind (run row17503Orientation.signs 8 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276)) = box17503_15_gram607_run24 := by decide +kernel

private def box17503_15_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram607_run24.bind (run row17503Orientation.signs 5 0x92a1a291a941a92121a0))).map Grid.toRows)
private def box17503_15_gram607_run32 : Option (Grid 11) := box17503_15_gram607_run32Rows.map Grid.ofRows
private theorem box17503_15_gram607_run32_eq : (box17503_15_gram607_run24.bind (run row17503Orientation.signs 5 0x92a1a291a941a92121a0)) = box17503_15_gram607_run32 := by decide +kernel

private theorem box17503_15_gram607_run : box17503_15_gram606_left.bind (run row17503Orientation.signs 37 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276a2857285a981978182a0a087a285918484a082a070a8a08782a587a175a14081a25184a051a870a887a3a381a0814081) = box17503_15_gram607_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276a2857285a981978182a0a087a285918484a082a070a8a08782a587a175a14081a25184a051a870a887a3a381a0814081 box17503_15_gram607_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276a2857285a981978182a0a087a285918484a082a070a8a08782a587a175a14081 box17503_15_gram607_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276a2857285a981978182a0a087a2859184 box17503_15_gram607_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276 box17503_15_gram607_run24_eq (box17503_15_gram607_run32_eq))))

def box17503_15_gram607 : Tree 11 := .close 37 0x92a1a291a941a92121a021a99276a28591a272a182a021a09276a2857285a981978182a0a087a285918484a082a070a8a08782a587a175a14081a25184a051a870a887a3a381a0814081
private theorem box17503_15_gram607_checked : box17503_15_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram606_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram607_run (by decide +kernel)

private def box17503_15_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram606_right.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a095809276a2857285908475a19781408184a082a050a8a08787a14081a251904151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram608_run0 : Option (Grid 11) := box17503_15_gram608_run0Rows.map Grid.ofRows
private theorem box17503_15_gram608_run0_eq : (box17503_15_gram606_right.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a095809276a2857285908475a19781408184a082a050a8a08787a14081a251904151a8918487a384a1a381a081)) = box17503_15_gram608_run0 := by decide +kernel

private def box17503_15_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram608_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a095809276a2857285908475a19781408184a082a050a8a08787a14081))).map Grid.toRows)
private def box17503_15_gram608_run8 : Option (Grid 11) := box17503_15_gram608_run8Rows.map Grid.ofRows
private theorem box17503_15_gram608_run8_eq : (box17503_15_gram608_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a095809276a2857285908475a19781408184a082a050a8a08787a14081)) = box17503_15_gram608_run8 := by decide +kernel

private def box17503_15_gram608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram608_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a095809276a2857285908475a1))).map Grid.toRows)
private def box17503_15_gram608_run16 : Option (Grid 11) := box17503_15_gram608_run16Rows.map Grid.ofRows
private theorem box17503_15_gram608_run16_eq : (box17503_15_gram608_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a095809276a2857285908475a1)) = box17503_15_gram608_run16 := by decide +kernel

private def box17503_15_gram608_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram608_run16.bind (run row17503Orientation.signs 3 0x905295a192a1))).map Grid.toRows)
private def box17503_15_gram608_run24 : Option (Grid 11) := box17503_15_gram608_run24Rows.map Grid.ofRows
private theorem box17503_15_gram608_run24_eq : (box17503_15_gram608_run16.bind (run row17503Orientation.signs 3 0x905295a192a1)) = box17503_15_gram608_run24 := by decide +kernel

private theorem box17503_15_gram608_run : box17503_15_gram606_right.bind (run row17503Orientation.signs 27 0x905295a192a1a92121a095809276a2857285908475a19781408184a082a050a8a08787a14081a251904151a8918487a384a1a381a081) = box17503_15_gram608_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905295a192a1a92121a095809276a2857285908475a19781408184a082a050a8a08787a14081a251904151a8918487a384a1a381a081 box17503_15_gram608_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905295a192a1a92121a095809276a2857285908475a19781408184a082a050a8a08787a14081 box17503_15_gram608_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905295a192a1a92121a095809276a2857285908475a1 box17503_15_gram608_run16_eq (box17503_15_gram608_run24_eq)))

def box17503_15_gram608 : Tree 11 := .close 27 0x905295a192a1a92121a095809276a2857285908475a19781408184a082a050a8a08787a14081a251904151a8918487a384a1a381a081
private theorem box17503_15_gram608_checked : box17503_15_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram606_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram608_run (by decide +kernel)

def box17503_15_gram606 : Tree 11 := .split 1 0x84a1 8 10 (-90587810997658) box17503_15_gram607 box17503_15_gram608
private theorem box17503_15_gram606_checked : box17503_15_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram604_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram606_run box17503_15_gram606_left_eq box17503_15_gram606_right_eq box17503_15_gram607_checked box17503_15_gram608_checked

def box17503_15_gram604 : Tree 11 := .split 4 0x518353a8a3818031 1 10 (90587810997658) box17503_15_gram605 box17503_15_gram606
private theorem box17503_15_gram604_checked : box17503_15_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram600_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram604_run box17503_15_gram604_left_eq box17503_15_gram604_right_eq box17503_15_gram605_checked box17503_15_gram606_checked

def box17503_15_gram600 : Tree 11 := .split 3 0xa041408184a1 1 8 (129488755795221) box17503_15_gram601 box17503_15_gram604
private theorem box17503_15_gram600_checked : box17503_15_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram599_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram600_run box17503_15_gram600_left_eq box17503_15_gram600_right_eq box17503_15_gram601_checked box17503_15_gram604_checked

private def box17503_15_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram599_right.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_15_gram609_run0 : Option (Grid 11) := box17503_15_gram609_run0Rows.map Grid.ofRows
private theorem box17503_15_gram609_run0_eq : (box17503_15_gram599_right.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_15_gram609_run0 := by decide +kernel

private theorem box17503_15_gram609_run : box17503_15_gram599_right.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_15_gram609_run0 :=
  box17503_15_gram609_run0_eq

private def box17503_15_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram609_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram609_left : Option (Grid 11) := box17503_15_gram609_leftRows.map Grid.ofRows
private theorem box17503_15_gram609_left_eq : splitChild? row17503Orientation.signs box17503_15_gram609_run0 0 0 1 8 (129488755795221) false = box17503_15_gram609_left := by decide +kernel

private def box17503_15_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram609_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram609_right : Option (Grid 11) := box17503_15_gram609_rightRows.map Grid.ofRows
private theorem box17503_15_gram609_right_eq : splitChild? row17503Orientation.signs box17503_15_gram609_run0 0 0 1 8 (129488755795221) true = box17503_15_gram609_right := by decide +kernel

private def box17503_15_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram609_left.bind (run row17503Orientation.signs 3 0x87a3a3818731))).map Grid.toRows)
private def box17503_15_gram610_run0 : Option (Grid 11) := box17503_15_gram610_run0Rows.map Grid.ofRows
private theorem box17503_15_gram610_run0_eq : (box17503_15_gram609_left.bind (run row17503Orientation.signs 3 0x87a3a3818731)) = box17503_15_gram610_run0 := by decide +kernel

private theorem box17503_15_gram610_run : box17503_15_gram609_left.bind (run row17503Orientation.signs 3 0x87a3a3818731) = box17503_15_gram610_run0 :=
  box17503_15_gram610_run0_eq

private def box17503_15_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram610_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram610_left : Option (Grid 11) := box17503_15_gram610_leftRows.map Grid.ofRows
private theorem box17503_15_gram610_left_eq : splitChild? row17503Orientation.signs box17503_15_gram610_run0 0 0 1 10 (90587810997658) false = box17503_15_gram610_left := by decide +kernel

private def box17503_15_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram610_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram610_right : Option (Grid 11) := box17503_15_gram610_rightRows.map Grid.ofRows
private theorem box17503_15_gram610_right_eq : splitChild? row17503Orientation.signs box17503_15_gram610_run0 0 0 1 10 (90587810997658) true = box17503_15_gram610_right := by decide +kernel

private def box17503_15_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram610_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_15_gram611_run0 : Option (Grid 11) := box17503_15_gram611_run0Rows.map Grid.ofRows
private theorem box17503_15_gram611_run0_eq : (box17503_15_gram610_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_15_gram611_run0 := by decide +kernel

private theorem box17503_15_gram611_run : box17503_15_gram610_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_15_gram611_run0 :=
  box17503_15_gram611_run0_eq

def box17503_15_gram611 : Tree 11 := .close 1 0x87a1
private theorem box17503_15_gram611_checked : box17503_15_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram610_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram611_run (by decide +kernel)

private def box17503_15_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram610_right.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_15_gram612_run0 : Option (Grid 11) := box17503_15_gram612_run0Rows.map Grid.ofRows
private theorem box17503_15_gram612_run0_eq : (box17503_15_gram610_right.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_15_gram612_run0 := by decide +kernel

private theorem box17503_15_gram612_run : box17503_15_gram610_right.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_15_gram612_run0 :=
  box17503_15_gram612_run0_eq

def box17503_15_gram612 : Tree 11 := .close 2 0x817387a1
private theorem box17503_15_gram612_checked : box17503_15_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram610_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram612_run (by decide +kernel)

def box17503_15_gram610 : Tree 11 := .split 3 0x87a3a3818731 1 10 (90587810997658) box17503_15_gram611 box17503_15_gram612
private theorem box17503_15_gram610_checked : box17503_15_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram609_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram610_run box17503_15_gram610_left_eq box17503_15_gram610_right_eq box17503_15_gram611_checked box17503_15_gram612_checked

private def box17503_15_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram609_right.bind (run row17503Orientation.signs 6 0x408151a8518384a1a0818031))).map Grid.toRows)
private def box17503_15_gram613_run0 : Option (Grid 11) := box17503_15_gram613_run0Rows.map Grid.ofRows
private theorem box17503_15_gram613_run0_eq : (box17503_15_gram609_right.bind (run row17503Orientation.signs 6 0x408151a8518384a1a0818031)) = box17503_15_gram613_run0 := by decide +kernel

private theorem box17503_15_gram613_run : box17503_15_gram609_right.bind (run row17503Orientation.signs 6 0x408151a8518384a1a0818031) = box17503_15_gram613_run0 :=
  box17503_15_gram613_run0_eq

private def box17503_15_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram613_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram613_left : Option (Grid 11) := box17503_15_gram613_leftRows.map Grid.ofRows
private theorem box17503_15_gram613_left_eq : splitChild? row17503Orientation.signs box17503_15_gram613_run0 0 0 1 10 (90587810997658) false = box17503_15_gram613_left := by decide +kernel

private def box17503_15_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram613_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram613_right : Option (Grid 11) := box17503_15_gram613_rightRows.map Grid.ofRows
private theorem box17503_15_gram613_right_eq : splitChild? row17503Orientation.signs box17503_15_gram613_run0 0 0 1 10 (90587810997658) true = box17503_15_gram613_right := by decide +kernel

private def box17503_15_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram613_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95187a08750879276a28572859184a97471837083817387a175a174a197817481873184a082a075a871a851a85187a08787a5918475a184a1a081a251))).map Grid.toRows)
private def box17503_15_gram614_run0 : Option (Grid 11) := box17503_15_gram614_run0Rows.map Grid.ofRows
private theorem box17503_15_gram614_run0_eq : (box17503_15_gram613_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95187a08750879276a28572859184a97471837083817387a175a174a197817481873184a082a075a871a851a85187a08787a5918475a184a1a081a251)) = box17503_15_gram614_run0 := by decide +kernel

private def box17503_15_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram614_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95187a08750879276a28572859184a97471837083817387a175a174a197817481873184a082a075a871a851a8))).map Grid.toRows)
private def box17503_15_gram614_run8 : Option (Grid 11) := box17503_15_gram614_run8Rows.map Grid.ofRows
private theorem box17503_15_gram614_run8_eq : (box17503_15_gram614_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95187a08750879276a28572859184a97471837083817387a175a174a197817481873184a082a075a871a851a8)) = box17503_15_gram614_run8 := by decide +kernel

private def box17503_15_gram614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram614_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95187a08750879276a28572859184a97471837083817387a175a174a1))).map Grid.toRows)
private def box17503_15_gram614_run16 : Option (Grid 11) := box17503_15_gram614_run16Rows.map Grid.ofRows
private theorem box17503_15_gram614_run16_eq : (box17503_15_gram614_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95187a08750879276a28572859184a97471837083817387a175a174a1)) = box17503_15_gram614_run16 := by decide +kernel

private def box17503_15_gram614_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram614_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95187a08750879276a2857285))).map Grid.toRows)
private def box17503_15_gram614_run24 : Option (Grid 11) := box17503_15_gram614_run24Rows.map Grid.ofRows
private theorem box17503_15_gram614_run24_eq : (box17503_15_gram614_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95187a08750879276a2857285)) = box17503_15_gram614_run24 := by decide +kernel

private def box17503_15_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram614_run24.bind (run row17503Orientation.signs 3 0xa25121a05120))).map Grid.toRows)
private def box17503_15_gram614_run32 : Option (Grid 11) := box17503_15_gram614_run32Rows.map Grid.ofRows
private theorem box17503_15_gram614_run32_eq : (box17503_15_gram614_run24.bind (run row17503Orientation.signs 3 0xa25121a05120)) = box17503_15_gram614_run32 := by decide +kernel

private theorem box17503_15_gram614_run : box17503_15_gram613_left.bind (run row17503Orientation.signs 35 0xa25121a05120a21021a95187a08750879276a28572859184a97471837083817387a175a174a197817481873184a082a075a871a851a85187a08787a5918475a184a1a081a251) = box17503_15_gram614_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa25121a05120a21021a95187a08750879276a28572859184a97471837083817387a175a174a197817481873184a082a075a871a851a85187a08787a5918475a184a1a081a251 box17503_15_gram614_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa25121a05120a21021a95187a08750879276a28572859184a97471837083817387a175a174a197817481873184a082a075a871a851a8 box17503_15_gram614_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a05120a21021a95187a08750879276a28572859184a97471837083817387a175a174a1 box17503_15_gram614_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a05120a21021a95187a08750879276a2857285 box17503_15_gram614_run24_eq (box17503_15_gram614_run32_eq))))

def box17503_15_gram614 : Tree 11 := .close 35 0xa25121a05120a21021a95187a08750879276a28572859184a97471837083817387a175a174a197817481873184a082a075a871a851a85187a08787a5918475a184a1a081a251
private theorem box17503_15_gram614_checked : box17503_15_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram613_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram614_run (by decide +kernel)

private def box17503_15_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram613_right.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974718375a174a197817481873184a082a075a85187a0877183708387a175a14081a25175a851a8918487a384a1a381a371))).map Grid.toRows)
private def box17503_15_gram615_run0 : Option (Grid 11) := box17503_15_gram615_run0Rows.map Grid.ofRows
private theorem box17503_15_gram615_run0_eq : (box17503_15_gram613_right.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974718375a174a197817481873184a082a075a85187a0877183708387a175a14081a25175a851a8918487a384a1a381a371)) = box17503_15_gram615_run0 := by decide +kernel

private def box17503_15_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram615_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974718375a174a197817481873184a082a075a85187a0877183708387a175a14081))).map Grid.toRows)
private def box17503_15_gram615_run8 : Option (Grid 11) := box17503_15_gram615_run8Rows.map Grid.ofRows
private theorem box17503_15_gram615_run8_eq : (box17503_15_gram615_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974718375a174a197817481873184a082a075a85187a0877183708387a175a14081)) = box17503_15_gram615_run8 := by decide +kernel

private def box17503_15_gram615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram615_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974718375a174a197817481873184a082a0))).map Grid.toRows)
private def box17503_15_gram615_run16 : Option (Grid 11) := box17503_15_gram615_run16Rows.map Grid.ofRows
private theorem box17503_15_gram615_run16_eq : (box17503_15_gram615_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974718375a174a197817481873184a082a0)) = box17503_15_gram615_run16 := by decide +kernel

private def box17503_15_gram615_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram615_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974))).map Grid.toRows)
private def box17503_15_gram615_run24 : Option (Grid 11) := box17503_15_gram615_run24Rows.map Grid.ofRows
private theorem box17503_15_gram615_run24_eq : (box17503_15_gram615_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974)) = box17503_15_gram615_run24 := by decide +kernel

private def box17503_15_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram615_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321021a9))).map Grid.toRows)
private def box17503_15_gram615_run32 : Option (Grid 11) := box17503_15_gram615_run32Rows.map Grid.ofRows
private theorem box17503_15_gram615_run32_eq : (box17503_15_gram615_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121305120321021a9)) = box17503_15_gram615_run32 := by decide +kernel

private theorem box17503_15_gram615_run : box17503_15_gram613_right.bind (run row17503Orientation.signs 40 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974718375a174a197817481873184a082a075a85187a0877183708387a175a14081a25175a851a8918487a384a1a381a371) = box17503_15_gram615_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974718375a174a197817481873184a082a075a85187a0877183708387a175a14081a25175a851a8918487a384a1a381a371 box17503_15_gram615_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974718375a174a197817481873184a082a075a85187a0877183708387a175a14081 box17503_15_gram615_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974718375a174a197817481873184a082a0 box17503_15_gram615_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974 box17503_15_gram615_run24_eq (box17503_15_gram615_run32_eq))))

def box17503_15_gram615 : Tree 11 := .close 40 0x92a1a291a251a92121305120321021a950a85187a0879276a28572859184a974718375a174a197817481873184a082a075a85187a0877183708387a175a14081a25175a851a8918487a384a1a381a371
private theorem box17503_15_gram615_checked : box17503_15_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram613_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram615_run (by decide +kernel)

def box17503_15_gram613 : Tree 11 := .split 6 0x408151a8518384a1a0818031 1 10 (90587810997658) box17503_15_gram614 box17503_15_gram615
private theorem box17503_15_gram613_checked : box17503_15_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram609_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram613_run box17503_15_gram613_left_eq box17503_15_gram613_right_eq box17503_15_gram614_checked box17503_15_gram615_checked

def box17503_15_gram609 : Tree 11 := .split 3 0x53a8a083a381 1 8 (129488755795221) box17503_15_gram610 box17503_15_gram613
private theorem box17503_15_gram609_checked : box17503_15_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram599_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram609_run box17503_15_gram609_left_eq box17503_15_gram609_right_eq box17503_15_gram610_checked box17503_15_gram613_checked

def box17503_15_gram599 : Tree 11 := .split 1 0xa371 8 10 (-78309170554478) box17503_15_gram600 box17503_15_gram609
private theorem box17503_15_gram599_checked : box17503_15_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram591_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram599_run box17503_15_gram599_left_eq box17503_15_gram599_right_eq box17503_15_gram600_checked box17503_15_gram609_checked

def box17503_15_gram591 : Tree 11 := .split 2 0x40314381 1 10 (78309170554478) box17503_15_gram592 box17503_15_gram599
theorem box17503_15_gram591_checked : box17503_15_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram590_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram591_run box17503_15_gram591_left_eq box17503_15_gram591_right_eq box17503_15_gram592_checked box17503_15_gram599_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

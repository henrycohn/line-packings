module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1879_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_14_gram1880_run0 : Option (Grid 11) := box17503_14_gram1880_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1880_run0_eq : (box17503_14_gram1879_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_14_gram1880_run0 := by decide +kernel

private theorem box17503_14_gram1880_run : box17503_14_gram1879_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_14_gram1880_run0 :=
  box17503_14_gram1880_run0_eq

private def box17503_14_gram1880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1880_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1880_left : Option (Grid 11) := box17503_14_gram1880_leftRows.map Grid.ofRows
private theorem box17503_14_gram1880_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1880_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1880_left := by decide +kernel

private def box17503_14_gram1880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1880_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1880_right : Option (Grid 11) := box17503_14_gram1880_rightRows.map Grid.ofRows
private theorem box17503_14_gram1880_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1880_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1880_right := by decide +kernel

private def box17503_14_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1880_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_14_gram1881_run0 : Option (Grid 11) := box17503_14_gram1881_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1881_run0_eq : (box17503_14_gram1880_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_14_gram1881_run0 := by decide +kernel

private theorem box17503_14_gram1881_run : box17503_14_gram1880_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_14_gram1881_run0 :=
  box17503_14_gram1881_run0_eq

private def box17503_14_gram1881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1881_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram1881_left : Option (Grid 11) := box17503_14_gram1881_leftRows.map Grid.ofRows
private theorem box17503_14_gram1881_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1881_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram1881_left := by decide +kernel

private def box17503_14_gram1881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1881_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram1881_right : Option (Grid 11) := box17503_14_gram1881_rightRows.map Grid.ofRows
private theorem box17503_14_gram1881_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1881_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram1881_right := by decide +kernel

private def box17503_14_gram1882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1881_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a0a087a285918340a1938182a075a871a870a8a0879183708387a175a154a1a25151a8918487a384a1a381))).map Grid.toRows)
private def box17503_14_gram1882_run0 : Option (Grid 11) := box17503_14_gram1882_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1882_run0_eq : (box17503_14_gram1881_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a0a087a285918340a1938182a075a871a870a8a0879183708387a175a154a1a25151a8918487a384a1a381)) = box17503_14_gram1882_run0 := by decide +kernel

private def box17503_14_gram1882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1882_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a0a087a285918340a1938182a075a871a870a8a0879183708387a1))).map Grid.toRows)
private def box17503_14_gram1882_run8 : Option (Grid 11) := box17503_14_gram1882_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1882_run8_eq : (box17503_14_gram1882_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a0a087a285918340a1938182a075a871a870a8a0879183708387a1)) = box17503_14_gram1882_run8 := by decide +kernel

private def box17503_14_gram1882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1882_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a0a087a285918340a19381))).map Grid.toRows)
private def box17503_14_gram1882_run16 : Option (Grid 11) := box17503_14_gram1882_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1882_run16_eq : (box17503_14_gram1882_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285904182a0a087a285918340a19381)) = box17503_14_gram1882_run16 := by decide +kernel

private def box17503_14_gram1882_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1882_run16.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram1882_run24 : Option (Grid 11) := box17503_14_gram1882_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1882_run24_eq : (box17503_14_gram1882_run16.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_14_gram1882_run24 := by decide +kernel

private theorem box17503_14_gram1882_run : box17503_14_gram1881_left.bind (run row17503Orientation.signs 30 0xa28582a0a28582a0a28582a0a285904182a0a087a285918340a1938182a075a871a870a8a0879183708387a175a154a1a25151a8918487a384a1a381) = box17503_14_gram1882_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa28582a0a28582a0a28582a0a285904182a0a087a285918340a1938182a075a871a870a8a0879183708387a175a154a1a25151a8918487a384a1a381 box17503_14_gram1882_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a285904182a0a087a285918340a1938182a075a871a870a8a0879183708387a1 box17503_14_gram1882_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a285904182a0a087a285918340a19381 box17503_14_gram1882_run16_eq (box17503_14_gram1882_run24_eq)))

private def box17503_14_gram1882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1882_run24 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1882_left : Option (Grid 11) := box17503_14_gram1882_leftRows.map Grid.ofRows
private theorem box17503_14_gram1882_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1882_run24 0 0 1 8 (164730420639040) false = box17503_14_gram1882_left := by decide +kernel

private def box17503_14_gram1882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1882_run24 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1882_right : Option (Grid 11) := box17503_14_gram1882_rightRows.map Grid.ofRows
private theorem box17503_14_gram1882_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1882_run24 0 0 1 8 (164730420639040) true = box17503_14_gram1882_right := by decide +kernel

private def box17503_14_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1882_left.bind (run row17503Orientation.signs 8 0x9084905295a192a1a9814081a92184a021a0958051a850a8a0879276a2857285918490849183708387a184a140a197819381a081803182a0))).map Grid.toRows)
private def box17503_14_gram1883_run0 : Option (Grid 11) := box17503_14_gram1883_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1883_run0_eq : (box17503_14_gram1882_left.bind (run row17503Orientation.signs 8 0x9084905295a192a1a9814081a92184a021a0958051a850a8a0879276a2857285918490849183708387a184a140a197819381a081803182a0)) = box17503_14_gram1883_run0 := by decide +kernel

private def box17503_14_gram1883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1883_run0.bind (run row17503Orientation.signs 8 0x9084905295a192a1a9814081a92184a021a0958051a850a8a0879276a28572859184908491837083))).map Grid.toRows)
private def box17503_14_gram1883_run8 : Option (Grid 11) := box17503_14_gram1883_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1883_run8_eq : (box17503_14_gram1883_run0.bind (run row17503Orientation.signs 8 0x9084905295a192a1a9814081a92184a021a0958051a850a8a0879276a28572859184908491837083)) = box17503_14_gram1883_run8 := by decide +kernel

private def box17503_14_gram1883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1883_run8.bind (run row17503Orientation.signs 8 0x9084905295a192a1a9814081a92184a021a0958051a850a8))).map Grid.toRows)
private def box17503_14_gram1883_run16 : Option (Grid 11) := box17503_14_gram1883_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1883_run16_eq : (box17503_14_gram1883_run8.bind (run row17503Orientation.signs 8 0x9084905295a192a1a9814081a92184a021a0958051a850a8)) = box17503_14_gram1883_run16 := by decide +kernel

private def box17503_14_gram1883_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1883_run16.bind (run row17503Orientation.signs 4 0x9084905295a192a1))).map Grid.toRows)
private def box17503_14_gram1883_run24 : Option (Grid 11) := box17503_14_gram1883_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1883_run24_eq : (box17503_14_gram1883_run16.bind (run row17503Orientation.signs 4 0x9084905295a192a1)) = box17503_14_gram1883_run24 := by decide +kernel

private theorem box17503_14_gram1883_run : box17503_14_gram1882_left.bind (run row17503Orientation.signs 28 0x9084905295a192a1a9814081a92184a021a0958051a850a8a0879276a2857285918490849183708387a184a140a197819381a081803182a0) = box17503_14_gram1883_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9084905295a192a1a9814081a92184a021a0958051a850a8a0879276a2857285918490849183708387a184a140a197819381a081803182a0 box17503_14_gram1883_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9084905295a192a1a9814081a92184a021a0958051a850a8a0879276a28572859184908491837083 box17503_14_gram1883_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9084905295a192a1a9814081a92184a021a0958051a850a8 box17503_14_gram1883_run16_eq (box17503_14_gram1883_run24_eq)))

def box17503_14_gram1883 : Tree 11 := .close 28 0x9084905295a192a1a9814081a92184a021a0958051a850a8a0879276a2857285918490849183708387a184a140a197819381a081803182a0
private theorem box17503_14_gram1883_checked : box17503_14_gram1883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1882_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1883_run (by decide +kernel)

private def box17503_14_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1882_right.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a0324021a94298a0879276a285928572859183954375a154a142a1a981978193814381408184a082a021a053a871a851a89184918384a1a3819381a081408142518031))).map Grid.toRows)
private def box17503_14_gram1884_run0 : Option (Grid 11) := box17503_14_gram1884_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1884_run0_eq : (box17503_14_gram1882_right.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a0324021a94298a0879276a285928572859183954375a154a142a1a981978193814381408184a082a021a053a871a851a89184918384a1a3819381a081408142518031)) = box17503_14_gram1884_run0 := by decide +kernel

private def box17503_14_gram1884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1884_run0.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a0324021a94298a0879276a285928572859183954375a154a142a1a981978193814381408184a082a021a053a871a851a89184))).map Grid.toRows)
private def box17503_14_gram1884_run8 : Option (Grid 11) := box17503_14_gram1884_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1884_run8_eq : (box17503_14_gram1884_run0.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a0324021a94298a0879276a285928572859183954375a154a142a1a981978193814381408184a082a021a053a871a851a89184)) = box17503_14_gram1884_run8 := by decide +kernel

private def box17503_14_gram1884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1884_run8.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a0324021a94298a0879276a285928572859183954375a154a142a1a981978193814381))).map Grid.toRows)
private def box17503_14_gram1884_run16 : Option (Grid 11) := box17503_14_gram1884_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1884_run16_eq : (box17503_14_gram1884_run8.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a0324021a94298a0879276a285928572859183954375a154a142a1a981978193814381)) = box17503_14_gram1884_run16 := by decide +kernel

private def box17503_14_gram1884_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1884_run16.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a0324021a94298a0879276a285928572859183))).map Grid.toRows)
private def box17503_14_gram1884_run24 : Option (Grid 11) := box17503_14_gram1884_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1884_run24_eq : (box17503_14_gram1884_run16.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a0324021a94298a0879276a285928572859183)) = box17503_14_gram1884_run24 := by decide +kernel

private def box17503_14_gram1884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1884_run24.bind (run row17503Orientation.signs 7 0x934242a19381438184a021a03240))).map Grid.toRows)
private def box17503_14_gram1884_run32 : Option (Grid 11) := box17503_14_gram1884_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1884_run32_eq : (box17503_14_gram1884_run24.bind (run row17503Orientation.signs 7 0x934242a19381438184a021a03240)) = box17503_14_gram1884_run32 := by decide +kernel

private theorem box17503_14_gram1884_run : box17503_14_gram1882_right.bind (run row17503Orientation.signs 39 0x934242a19381438184a021a0324021a94298a0879276a285928572859183954375a154a142a1a981978193814381408184a082a021a053a871a851a89184918384a1a3819381a081408142518031) = box17503_14_gram1884_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x934242a19381438184a021a0324021a94298a0879276a285928572859183954375a154a142a1a981978193814381408184a082a021a053a871a851a89184918384a1a3819381a081408142518031 box17503_14_gram1884_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x934242a19381438184a021a0324021a94298a0879276a285928572859183954375a154a142a1a981978193814381408184a082a021a053a871a851a89184 box17503_14_gram1884_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x934242a19381438184a021a0324021a94298a0879276a285928572859183954375a154a142a1a981978193814381 box17503_14_gram1884_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x934242a19381438184a021a0324021a94298a0879276a285928572859183 box17503_14_gram1884_run24_eq (box17503_14_gram1884_run32_eq))))

def box17503_14_gram1884 : Tree 11 := .close 39 0x934242a19381438184a021a0324021a94298a0879276a285928572859183954375a154a142a1a981978193814381408184a082a021a053a871a851a89184918384a1a3819381a081408142518031
private theorem box17503_14_gram1884_checked : box17503_14_gram1884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1882_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1884_run (by decide +kernel)

def box17503_14_gram1882 : Tree 11 := .split 30 0xa28582a0a28582a0a28582a0a285904182a0a087a285918340a1938182a075a871a870a8a0879183708387a175a154a1a25151a8918487a384a1a381 1 8 (164730420639040) box17503_14_gram1883 box17503_14_gram1884
private theorem box17503_14_gram1882_checked : box17503_14_gram1882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1881_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1882_run box17503_14_gram1882_left_eq box17503_14_gram1882_right_eq box17503_14_gram1883_checked box17503_14_gram1884_checked

private def box17503_14_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1881_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285745182a071a8a087708387a175a154a1a251904153a851a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1885_run0 : Option (Grid 11) := box17503_14_gram1885_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1885_run0_eq : (box17503_14_gram1881_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285745182a071a8a087708387a175a154a1a251904153a851a8918487a384a140a1a381a081)) = box17503_14_gram1885_run0 := by decide +kernel

private def box17503_14_gram1885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1885_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285745182a071a8a087708387a175a154a1a2519041))).map Grid.toRows)
private def box17503_14_gram1885_run8 : Option (Grid 11) := box17503_14_gram1885_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1885_run8_eq : (box17503_14_gram1885_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285745182a071a8a087708387a175a154a1a2519041)) = box17503_14_gram1885_run8 := by decide +kernel

private def box17503_14_gram1885_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1885_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285745182a0))).map Grid.toRows)
private def box17503_14_gram1885_run16 : Option (Grid 11) := box17503_14_gram1885_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1885_run16_eq : (box17503_14_gram1885_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285745182a0)) = box17503_14_gram1885_run16 := by decide +kernel

private def box17503_14_gram1885_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1885_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28591839381))).map Grid.toRows)
private def box17503_14_gram1885_run24 : Option (Grid 11) := box17503_14_gram1885_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1885_run24_eq : (box17503_14_gram1885_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28591839381)) = box17503_14_gram1885_run24 := by decide +kernel

private def box17503_14_gram1885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1885_run24.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram1885_run32 : Option (Grid 11) := box17503_14_gram1885_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1885_run32_eq : (box17503_14_gram1885_run24.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_14_gram1885_run32 := by decide +kernel

private theorem box17503_14_gram1885_run : box17503_14_gram1881_right.bind (run row17503Orientation.signs 37 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285745182a071a8a087708387a175a154a1a251904153a851a8918487a384a140a1a381a081) = box17503_14_gram1885_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285745182a071a8a087708387a175a154a1a251904153a851a8918487a384a140a1a381a081 box17503_14_gram1885_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285745182a071a8a087708387a175a154a1a2519041 box17503_14_gram1885_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285745182a0 box17503_14_gram1885_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28591839381 box17503_14_gram1885_run24_eq (box17503_14_gram1885_run32_eq))))

private def box17503_14_gram1885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1885_run32 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1885_left : Option (Grid 11) := box17503_14_gram1885_leftRows.map Grid.ofRows
private theorem box17503_14_gram1885_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1885_run32 0 0 1 8 (164730420639040) false = box17503_14_gram1885_left := by decide +kernel

private def box17503_14_gram1885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1885_run32 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1885_right : Option (Grid 11) := box17503_14_gram1885_rightRows.map Grid.ofRows
private theorem box17503_14_gram1885_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1885_run32 0 0 1 8 (164730420639040) true = box17503_14_gram1885_right := by decide +kernel

private def box17503_14_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1885_left.bind (run row17503Orientation.signs 8 0x905295a1a921952121a0958051a850a8a087927672859184908487a184a140a19781a081))).map Grid.toRows)
private def box17503_14_gram1886_run0 : Option (Grid 11) := box17503_14_gram1886_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1886_run0_eq : (box17503_14_gram1885_left.bind (run row17503Orientation.signs 8 0x905295a1a921952121a0958051a850a8a087927672859184908487a184a140a19781a081)) = box17503_14_gram1886_run0 := by decide +kernel

private def box17503_14_gram1886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1886_run0.bind (run row17503Orientation.signs 8 0x905295a1a921952121a0958051a850a8a0879276))).map Grid.toRows)
private def box17503_14_gram1886_run8 : Option (Grid 11) := box17503_14_gram1886_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1886_run8_eq : (box17503_14_gram1886_run0.bind (run row17503Orientation.signs 8 0x905295a1a921952121a0958051a850a8a0879276)) = box17503_14_gram1886_run8 := by decide +kernel

private def box17503_14_gram1886_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1886_run8.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_14_gram1886_run16 : Option (Grid 11) := box17503_14_gram1886_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1886_run16_eq : (box17503_14_gram1886_run8.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_14_gram1886_run16 := by decide +kernel

private theorem box17503_14_gram1886_run : box17503_14_gram1885_left.bind (run row17503Orientation.signs 18 0x905295a1a921952121a0958051a850a8a087927672859184908487a184a140a19781a081) = box17503_14_gram1886_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905295a1a921952121a0958051a850a8a087927672859184908487a184a140a19781a081 box17503_14_gram1886_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a1a921952121a0958051a850a8a0879276 box17503_14_gram1886_run8_eq (box17503_14_gram1886_run16_eq))

def box17503_14_gram1886 : Tree 11 := .close 18 0x905295a1a921952121a0958051a850a8a087927672859184908487a184a140a19781a081
private theorem box17503_14_gram1886_checked : box17503_14_gram1886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1885_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1886_run (by decide +kernel)

private def box17503_14_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1885_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4924375a174a192a193814381a941a92184a082a042a032a021a0a38051a8a08742969276a285728532859184918384a140a197819381a081803182a0))).map Grid.toRows)
private def box17503_14_gram1887_run0 : Option (Grid 11) := box17503_14_gram1887_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1887_run0_eq : (box17503_14_gram1885_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4924375a174a192a193814381a941a92184a082a042a032a021a0a38051a8a08742969276a285728532859184918384a140a197819381a081803182a0)) = box17503_14_gram1887_run0 := by decide +kernel

private def box17503_14_gram1887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1887_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4924375a174a192a193814381a941a92184a082a042a032a021a0a38051a8a08742969276a285728532859184))).map Grid.toRows)
private def box17503_14_gram1887_run8 : Option (Grid 11) := box17503_14_gram1887_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1887_run8_eq : (box17503_14_gram1887_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4924375a174a192a193814381a941a92184a082a042a032a021a0a38051a8a08742969276a285728532859184)) = box17503_14_gram1887_run8 := by decide +kernel

private def box17503_14_gram1887_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1887_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4924375a174a192a193814381a941a92184a082a042a032a021a0a380))).map Grid.toRows)
private def box17503_14_gram1887_run16 : Option (Grid 11) := box17503_14_gram1887_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1887_run16_eq : (box17503_14_gram1887_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4924375a174a192a193814381a941a92184a082a042a032a021a0a380)) = box17503_14_gram1887_run16 := by decide +kernel

private def box17503_14_gram1887_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1887_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4924375a174a192a193814381))).map Grid.toRows)
private def box17503_14_gram1887_run24 : Option (Grid 11) := box17503_14_gram1887_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1887_run24_eq : (box17503_14_gram1887_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4924375a174a192a193814381)) = box17503_14_gram1887_run24 := by decide +kernel

private def box17503_14_gram1887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1887_run24.bind (run row17503Orientation.signs 6 0x21a7219772969276a2857285))).map Grid.toRows)
private def box17503_14_gram1887_run32 : Option (Grid 11) := box17503_14_gram1887_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1887_run32_eq : (box17503_14_gram1887_run24.bind (run row17503Orientation.signs 6 0x21a7219772969276a2857285)) = box17503_14_gram1887_run32 := by decide +kernel

private theorem box17503_14_gram1887_run : box17503_14_gram1885_right.bind (run row17503Orientation.signs 38 0x21a7219772969276a285728597a491a4924375a174a192a193814381a941a92184a082a042a032a021a0a38051a8a08742969276a285728532859184918384a140a197819381a081803182a0) = box17503_14_gram1887_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x21a7219772969276a285728597a491a4924375a174a192a193814381a941a92184a082a042a032a021a0a38051a8a08742969276a285728532859184918384a140a197819381a081803182a0 box17503_14_gram1887_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x21a7219772969276a285728597a491a4924375a174a192a193814381a941a92184a082a042a032a021a0a38051a8a08742969276a285728532859184 box17503_14_gram1887_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x21a7219772969276a285728597a491a4924375a174a192a193814381a941a92184a082a042a032a021a0a380 box17503_14_gram1887_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7219772969276a285728597a491a4924375a174a192a193814381 box17503_14_gram1887_run24_eq (box17503_14_gram1887_run32_eq))))

def box17503_14_gram1887 : Tree 11 := .close 38 0x21a7219772969276a285728597a491a4924375a174a192a193814381a941a92184a082a042a032a021a0a38051a8a08742969276a285728532859184918384a140a197819381a081803182a0
private theorem box17503_14_gram1887_checked : box17503_14_gram1887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1885_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1887_run (by decide +kernel)

def box17503_14_gram1885 : Tree 11 := .split 37 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285745182a071a8a087708387a175a154a1a251904153a851a8918487a384a140a1a381a081 1 8 (164730420639040) box17503_14_gram1886 box17503_14_gram1887
private theorem box17503_14_gram1885_checked : box17503_14_gram1885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1881_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1885_run box17503_14_gram1885_left_eq box17503_14_gram1885_right_eq box17503_14_gram1886_checked box17503_14_gram1887_checked

def box17503_14_gram1881 : Tree 11 := .split 1 0xa081 8 10 (-40397740279893) box17503_14_gram1882 box17503_14_gram1885
private theorem box17503_14_gram1881_checked : box17503_14_gram1881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1880_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1881_run box17503_14_gram1881_left_eq box17503_14_gram1881_right_eq box17503_14_gram1882_checked box17503_14_gram1885_checked

private def box17503_14_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1880_right.bind (run row17503Orientation.signs 3 0x51a440a1a371))).map Grid.toRows)
private def box17503_14_gram1888_run0 : Option (Grid 11) := box17503_14_gram1888_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1888_run0_eq : (box17503_14_gram1880_right.bind (run row17503Orientation.signs 3 0x51a440a1a371)) = box17503_14_gram1888_run0 := by decide +kernel

private theorem box17503_14_gram1888_run : box17503_14_gram1880_right.bind (run row17503Orientation.signs 3 0x51a440a1a371) = box17503_14_gram1888_run0 :=
  box17503_14_gram1888_run0_eq

private def box17503_14_gram1888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1888_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram1888_left : Option (Grid 11) := box17503_14_gram1888_leftRows.map Grid.ofRows
private theorem box17503_14_gram1888_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1888_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram1888_left := by decide +kernel

private def box17503_14_gram1888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1888_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram1888_right : Option (Grid 11) := box17503_14_gram1888_rightRows.map Grid.ofRows
private theorem box17503_14_gram1888_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1888_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram1888_right := by decide +kernel

private def box17503_14_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1888_left.bind (run row17503Orientation.signs 8 0x904187a575a14081a25175a851a8918487a384a1a381))).map Grid.toRows)
private def box17503_14_gram1889_run0 : Option (Grid 11) := box17503_14_gram1889_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1889_run0_eq : (box17503_14_gram1888_left.bind (run row17503Orientation.signs 8 0x904187a575a14081a25175a851a8918487a384a1a381)) = box17503_14_gram1889_run0 := by decide +kernel

private def box17503_14_gram1889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1889_run0.bind (run row17503Orientation.signs 3 0x904187a575a1))).map Grid.toRows)
private def box17503_14_gram1889_run8 : Option (Grid 11) := box17503_14_gram1889_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1889_run8_eq : (box17503_14_gram1889_run0.bind (run row17503Orientation.signs 3 0x904187a575a1)) = box17503_14_gram1889_run8 := by decide +kernel

private theorem box17503_14_gram1889_run : box17503_14_gram1888_left.bind (run row17503Orientation.signs 11 0x904187a575a14081a25175a851a8918487a384a1a381) = box17503_14_gram1889_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x904187a575a14081a25175a851a8918487a384a1a381 box17503_14_gram1889_run0_eq (box17503_14_gram1889_run8_eq)

private def box17503_14_gram1889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1889_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1889_left : Option (Grid 11) := box17503_14_gram1889_leftRows.map Grid.ofRows
private theorem box17503_14_gram1889_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1889_run8 0 0 1 8 (164730420639040) false = box17503_14_gram1889_left := by decide +kernel

private def box17503_14_gram1889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1889_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1889_right : Option (Grid 11) := box17503_14_gram1889_rightRows.map Grid.ofRows
private theorem box17503_14_gram1889_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1889_run8 0 0 1 8 (164730420639040) true = box17503_14_gram1889_right := by decide +kernel

private def box17503_14_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1889_left.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a285918491839381408184a082a0a2859184918375a154a19381408184a082a075a853a851a870a8918487a184a1a381a08140818031))).map Grid.toRows)
private def box17503_14_gram1890_run0 : Option (Grid 11) := box17503_14_gram1890_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1890_run0_eq : (box17503_14_gram1889_left.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a285918491839381408184a082a0a2859184918375a154a19381408184a082a075a853a851a870a8918487a184a1a381a08140818031)) = box17503_14_gram1890_run0 := by decide +kernel

private def box17503_14_gram1890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1890_run0.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a285918491839381408184a082a0a2859184918375a154a19381408184a082a075a853a851a8))).map Grid.toRows)
private def box17503_14_gram1890_run8 : Option (Grid 11) := box17503_14_gram1890_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1890_run8_eq : (box17503_14_gram1890_run0.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a285918491839381408184a082a0a2859184918375a154a19381408184a082a075a853a851a8)) = box17503_14_gram1890_run8 := by decide +kernel

private def box17503_14_gram1890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1890_run8.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a285918491839381408184a082a0a2859184918375a1))).map Grid.toRows)
private def box17503_14_gram1890_run16 : Option (Grid 11) := box17503_14_gram1890_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1890_run16_eq : (box17503_14_gram1890_run8.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a285918491839381408184a082a0a2859184918375a1)) = box17503_14_gram1890_run16 := by decide +kernel

private def box17503_14_gram1890_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1890_run16.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a28591849183))).map Grid.toRows)
private def box17503_14_gram1890_run24 : Option (Grid 11) := box17503_14_gram1890_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1890_run24_eq : (box17503_14_gram1890_run16.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a28591849183)) = box17503_14_gram1890_run24 := by decide +kernel

private def box17503_14_gram1890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1890_run24.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a28592857285908491839543))).map Grid.toRows)
private def box17503_14_gram1890_run32 : Option (Grid 11) := box17503_14_gram1890_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1890_run32_eq : (box17503_14_gram1890_run24.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a28592857285908491839543)) = box17503_14_gram1890_run32 := by decide +kernel

private def box17503_14_gram1890_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1890_run32.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a0))).map Grid.toRows)
private def box17503_14_gram1890_run40 : Option (Grid 11) := box17503_14_gram1890_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1890_run40_eq : (box17503_14_gram1890_run32.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a0)) = box17503_14_gram1890_run40 := by decide +kernel

private def box17503_14_gram1890_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1890_run40.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a940))).map Grid.toRows)
private def box17503_14_gram1890_run48 : Option (Grid 11) := box17503_14_gram1890_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1890_run48_eq : (box17503_14_gram1890_run40.bind (run row17503Orientation.signs 8 0x8094906292a1408121a08490a980a940)) = box17503_14_gram1890_run48 := by decide +kernel

private theorem box17503_14_gram1890_run : box17503_14_gram1889_left.bind (run row17503Orientation.signs 56 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a285918491839381408184a082a0a2859184918375a154a19381408184a082a075a853a851a870a8918487a184a1a381a08140818031) = box17503_14_gram1890_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a285918491839381408184a082a0a2859184918375a154a19381408184a082a075a853a851a870a8918487a184a1a381a08140818031 box17503_14_gram1890_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a285918491839381408184a082a0a2859184918375a154a19381408184a082a075a853a851a8 box17503_14_gram1890_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a285918491839381408184a082a0a2859184918375a1 box17503_14_gram1890_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a28591849183 box17503_14_gram1890_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a28592857285908491839543 box17503_14_gram1890_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a0 box17503_14_gram1890_run40_eq (box17503_14_gram1890_run48_eq))))))

def box17503_14_gram1890 : Tree 11 := .close 56 0x8094906292a1408121a08490a980a94092769076a28560729762a981978182a072969276a2859285728590849183954397819381438184a082a0a285918491839381408184a082a0a2859184918375a154a19381408184a082a075a853a851a870a8918487a184a1a381a08140818031
private theorem box17503_14_gram1890_checked : box17503_14_gram1890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1889_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1890_run (by decide +kernel)

private def box17503_14_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1889_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a09184918384a19381a0818031))).map Grid.toRows)
private def box17503_14_gram1891_run0 : Option (Grid 11) := box17503_14_gram1891_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1891_run0_eq : (box17503_14_gram1889_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a09184918384a19381a0818031)) = box17503_14_gram1891_run0 := by decide +kernel

private def box17503_14_gram1891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1891_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183))).map Grid.toRows)
private def box17503_14_gram1891_run8 : Option (Grid 11) := box17503_14_gram1891_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1891_run8_eq : (box17503_14_gram1891_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183)) = box17503_14_gram1891_run8 := by decide +kernel

private def box17503_14_gram1891_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1891_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a2859183))).map Grid.toRows)
private def box17503_14_gram1891_run16 : Option (Grid 11) := box17503_14_gram1891_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1891_run16_eq : (box17503_14_gram1891_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a2859183)) = box17503_14_gram1891_run16 := by decide +kernel

private theorem box17503_14_gram1891_run : box17503_14_gram1889_right.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a09184918384a19381a0818031) = box17503_14_gram1891_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a09184918384a19381a0818031 box17503_14_gram1891_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183 box17503_14_gram1891_run8_eq (box17503_14_gram1891_run16_eq))

private def box17503_14_gram1891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1891_run16 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1891_left : Option (Grid 11) := box17503_14_gram1891_leftRows.map Grid.ofRows
private theorem box17503_14_gram1891_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1891_run16 0 0 1 10 (120531725100087) false = box17503_14_gram1891_left := by decide +kernel

private def box17503_14_gram1891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1891_run16 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1891_right : Option (Grid 11) := box17503_14_gram1891_rightRows.map Grid.ofRows
private theorem box17503_14_gram1891_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1891_run16 0 0 1 10 (120531725100087) true = box17503_14_gram1891_right := by decide +kernel

private def box17503_14_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1891_left.bind (run row17503Orientation.signs 8 0x97627251972121a772969276a2859285954375a154a1978193814381725182a021a053a851a8a285918487a175a184a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1892_run0 : Option (Grid 11) := box17503_14_gram1892_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1892_run0_eq : (box17503_14_gram1891_left.bind (run row17503Orientation.signs 8 0x97627251972121a772969276a2859285954375a154a1978193814381725182a021a053a851a8a285918487a175a184a1a381a08182a0)) = box17503_14_gram1892_run0 := by decide +kernel

private def box17503_14_gram1892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1892_run0.bind (run row17503Orientation.signs 8 0x97627251972121a772969276a2859285954375a154a1978193814381725182a021a053a851a8))).map Grid.toRows)
private def box17503_14_gram1892_run8 : Option (Grid 11) := box17503_14_gram1892_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1892_run8_eq : (box17503_14_gram1892_run0.bind (run row17503Orientation.signs 8 0x97627251972121a772969276a2859285954375a154a1978193814381725182a021a053a851a8)) = box17503_14_gram1892_run8 := by decide +kernel

private def box17503_14_gram1892_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1892_run8.bind (run row17503Orientation.signs 8 0x97627251972121a772969276a2859285954375a154a1))).map Grid.toRows)
private def box17503_14_gram1892_run16 : Option (Grid 11) := box17503_14_gram1892_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1892_run16_eq : (box17503_14_gram1892_run8.bind (run row17503Orientation.signs 8 0x97627251972121a772969276a2859285954375a154a1)) = box17503_14_gram1892_run16 := by decide +kernel

private def box17503_14_gram1892_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1892_run16.bind (run row17503Orientation.signs 3 0x976272519721))).map Grid.toRows)
private def box17503_14_gram1892_run24 : Option (Grid 11) := box17503_14_gram1892_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1892_run24_eq : (box17503_14_gram1892_run16.bind (run row17503Orientation.signs 3 0x976272519721)) = box17503_14_gram1892_run24 := by decide +kernel

private theorem box17503_14_gram1892_run : box17503_14_gram1891_left.bind (run row17503Orientation.signs 27 0x97627251972121a772969276a2859285954375a154a1978193814381725182a021a053a851a8a285918487a175a184a1a381a08182a0) = box17503_14_gram1892_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x97627251972121a772969276a2859285954375a154a1978193814381725182a021a053a851a8a285918487a175a184a1a381a08182a0 box17503_14_gram1892_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x97627251972121a772969276a2859285954375a154a1978193814381725182a021a053a851a8 box17503_14_gram1892_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x97627251972121a772969276a2859285954375a154a1 box17503_14_gram1892_run16_eq (box17503_14_gram1892_run24_eq)))

def box17503_14_gram1892 : Tree 11 := .close 27 0x97627251972121a772969276a2859285954375a154a1978193814381725182a021a053a851a8a285918487a175a184a1a381a08182a0
private theorem box17503_14_gram1892_checked : box17503_14_gram1892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1891_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1892_run (by decide +kernel)

private def box17503_14_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1891_right.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a04121a0a980a9404098a28591839543905282a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1893_run0 : Option (Grid 11) := box17503_14_gram1893_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1893_run0_eq : (box17503_14_gram1891_right.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a04121a0a980a9404098a28591839543905282a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0)) = box17503_14_gram1893_run0 := by decide +kernel

private def box17503_14_gram1893_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1893_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a04121a0a980a9404098a28591839543905282a093a8a2859285954354a1a9819381438182a053a851a850a8))).map Grid.toRows)
private def box17503_14_gram1893_run8 : Option (Grid 11) := box17503_14_gram1893_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1893_run8_eq : (box17503_14_gram1893_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a04121a0a980a9404098a28591839543905282a093a8a2859285954354a1a9819381438182a053a851a850a8)) = box17503_14_gram1893_run8 := by decide +kernel

private def box17503_14_gram1893_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1893_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a04121a0a980a9404098a28591839543905282a093a8a28592859543))).map Grid.toRows)
private def box17503_14_gram1893_run16 : Option (Grid 11) := box17503_14_gram1893_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1893_run16_eq : (box17503_14_gram1893_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a04121a0a980a9404098a28591839543905282a093a8a28592859543)) = box17503_14_gram1893_run16 := by decide +kernel

private def box17503_14_gram1893_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1893_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a04121a0a980a9404098a285))).map Grid.toRows)
private def box17503_14_gram1893_run24 : Option (Grid 11) := box17503_14_gram1893_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1893_run24_eq : (box17503_14_gram1893_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a140a1a04121a0a980a9404098a285)) = box17503_14_gram1893_run24 := by decide +kernel

private def box17503_14_gram1893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1893_run24.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_14_gram1893_run32 : Option (Grid 11) := box17503_14_gram1893_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1893_run32_eq : (box17503_14_gram1893_run24.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_14_gram1893_run32 := by decide +kernel

private theorem box17503_14_gram1893_run : box17503_14_gram1891_right.bind (run row17503Orientation.signs 35 0x809490a2905292a140a1a04121a0a980a9404098a28591839543905282a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0) = box17503_14_gram1893_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x809490a2905292a140a1a04121a0a980a9404098a28591839543905282a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0 box17503_14_gram1893_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x809490a2905292a140a1a04121a0a980a9404098a28591839543905282a093a8a2859285954354a1a9819381438182a053a851a850a8 box17503_14_gram1893_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a140a1a04121a0a980a9404098a28591839543905282a093a8a28592859543 box17503_14_gram1893_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a140a1a04121a0a980a9404098a285 box17503_14_gram1893_run24_eq (box17503_14_gram1893_run32_eq))))

def box17503_14_gram1893 : Tree 11 := .close 35 0x809490a2905292a140a1a04121a0a980a9404098a28591839543905282a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0
private theorem box17503_14_gram1893_checked : box17503_14_gram1893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1891_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1893_run (by decide +kernel)

def box17503_14_gram1891 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a09184918384a19381a0818031 1 10 (120531725100087) box17503_14_gram1892 box17503_14_gram1893
private theorem box17503_14_gram1891_checked : box17503_14_gram1891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1889_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1891_run box17503_14_gram1891_left_eq box17503_14_gram1891_right_eq box17503_14_gram1892_checked box17503_14_gram1893_checked

def box17503_14_gram1889 : Tree 11 := .split 11 0x904187a575a14081a25175a851a8918487a384a1a381 1 8 (164730420639040) box17503_14_gram1890 box17503_14_gram1891
private theorem box17503_14_gram1889_checked : box17503_14_gram1889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1888_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1889_run box17503_14_gram1889_left_eq box17503_14_gram1889_right_eq box17503_14_gram1890_checked box17503_14_gram1891_checked

private def box17503_14_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1888_right.bind (run row17503Orientation.signs 8 0xa08787a1745187a575a154a1904195a851a8918484a1))).map Grid.toRows)
private def box17503_14_gram1894_run0 : Option (Grid 11) := box17503_14_gram1894_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1894_run0_eq : (box17503_14_gram1888_right.bind (run row17503Orientation.signs 8 0xa08787a1745187a575a154a1904195a851a8918484a1)) = box17503_14_gram1894_run0 := by decide +kernel

private def box17503_14_gram1894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1894_run0.bind (run row17503Orientation.signs 3 0xa08787a17451))).map Grid.toRows)
private def box17503_14_gram1894_run8 : Option (Grid 11) := box17503_14_gram1894_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1894_run8_eq : (box17503_14_gram1894_run0.bind (run row17503Orientation.signs 3 0xa08787a17451)) = box17503_14_gram1894_run8 := by decide +kernel

private theorem box17503_14_gram1894_run : box17503_14_gram1888_right.bind (run row17503Orientation.signs 11 0xa08787a1745187a575a154a1904195a851a8918484a1) = box17503_14_gram1894_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa08787a1745187a575a154a1904195a851a8918484a1 box17503_14_gram1894_run0_eq (box17503_14_gram1894_run8_eq)

private def box17503_14_gram1894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1894_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1894_left : Option (Grid 11) := box17503_14_gram1894_leftRows.map Grid.ofRows
private theorem box17503_14_gram1894_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1894_run8 0 0 1 8 (164730420639040) false = box17503_14_gram1894_left := by decide +kernel

private def box17503_14_gram1894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1894_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1894_right : Option (Grid 11) := box17503_14_gram1894_rightRows.map Grid.ofRows
private theorem box17503_14_gram1894_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1894_run8 0 0 1 8 (164730420639040) true = box17503_14_gram1894_right := by decide +kernel

private def box17503_14_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1894_left.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184918375a174a154a193814081a25184a0215053a871a851a850a8a08791849183708387a184a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1895_run0 : Option (Grid 11) := box17503_14_gram1895_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1895_run0_eq : (box17503_14_gram1894_left.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184918375a174a154a193814081a25184a0215053a871a851a850a8a08791849183708387a184a140a1a3819381a0818031)) = box17503_14_gram1895_run0 := by decide +kernel

private def box17503_14_gram1895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1895_run0.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184918375a174a154a193814081a25184a0215053a871a851a850a8a08791849183))).map Grid.toRows)
private def box17503_14_gram1895_run8 : Option (Grid 11) := box17503_14_gram1895_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1895_run8_eq : (box17503_14_gram1895_run0.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184918375a174a154a193814081a25184a0215053a871a851a850a8a08791849183)) = box17503_14_gram1895_run8 := by decide +kernel

private def box17503_14_gram1895_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1895_run8.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184918375a174a154a193814081a25184a0))).map Grid.toRows)
private def box17503_14_gram1895_run16 : Option (Grid 11) := box17503_14_gram1895_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1895_run16_eq : (box17503_14_gram1895_run8.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184918375a174a154a193814081a25184a0)) = box17503_14_gram1895_run16 := by decide +kernel

private def box17503_14_gram1895_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1895_run16.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184))).map Grid.toRows)
private def box17503_14_gram1895_run24 : Option (Grid 11) := box17503_14_gram1895_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1895_run24_eq : (box17503_14_gram1895_run16.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184)) = box17503_14_gram1895_run24 := by decide +kernel

private def box17503_14_gram1895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1895_run24.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a285928572853285918491839543))).map Grid.toRows)
private def box17503_14_gram1895_run32 : Option (Grid 11) := box17503_14_gram1895_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1895_run32_eq : (box17503_14_gram1895_run24.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a285928572853285918491839543)) = box17503_14_gram1895_run32 := by decide +kernel

private def box17503_14_gram1895_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1895_run32.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a442939243905297819381923184a082a042a0324021304298))).map Grid.toRows)
private def box17503_14_gram1895_run40 : Option (Grid 11) := box17503_14_gram1895_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1895_run40_eq : (box17503_14_gram1895_run32.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a442939243905297819381923184a082a042a0324021304298)) = box17503_14_gram1895_run40 := by decide +kernel

private def box17503_14_gram1895_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1895_run40.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a44293924390529781))).map Grid.toRows)
private def box17503_14_gram1895_run48 : Option (Grid 11) := box17503_14_gram1895_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1895_run48_eq : (box17503_14_gram1895_run40.bind (run row17503Orientation.signs 8 0x4210409842a77296a285728521a44293924390529781)) = box17503_14_gram1895_run48 := by decide +kernel

private def box17503_14_gram1895_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1895_run48.bind (run row17503Orientation.signs 3 0x4210409842a7))).map Grid.toRows)
private def box17503_14_gram1895_run56 : Option (Grid 11) := box17503_14_gram1895_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1895_run56_eq : (box17503_14_gram1895_run48.bind (run row17503Orientation.signs 3 0x4210409842a7)) = box17503_14_gram1895_run56 := by decide +kernel

private theorem box17503_14_gram1895_run : box17503_14_gram1894_left.bind (run row17503Orientation.signs 59 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184918375a174a154a193814081a25184a0215053a871a851a850a8a08791849183708387a184a140a1a3819381a0818031) = box17503_14_gram1895_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184918375a174a154a193814081a25184a0215053a871a851a850a8a08791849183708387a184a140a1a3819381a0818031 box17503_14_gram1895_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184918375a174a154a193814081a25184a0215053a871a851a850a8a08791849183 box17503_14_gram1895_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184918375a174a154a193814081a25184a0 box17503_14_gram1895_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184 box17503_14_gram1895_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a285928572853285918491839543 box17503_14_gram1895_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x4210409842a77296a285728521a442939243905297819381923184a082a042a0324021304298 box17503_14_gram1895_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x4210409842a77296a285728521a44293924390529781 box17503_14_gram1895_run48_eq (box17503_14_gram1895_run56_eq)))))))

def box17503_14_gram1895 : Tree 11 := .close 59 0x4210409842a77296a285728521a442939243905297819381923184a082a042a03240213042989276a2859285728532859184918395439781938143814081425184a082a09184918375a174a154a193814081a25184a0215053a871a851a850a8a08791849183708387a184a140a1a3819381a0818031
private theorem box17503_14_gram1895_checked : box17503_14_gram1895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1894_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1895_run (by decide +kernel)

private def box17503_14_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1894_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183938151a870a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1896_run0 : Option (Grid 11) := box17503_14_gram1896_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1896_run0_eq : (box17503_14_gram1894_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183938151a870a89184918384a1a3819381a0818031)) = box17503_14_gram1896_run0 := by decide +kernel

private def box17503_14_gram1896_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1896_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183938151a8))).map Grid.toRows)
private def box17503_14_gram1896_run8 : Option (Grid 11) := box17503_14_gram1896_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1896_run8_eq : (box17503_14_gram1896_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183938151a8)) = box17503_14_gram1896_run8 := by decide +kernel

private def box17503_14_gram1896_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1896_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_14_gram1896_run16 : Option (Grid 11) := box17503_14_gram1896_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1896_run16_eq : (box17503_14_gram1896_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_14_gram1896_run16 := by decide +kernel

private theorem box17503_14_gram1896_run : box17503_14_gram1894_right.bind (run row17503Orientation.signs 17 0x918393a8a941918393a8a9419183938151a870a89184918384a1a3819381a0818031) = box17503_14_gram1896_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x918393a8a941918393a8a9419183938151a870a89184918384a1a3819381a0818031 box17503_14_gram1896_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a8a941918393a8a9419183938151a8 box17503_14_gram1896_run8_eq (box17503_14_gram1896_run16_eq))

private def box17503_14_gram1896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1896_run16 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1896_left : Option (Grid 11) := box17503_14_gram1896_leftRows.map Grid.ofRows
private theorem box17503_14_gram1896_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1896_run16 0 0 1 10 (120531725100087) false = box17503_14_gram1896_left := by decide +kernel

private def box17503_14_gram1896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1896_run16 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1896_right : Option (Grid 11) := box17503_14_gram1896_rightRows.map Grid.ofRows
private theorem box17503_14_gram1896_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1896_run16 0 0 1 10 (120531725100087) true = box17503_14_gram1896_right := by decide +kernel

private def box17503_14_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1896_left.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a94182a0213050a8a087a28532859183954375a154a19381438182a053a871a851a870a8a087918487a184a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram1897_run0 : Option (Grid 11) := box17503_14_gram1897_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1897_run0_eq : (box17503_14_gram1896_left.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a94182a0213050a8a087a28532859183954375a154a19381438182a053a871a851a870a8a087918487a184a1a381a081a251)) = box17503_14_gram1897_run0 := by decide +kernel

private def box17503_14_gram1897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1897_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a94182a0213050a8a087a28532859183954375a154a19381438182a053a871a851a8))).map Grid.toRows)
private def box17503_14_gram1897_run8 : Option (Grid 11) := box17503_14_gram1897_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1897_run8_eq : (box17503_14_gram1897_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a94182a0213050a8a087a28532859183954375a154a19381438182a053a871a851a8)) = box17503_14_gram1897_run8 := by decide +kernel

private def box17503_14_gram1897_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1897_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a94182a0213050a8a087a285328591839543))).map Grid.toRows)
private def box17503_14_gram1897_run16 : Option (Grid 11) := box17503_14_gram1897_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1897_run16_eq : (box17503_14_gram1897_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a94182a0213050a8a087a285328591839543)) = box17503_14_gram1897_run16 := by decide +kernel

private def box17503_14_gram1897_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1897_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a941))).map Grid.toRows)
private def box17503_14_gram1897_run24 : Option (Grid 11) := box17503_14_gram1897_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1897_run24_eq : (box17503_14_gram1897_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a941)) = box17503_14_gram1897_run24 := by decide +kernel

private def box17503_14_gram1897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1897_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a44293924342513240213093a842989276))).map Grid.toRows)
private def box17503_14_gram1897_run32 : Option (Grid 11) := box17503_14_gram1897_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1897_run32_eq : (box17503_14_gram1897_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a44293924342513240213093a842989276)) = box17503_14_gram1897_run32 := by decide +kernel

private def box17503_14_gram1897_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1897_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a4))).map Grid.toRows)
private def box17503_14_gram1897_run40 : Option (Grid 11) := box17503_14_gram1897_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1897_run40_eq : (box17503_14_gram1897_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a25121305120321021a4)) = box17503_14_gram1897_run40 := by decide +kernel

private theorem box17503_14_gram1897_run : box17503_14_gram1896_left.bind (run row17503Orientation.signs 48 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a94182a0213050a8a087a28532859183954375a154a19381438182a053a871a851a870a8a087918487a184a1a381a081a251) = box17503_14_gram1897_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a94182a0213050a8a087a28532859183954375a154a19381438182a053a871a851a870a8a087918487a184a1a381a081a251 box17503_14_gram1897_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a94182a0213050a8a087a28532859183954375a154a19381438182a053a871a851a8 box17503_14_gram1897_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a94182a0213050a8a087a285328591839543 box17503_14_gram1897_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a941 box17503_14_gram1897_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x943292a142a1a25121305120321021a44293924342513240213093a842989276 box17503_14_gram1897_run32_eq (box17503_14_gram1897_run40_eq)))))

def box17503_14_gram1897 : Tree 11 := .close 48 0x943292a142a1a25121305120321021a44293924342513240213093a842989276a28592857285328540a197814251a94182a0213050a8a087a28532859183954375a154a19381438182a053a871a851a870a8a087918487a184a1a381a081a251
private theorem box17503_14_gram1897_checked : box17503_14_gram1897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1896_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1897_run (by decide +kernel)

private def box17503_14_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1896_right.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a14381a251a94193a853a851a8918484a140a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1898_run0 : Option (Grid 11) := box17503_14_gram1898_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1898_run0_eq : (box17503_14_gram1896_right.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a14381a251a94193a853a851a8918484a140a1a381a081a941)) = box17503_14_gram1898_run0 := by decide +kernel

private def box17503_14_gram1898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1898_run0.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a14381a251a94193a8))).map Grid.toRows)
private def box17503_14_gram1898_run8 : Option (Grid 11) := box17503_14_gram1898_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1898_run8_eq : (box17503_14_gram1898_run0.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a14381a251a94193a8)) = box17503_14_gram1898_run8 := by decide +kernel

private def box17503_14_gram1898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1898_run8.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a2859183a94182a0))).map Grid.toRows)
private def box17503_14_gram1898_run16 : Option (Grid 11) := box17503_14_gram1898_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1898_run16_eq : (box17503_14_gram1898_run8.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a2859183a94182a0)) = box17503_14_gram1898_run16 := by decide +kernel

private def box17503_14_gram1898_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1898_run16.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a285))).map Grid.toRows)
private def box17503_14_gram1898_run24 : Option (Grid 11) := box17503_14_gram1898_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1898_run24_eq : (box17503_14_gram1898_run16.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a285)) = box17503_14_gram1898_run24 := by decide +kernel

private def box17503_14_gram1898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1898_run24.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a941))).map Grid.toRows)
private def box17503_14_gram1898_run32 : Option (Grid 11) := box17503_14_gram1898_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1898_run32_eq : (box17503_14_gram1898_run24.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a941)) = box17503_14_gram1898_run32 := by decide +kernel

private def box17503_14_gram1898_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1898_run32.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a8))).map Grid.toRows)
private def box17503_14_gram1898_run40 : Option (Grid 11) := box17503_14_gram1898_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1898_run40_eq : (box17503_14_gram1898_run32.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a8)) = box17503_14_gram1898_run40 := by decide +kernel

private def box17503_14_gram1898_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1898_run40.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543))).map Grid.toRows)
private def box17503_14_gram1898_run48 : Option (Grid 11) := box17503_14_gram1898_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1898_run48_eq : (box17503_14_gram1898_run40.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543)) = box17503_14_gram1898_run48 := by decide +kernel

private def box17503_14_gram1898_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1898_run48.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072))).map Grid.toRows)
private def box17503_14_gram1898_run56 : Option (Grid 11) := box17503_14_gram1898_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1898_run56_eq : (box17503_14_gram1898_run48.bind (run row17503Orientation.signs 8 0x8094906240a1a04184904098928595436072)) = box17503_14_gram1898_run56 := by decide +kernel

private def box17503_14_gram1898_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1898_run56.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram1898_run64 : Option (Grid 11) := box17503_14_gram1898_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1898_run64_eq : (box17503_14_gram1898_run56.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram1898_run64 := by decide +kernel

private theorem box17503_14_gram1898_run : box17503_14_gram1896_right.bind (run row17503Orientation.signs 65 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a14381a251a94193a853a851a8918484a140a1a381a081a941) = box17503_14_gram1898_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a14381a251a94193a853a851a8918484a140a1a381a081a941 box17503_14_gram1898_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a14381a251a94193a8 box17503_14_gram1898_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a2859183a94182a0 box17503_14_gram1898_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a285 box17503_14_gram1898_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a941 box17503_14_gram1898_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a8 box17503_14_gram1898_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543 box17503_14_gram1898_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x8094906240a1a04184904098928595436072 box17503_14_gram1898_run56_eq (box17503_14_gram1898_run64_eq))))))))

def box17503_14_gram1898 : Tree 11 := .close 65 0x8094906240a1a04184904098928595436072906282a093a87296a285928572859543607297817251a94182a0213093a890a87296a28592853285918395439781a94182a093a8a2859183a94182a093a8a2859183a94182a093a8a2859183a94182a093a8918375a154a14381a251a94193a853a851a8918484a140a1a381a081a941
private theorem box17503_14_gram1898_checked : box17503_14_gram1898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1896_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1898_run (by decide +kernel)

def box17503_14_gram1896 : Tree 11 := .split 17 0x918393a8a941918393a8a9419183938151a870a89184918384a1a3819381a0818031 1 10 (120531725100087) box17503_14_gram1897 box17503_14_gram1898
private theorem box17503_14_gram1896_checked : box17503_14_gram1896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1894_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1896_run box17503_14_gram1896_left_eq box17503_14_gram1896_right_eq box17503_14_gram1897_checked box17503_14_gram1898_checked

def box17503_14_gram1894 : Tree 11 := .split 11 0xa08787a1745187a575a154a1904195a851a8918484a1 1 8 (164730420639040) box17503_14_gram1895 box17503_14_gram1896
private theorem box17503_14_gram1894_checked : box17503_14_gram1894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1888_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1894_run box17503_14_gram1894_left_eq box17503_14_gram1894_right_eq box17503_14_gram1895_checked box17503_14_gram1896_checked

def box17503_14_gram1888 : Tree 11 := .split 3 0x51a440a1a371 8 10 (-40397740279893) box17503_14_gram1889 box17503_14_gram1894
private theorem box17503_14_gram1888_checked : box17503_14_gram1888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1880_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1888_run box17503_14_gram1888_left_eq box17503_14_gram1888_right_eq box17503_14_gram1889_checked box17503_14_gram1894_checked

def box17503_14_gram1880 : Tree 11 := .split 3 0xa083a3818031 1 10 (114367572421611) box17503_14_gram1881 box17503_14_gram1888
theorem box17503_14_gram1880_checked : box17503_14_gram1880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1879_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1880_run box17503_14_gram1880_left_eq box17503_14_gram1880_right_eq box17503_14_gram1881_checked box17503_14_gram1888_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

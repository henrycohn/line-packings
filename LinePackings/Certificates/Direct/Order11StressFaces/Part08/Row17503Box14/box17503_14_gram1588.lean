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
private theorem box17503_14_gram1588_run : box17503_14_gram1587_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1587_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1587_left

private def box17503_14_gram1588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1587_left 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram1588_left : Option (Grid 11) := box17503_14_gram1588_leftRows.map Grid.ofRows
private theorem box17503_14_gram1588_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1587_left 0 0 8 10 (-65054350993799) false = box17503_14_gram1588_left := by decide +kernel

private def box17503_14_gram1588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1587_left 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram1588_right : Option (Grid 11) := box17503_14_gram1588_rightRows.map Grid.ofRows
private theorem box17503_14_gram1588_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1587_left 0 0 8 10 (-65054350993799) true = box17503_14_gram1588_right := by decide +kernel

private def box17503_14_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1588_left.bind (run row17503Orientation.signs 3 0x91a8a083a381))).map Grid.toRows)
private def box17503_14_gram1589_run0 : Option (Grid 11) := box17503_14_gram1589_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1589_run0_eq : (box17503_14_gram1588_left.bind (run row17503Orientation.signs 3 0x91a8a083a381)) = box17503_14_gram1589_run0 := by decide +kernel

private theorem box17503_14_gram1589_run : box17503_14_gram1588_left.bind (run row17503Orientation.signs 3 0x91a8a083a381) = box17503_14_gram1589_run0 :=
  box17503_14_gram1589_run0_eq

private def box17503_14_gram1589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1589_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1589_left : Option (Grid 11) := box17503_14_gram1589_leftRows.map Grid.ofRows
private theorem box17503_14_gram1589_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1589_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1589_left := by decide +kernel

private def box17503_14_gram1589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1589_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1589_right : Option (Grid 11) := box17503_14_gram1589_rightRows.map Grid.ofRows
private theorem box17503_14_gram1589_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1589_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1589_right := by decide +kernel

private def box17503_14_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1589_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031))).map Grid.toRows)
private def box17503_14_gram1590_run0 : Option (Grid 11) := box17503_14_gram1590_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1590_run0_eq : (box17503_14_gram1589_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031)) = box17503_14_gram1590_run0 := by decide +kernel

private def box17503_14_gram1590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1590_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram1590_run8 : Option (Grid 11) := box17503_14_gram1590_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1590_run8_eq : (box17503_14_gram1590_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_14_gram1590_run8 := by decide +kernel

private theorem box17503_14_gram1590_run : box17503_14_gram1589_left.bind (run row17503Orientation.signs 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031) = box17503_14_gram1590_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031 box17503_14_gram1590_run0_eq (box17503_14_gram1590_run8_eq)

private def box17503_14_gram1590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1590_run8 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1590_left : Option (Grid 11) := box17503_14_gram1590_leftRows.map Grid.ofRows
private theorem box17503_14_gram1590_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1590_run8 0 0 1 10 (108203419743134) false = box17503_14_gram1590_left := by decide +kernel

private def box17503_14_gram1590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1590_run8 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1590_right : Option (Grid 11) := box17503_14_gram1590_rightRows.map Grid.ofRows
private theorem box17503_14_gram1590_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1590_run8 0 0 1 10 (108203419743134) true = box17503_14_gram1590_right := by decide +kernel

private def box17503_14_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1590_left.bind (run row17503Orientation.signs 8 0x9321321021a921a772969276a2859285954397a154a1a98193814381725182a021a053a851a8a285918475a184a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1591_run0 : Option (Grid 11) := box17503_14_gram1591_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1591_run0_eq : (box17503_14_gram1590_left.bind (run row17503Orientation.signs 8 0x9321321021a921a772969276a2859285954397a154a1a98193814381725182a021a053a851a8a285918475a184a1a381a08182a0)) = box17503_14_gram1591_run0 := by decide +kernel

private def box17503_14_gram1591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1591_run0.bind (run row17503Orientation.signs 8 0x9321321021a921a772969276a2859285954397a154a1a98193814381725182a021a053a8))).map Grid.toRows)
private def box17503_14_gram1591_run8 : Option (Grid 11) := box17503_14_gram1591_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1591_run8_eq : (box17503_14_gram1591_run0.bind (run row17503Orientation.signs 8 0x9321321021a921a772969276a2859285954397a154a1a98193814381725182a021a053a8)) = box17503_14_gram1591_run8 := by decide +kernel

private def box17503_14_gram1591_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1591_run8.bind (run row17503Orientation.signs 8 0x9321321021a921a772969276a2859285954397a1))).map Grid.toRows)
private def box17503_14_gram1591_run16 : Option (Grid 11) := box17503_14_gram1591_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1591_run16_eq : (box17503_14_gram1591_run8.bind (run row17503Orientation.signs 8 0x9321321021a921a772969276a2859285954397a1)) = box17503_14_gram1591_run16 := by decide +kernel

private def box17503_14_gram1591_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1591_run16.bind (run row17503Orientation.signs 2 0x93213210))).map Grid.toRows)
private def box17503_14_gram1591_run24 : Option (Grid 11) := box17503_14_gram1591_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1591_run24_eq : (box17503_14_gram1591_run16.bind (run row17503Orientation.signs 2 0x93213210)) = box17503_14_gram1591_run24 := by decide +kernel

private theorem box17503_14_gram1591_run : box17503_14_gram1590_left.bind (run row17503Orientation.signs 26 0x9321321021a921a772969276a2859285954397a154a1a98193814381725182a021a053a851a8a285918475a184a1a381a08182a0) = box17503_14_gram1591_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9321321021a921a772969276a2859285954397a154a1a98193814381725182a021a053a851a8a285918475a184a1a381a08182a0 box17503_14_gram1591_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9321321021a921a772969276a2859285954397a154a1a98193814381725182a021a053a8 box17503_14_gram1591_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9321321021a921a772969276a2859285954397a1 box17503_14_gram1591_run16_eq (box17503_14_gram1591_run24_eq)))

def box17503_14_gram1591 : Tree 11 := .close 26 0x9321321021a921a772969276a2859285954397a154a1a98193814381725182a021a053a851a8a285918475a184a1a381a08182a0
private theorem box17503_14_gram1591_checked : box17503_14_gram1591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1590_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1591_run (by decide +kernel)

private def box17503_14_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1590_right.bind (run row17503Orientation.signs 8 0x928582944293954392a142a121a0321093a842989276a285a94397a192a19381438172514251a94182a021a053a891a851a8918475a184a154a1a381a081))).map Grid.toRows)
private def box17503_14_gram1592_run0 : Option (Grid 11) := box17503_14_gram1592_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1592_run0_eq : (box17503_14_gram1590_right.bind (run row17503Orientation.signs 8 0x928582944293954392a142a121a0321093a842989276a285a94397a192a19381438172514251a94182a021a053a891a851a8918475a184a154a1a381a081)) = box17503_14_gram1592_run0 := by decide +kernel

private def box17503_14_gram1592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1592_run0.bind (run row17503Orientation.signs 8 0x928582944293954392a142a121a0321093a842989276a285a94397a192a19381438172514251a94182a021a053a8))).map Grid.toRows)
private def box17503_14_gram1592_run8 : Option (Grid 11) := box17503_14_gram1592_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1592_run8_eq : (box17503_14_gram1592_run0.bind (run row17503Orientation.signs 8 0x928582944293954392a142a121a0321093a842989276a285a94397a192a19381438172514251a94182a021a053a8)) = box17503_14_gram1592_run8 := by decide +kernel

private def box17503_14_gram1592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1592_run8.bind (run row17503Orientation.signs 8 0x928582944293954392a142a121a0321093a842989276a285a94397a192a1))).map Grid.toRows)
private def box17503_14_gram1592_run16 : Option (Grid 11) := box17503_14_gram1592_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1592_run16_eq : (box17503_14_gram1592_run8.bind (run row17503Orientation.signs 8 0x928582944293954392a142a121a0321093a842989276a285a94397a192a1)) = box17503_14_gram1592_run16 := by decide +kernel

private def box17503_14_gram1592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1592_run16.bind (run row17503Orientation.signs 7 0x928582944293954392a142a121a0))).map Grid.toRows)
private def box17503_14_gram1592_run24 : Option (Grid 11) := box17503_14_gram1592_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1592_run24_eq : (box17503_14_gram1592_run16.bind (run row17503Orientation.signs 7 0x928582944293954392a142a121a0)) = box17503_14_gram1592_run24 := by decide +kernel

private theorem box17503_14_gram1592_run : box17503_14_gram1590_right.bind (run row17503Orientation.signs 31 0x928582944293954392a142a121a0321093a842989276a285a94397a192a19381438172514251a94182a021a053a891a851a8918475a184a154a1a381a081) = box17503_14_gram1592_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x928582944293954392a142a121a0321093a842989276a285a94397a192a19381438172514251a94182a021a053a891a851a8918475a184a154a1a381a081 box17503_14_gram1592_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x928582944293954392a142a121a0321093a842989276a285a94397a192a19381438172514251a94182a021a053a8 box17503_14_gram1592_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x928582944293954392a142a121a0321093a842989276a285a94397a192a1 box17503_14_gram1592_run16_eq (box17503_14_gram1592_run24_eq)))

def box17503_14_gram1592 : Tree 11 := .close 31 0x928582944293954392a142a121a0321093a842989276a285a94397a192a19381438172514251a94182a021a053a891a851a8918475a184a154a1a381a081
private theorem box17503_14_gram1592_checked : box17503_14_gram1592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1590_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1592_run (by decide +kernel)

def box17503_14_gram1590 : Tree 11 := .split 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a0818031 1 10 (108203419743134) box17503_14_gram1591 box17503_14_gram1592
private theorem box17503_14_gram1590_checked : box17503_14_gram1590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1589_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1590_run box17503_14_gram1590_left_eq box17503_14_gram1590_right_eq box17503_14_gram1591_checked box17503_14_gram1592_checked

private def box17503_14_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1589_right.bind (run row17503Orientation.signs 4 0x903191a893818031))).map Grid.toRows)
private def box17503_14_gram1593_run0 : Option (Grid 11) := box17503_14_gram1593_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1593_run0_eq : (box17503_14_gram1589_right.bind (run row17503Orientation.signs 4 0x903191a893818031)) = box17503_14_gram1593_run0 := by decide +kernel

private theorem box17503_14_gram1593_run : box17503_14_gram1589_right.bind (run row17503Orientation.signs 4 0x903191a893818031) = box17503_14_gram1593_run0 :=
  box17503_14_gram1593_run0_eq

private def box17503_14_gram1593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1593_run0 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1593_left : Option (Grid 11) := box17503_14_gram1593_leftRows.map Grid.ofRows
private theorem box17503_14_gram1593_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1593_run0 0 0 1 10 (108203419743134) false = box17503_14_gram1593_left := by decide +kernel

private def box17503_14_gram1593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1593_run0 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1593_right : Option (Grid 11) := box17503_14_gram1593_rightRows.map Grid.ofRows
private theorem box17503_14_gram1593_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1593_run0 0 0 1 10 (108203419743134) true = box17503_14_gram1593_right := by decide +kernel

private def box17503_14_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1593_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a09543a25121a097a175a154a14381a251a94193a853a851a8918484a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1594_run0 : Option (Grid 11) := box17503_14_gram1594_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1594_run0_eq : (box17503_14_gram1593_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a09543a25121a097a175a154a14381a251a94193a853a851a8918484a1a381a081a941)) = box17503_14_gram1594_run0 := by decide +kernel

private def box17503_14_gram1594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1594_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a09543a25121a097a175a154a14381a251a941))).map Grid.toRows)
private def box17503_14_gram1594_run8 : Option (Grid 11) := box17503_14_gram1594_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1594_run8_eq : (box17503_14_gram1594_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a09543a25121a097a175a154a14381a251a941)) = box17503_14_gram1594_run8 := by decide +kernel

private def box17503_14_gram1594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1594_run8.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a09543))).map Grid.toRows)
private def box17503_14_gram1594_run16 : Option (Grid 11) := box17503_14_gram1594_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1594_run16_eq : (box17503_14_gram1594_run8.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a09543)) = box17503_14_gram1594_run16 := by decide +kernel

private theorem box17503_14_gram1594_run : box17503_14_gram1593_left.bind (run row17503Orientation.signs 23 0xa25121a0a25121a0a25121a09543a25121a097a175a154a14381a251a94193a853a851a8918484a1a381a081a941) = box17503_14_gram1594_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa25121a0a25121a0a25121a09543a25121a097a175a154a14381a251a94193a853a851a8918484a1a381a081a941 box17503_14_gram1594_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a25121a09543a25121a097a175a154a14381a251a941 box17503_14_gram1594_run8_eq (box17503_14_gram1594_run16_eq))

private def box17503_14_gram1594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1594_run16 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1594_left : Option (Grid 11) := box17503_14_gram1594_leftRows.map Grid.ofRows
private theorem box17503_14_gram1594_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1594_run16 0 0 8 10 (-71218503672276) false = box17503_14_gram1594_left := by decide +kernel

private def box17503_14_gram1594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1594_run16 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1594_right : Option (Grid 11) := box17503_14_gram1594_rightRows.map Grid.ofRows
private theorem box17503_14_gram1594_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1594_run16 0 0 8 10 (-71218503672276) true = box17503_14_gram1594_right := by decide +kernel

private def box17503_14_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1594_left.bind (run row17503Orientation.signs 8 0x934242a1438121a0a2104210321021a993a840989276905297a192a1a25172514251a941502121a091a851a850a89276918484a1a081a251725121a0))).map Grid.toRows)
private def box17503_14_gram1595_run0 : Option (Grid 11) := box17503_14_gram1595_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1595_run0_eq : (box17503_14_gram1594_left.bind (run row17503Orientation.signs 8 0x934242a1438121a0a2104210321021a993a840989276905297a192a1a25172514251a941502121a091a851a850a89276918484a1a081a251725121a0)) = box17503_14_gram1595_run0 := by decide +kernel

private def box17503_14_gram1595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1595_run0.bind (run row17503Orientation.signs 8 0x934242a1438121a0a2104210321021a993a840989276905297a192a1a25172514251a941502121a091a851a8))).map Grid.toRows)
private def box17503_14_gram1595_run8 : Option (Grid 11) := box17503_14_gram1595_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1595_run8_eq : (box17503_14_gram1595_run0.bind (run row17503Orientation.signs 8 0x934242a1438121a0a2104210321021a993a840989276905297a192a1a25172514251a941502121a091a851a8)) = box17503_14_gram1595_run8 := by decide +kernel

private def box17503_14_gram1595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1595_run8.bind (run row17503Orientation.signs 8 0x934242a1438121a0a2104210321021a993a840989276905297a192a1))).map Grid.toRows)
private def box17503_14_gram1595_run16 : Option (Grid 11) := box17503_14_gram1595_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1595_run16_eq : (box17503_14_gram1595_run8.bind (run row17503Orientation.signs 8 0x934242a1438121a0a2104210321021a993a840989276905297a192a1)) = box17503_14_gram1595_run16 := by decide +kernel

private def box17503_14_gram1595_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1595_run16.bind (run row17503Orientation.signs 6 0x934242a1438121a0a2104210))).map Grid.toRows)
private def box17503_14_gram1595_run24 : Option (Grid 11) := box17503_14_gram1595_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1595_run24_eq : (box17503_14_gram1595_run16.bind (run row17503Orientation.signs 6 0x934242a1438121a0a2104210)) = box17503_14_gram1595_run24 := by decide +kernel

private theorem box17503_14_gram1595_run : box17503_14_gram1594_left.bind (run row17503Orientation.signs 30 0x934242a1438121a0a2104210321021a993a840989276905297a192a1a25172514251a941502121a091a851a850a89276918484a1a081a251725121a0) = box17503_14_gram1595_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x934242a1438121a0a2104210321021a993a840989276905297a192a1a25172514251a941502121a091a851a850a89276918484a1a081a251725121a0 box17503_14_gram1595_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x934242a1438121a0a2104210321021a993a840989276905297a192a1a25172514251a941502121a091a851a8 box17503_14_gram1595_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x934242a1438121a0a2104210321021a993a840989276905297a192a1 box17503_14_gram1595_run16_eq (box17503_14_gram1595_run24_eq)))

def box17503_14_gram1595 : Tree 11 := .close 30 0x934242a1438121a0a2104210321021a993a840989276905297a192a1a25172514251a941502121a091a851a850a89276918484a1a081a251725121a0
private theorem box17503_14_gram1595_checked : box17503_14_gram1595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1594_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1595_run (by decide +kernel)

private def box17503_14_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1594_right.bind (run row17503Orientation.signs 8 0x421021a9a29840989276905297a192a142a1a25172514251a941503182a021a095a853a891a851a850a89276918484a1a381a081a251725121a0))).map Grid.toRows)
private def box17503_14_gram1596_run0 : Option (Grid 11) := box17503_14_gram1596_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1596_run0_eq : (box17503_14_gram1594_right.bind (run row17503Orientation.signs 8 0x421021a9a29840989276905297a192a142a1a25172514251a941503182a021a095a853a891a851a850a89276918484a1a381a081a251725121a0)) = box17503_14_gram1596_run0 := by decide +kernel

private def box17503_14_gram1596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1596_run0.bind (run row17503Orientation.signs 8 0x421021a9a29840989276905297a192a142a1a25172514251a941503182a021a095a853a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram1596_run8 : Option (Grid 11) := box17503_14_gram1596_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1596_run8_eq : (box17503_14_gram1596_run0.bind (run row17503Orientation.signs 8 0x421021a9a29840989276905297a192a142a1a25172514251a941503182a021a095a853a891a851a850a8)) = box17503_14_gram1596_run8 := by decide +kernel

private def box17503_14_gram1596_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1596_run8.bind (run row17503Orientation.signs 8 0x421021a9a29840989276905297a192a142a1a25172514251a941))).map Grid.toRows)
private def box17503_14_gram1596_run16 : Option (Grid 11) := box17503_14_gram1596_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1596_run16_eq : (box17503_14_gram1596_run8.bind (run row17503Orientation.signs 8 0x421021a9a29840989276905297a192a142a1a25172514251a941)) = box17503_14_gram1596_run16 := by decide +kernel

private def box17503_14_gram1596_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1596_run16.bind (run row17503Orientation.signs 5 0x421021a9a29840989276))).map Grid.toRows)
private def box17503_14_gram1596_run24 : Option (Grid 11) := box17503_14_gram1596_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1596_run24_eq : (box17503_14_gram1596_run16.bind (run row17503Orientation.signs 5 0x421021a9a29840989276)) = box17503_14_gram1596_run24 := by decide +kernel

private theorem box17503_14_gram1596_run : box17503_14_gram1594_right.bind (run row17503Orientation.signs 29 0x421021a9a29840989276905297a192a142a1a25172514251a941503182a021a095a853a891a851a850a89276918484a1a381a081a251725121a0) = box17503_14_gram1596_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x421021a9a29840989276905297a192a142a1a25172514251a941503182a021a095a853a891a851a850a89276918484a1a381a081a251725121a0 box17503_14_gram1596_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x421021a9a29840989276905297a192a142a1a25172514251a941503182a021a095a853a891a851a850a8 box17503_14_gram1596_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x421021a9a29840989276905297a192a142a1a25172514251a941 box17503_14_gram1596_run16_eq (box17503_14_gram1596_run24_eq)))

def box17503_14_gram1596 : Tree 11 := .close 29 0x421021a9a29840989276905297a192a142a1a25172514251a941503182a021a095a853a891a851a850a89276918484a1a381a081a251725121a0
private theorem box17503_14_gram1596_checked : box17503_14_gram1596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1594_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1596_run (by decide +kernel)

def box17503_14_gram1594 : Tree 11 := .split 23 0xa25121a0a25121a0a25121a09543a25121a097a175a154a14381a251a94193a853a851a8918484a1a381a081a941 8 10 (-71218503672276) box17503_14_gram1595 box17503_14_gram1596
private theorem box17503_14_gram1594_checked : box17503_14_gram1594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1593_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1594_run box17503_14_gram1594_left_eq box17503_14_gram1594_right_eq box17503_14_gram1595_checked box17503_14_gram1596_checked

private def box17503_14_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1593_right.bind (run row17503Orientation.signs 8 0xa25121a093a887a575a14381a251a941215051a850a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1597_run0 : Option (Grid 11) := box17503_14_gram1597_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1597_run0_eq : (box17503_14_gram1593_right.bind (run row17503Orientation.signs 8 0xa25121a093a887a575a14381a251a941215051a850a884a1a381a081)) = box17503_14_gram1597_run0 := by decide +kernel

private def box17503_14_gram1597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1597_run0.bind (run row17503Orientation.signs 6 0xa25121a093a887a575a14381))).map Grid.toRows)
private def box17503_14_gram1597_run8 : Option (Grid 11) := box17503_14_gram1597_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1597_run8_eq : (box17503_14_gram1597_run0.bind (run row17503Orientation.signs 6 0xa25121a093a887a575a14381)) = box17503_14_gram1597_run8 := by decide +kernel

private theorem box17503_14_gram1597_run : box17503_14_gram1593_right.bind (run row17503Orientation.signs 14 0xa25121a093a887a575a14381a251a941215051a850a884a1a381a081) = box17503_14_gram1597_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a093a887a575a14381a251a941215051a850a884a1a381a081 box17503_14_gram1597_run0_eq (box17503_14_gram1597_run8_eq)

private def box17503_14_gram1597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1597_run8 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1597_left : Option (Grid 11) := box17503_14_gram1597_leftRows.map Grid.ofRows
private theorem box17503_14_gram1597_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1597_run8 0 0 8 10 (-71218503672276) false = box17503_14_gram1597_left := by decide +kernel

private def box17503_14_gram1597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1597_run8 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1597_right : Option (Grid 11) := box17503_14_gram1597_rightRows.map Grid.ofRows
private theorem box17503_14_gram1597_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1597_run8 0 0 8 10 (-71218503672276) true = box17503_14_gram1597_right := by decide +kernel

private def box17503_14_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1597_left.bind (run row17503Orientation.signs 8 0x93a875a1a251a94121a091a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_14_gram1598_run0 : Option (Grid 11) := box17503_14_gram1598_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1598_run0_eq : (box17503_14_gram1597_left.bind (run row17503Orientation.signs 8 0x93a875a1a251a94121a091a851a8918484a1a381a081)) = box17503_14_gram1598_run0 := by decide +kernel

private def box17503_14_gram1598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1598_run0.bind (run row17503Orientation.signs 3 0x93a875a1a251))).map Grid.toRows)
private def box17503_14_gram1598_run8 : Option (Grid 11) := box17503_14_gram1598_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1598_run8_eq : (box17503_14_gram1598_run0.bind (run row17503Orientation.signs 3 0x93a875a1a251)) = box17503_14_gram1598_run8 := by decide +kernel

private theorem box17503_14_gram1598_run : box17503_14_gram1597_left.bind (run row17503Orientation.signs 11 0x93a875a1a251a94121a091a851a8918484a1a381a081) = box17503_14_gram1598_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a875a1a251a94121a091a851a8918484a1a381a081 box17503_14_gram1598_run0_eq (box17503_14_gram1598_run8_eq)

private def box17503_14_gram1598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1598_run8 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1598_left : Option (Grid 11) := box17503_14_gram1598_leftRows.map Grid.ofRows
private theorem box17503_14_gram1598_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1598_run8 0 0 1 8 (194676495040075) false = box17503_14_gram1598_left := by decide +kernel

private def box17503_14_gram1598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1598_run8 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1598_right : Option (Grid 11) := box17503_14_gram1598_rightRows.map Grid.ofRows
private theorem box17503_14_gram1598_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1598_run8 0 0 1 8 (194676495040075) true = box17503_14_gram1598_right := by decide +kernel

private def box17503_14_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1598_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a943a3814381a251725121a0))).map Grid.toRows)
private def box17503_14_gram1599_run0 : Option (Grid 11) := box17503_14_gram1599_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1599_run0_eq : (box17503_14_gram1598_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a943a3814381a251725121a0)) = box17503_14_gram1599_run0 := by decide +kernel

private def box17503_14_gram1599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1599_run0.bind (run row17503Orientation.signs 5 0x321032a921a993a89276))).map Grid.toRows)
private def box17503_14_gram1599_run8 : Option (Grid 11) := box17503_14_gram1599_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1599_run8_eq : (box17503_14_gram1599_run0.bind (run row17503Orientation.signs 5 0x321032a921a993a89276)) = box17503_14_gram1599_run8 := by decide +kernel

private theorem box17503_14_gram1599_run : box17503_14_gram1598_left.bind (run row17503Orientation.signs 13 0x321032a921a993a89276918497a3a943a3814381a251725121a0) = box17503_14_gram1599_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a89276918497a3a943a3814381a251725121a0 box17503_14_gram1599_run0_eq (box17503_14_gram1599_run8_eq)

def box17503_14_gram1599 : Tree 11 := .close 13 0x321032a921a993a89276918497a3a943a3814381a251725121a0
private theorem box17503_14_gram1599_checked : box17503_14_gram1599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1598_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1599_run (by decide +kernel)

private def box17503_14_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1598_right.bind (run row17503Orientation.signs 8 0x312032a921a993a891a89276918497a3a94384a192a1a3814381a251725121a0))).map Grid.toRows)
private def box17503_14_gram1600_run0 : Option (Grid 11) := box17503_14_gram1600_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1600_run0_eq : (box17503_14_gram1598_right.bind (run row17503Orientation.signs 8 0x312032a921a993a891a89276918497a3a94384a192a1a3814381a251725121a0)) = box17503_14_gram1600_run0 := by decide +kernel

private def box17503_14_gram1600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1600_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a89276918497a3))).map Grid.toRows)
private def box17503_14_gram1600_run8 : Option (Grid 11) := box17503_14_gram1600_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1600_run8_eq : (box17503_14_gram1600_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a89276918497a3)) = box17503_14_gram1600_run8 := by decide +kernel

private theorem box17503_14_gram1600_run : box17503_14_gram1598_right.bind (run row17503Orientation.signs 16 0x312032a921a993a891a89276918497a3a94384a192a1a3814381a251725121a0) = box17503_14_gram1600_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a891a89276918497a3a94384a192a1a3814381a251725121a0 box17503_14_gram1600_run0_eq (box17503_14_gram1600_run8_eq)

def box17503_14_gram1600 : Tree 11 := .close 16 0x312032a921a993a891a89276918497a3a94384a192a1a3814381a251725121a0
private theorem box17503_14_gram1600_checked : box17503_14_gram1600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1598_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1600_run (by decide +kernel)

def box17503_14_gram1598 : Tree 11 := .split 11 0x93a875a1a251a94121a091a851a8918484a1a381a081 1 8 (194676495040075) box17503_14_gram1599 box17503_14_gram1600
private theorem box17503_14_gram1598_checked : box17503_14_gram1598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1597_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1598_run box17503_14_gram1598_left_eq box17503_14_gram1598_right_eq box17503_14_gram1599_checked box17503_14_gram1600_checked

private def box17503_14_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1597_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a251502121a072969276954392a1a251725121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a89184a94387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1601_run0 : Option (Grid 11) := box17503_14_gram1601_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1601_run0_eq : (box17503_14_gram1597_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a251502121a072969276954392a1a251725121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a89184a94387a184a140a1a381a081a25121a0)) = box17503_14_gram1601_run0 := by decide +kernel

private def box17503_14_gram1601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1601_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a251502121a072969276954392a1a251725121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a89184))).map Grid.toRows)
private def box17503_14_gram1601_run8 : Option (Grid 11) := box17503_14_gram1601_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1601_run8_eq : (box17503_14_gram1601_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a251502121a072969276954392a1a251725121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a89184)) = box17503_14_gram1601_run8 := by decide +kernel

private def box17503_14_gram1601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1601_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a251502121a072969276954392a1a251725121a097a895a893a8a94375a154a14381))).map Grid.toRows)
private def box17503_14_gram1601_run16 : Option (Grid 11) := box17503_14_gram1601_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1601_run16_eq : (box17503_14_gram1601_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a251502121a072969276954392a1a251725121a097a895a893a8a94375a154a14381)) = box17503_14_gram1601_run16 := by decide +kernel

private def box17503_14_gram1601_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1601_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a251502121a072969276954392a1a2517251))).map Grid.toRows)
private def box17503_14_gram1601_run24 : Option (Grid 11) := box17503_14_gram1601_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1601_run24_eq : (box17503_14_gram1601_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a271a251502121a072969276954392a1a2517251)) = box17503_14_gram1601_run24 := by decide +kernel

private def box17503_14_gram1601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1601_run24.bind (run row17503Orientation.signs 6 0x80944093905292a1a271a251))).map Grid.toRows)
private def box17503_14_gram1601_run32 : Option (Grid 11) := box17503_14_gram1601_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1601_run32_eq : (box17503_14_gram1601_run24.bind (run row17503Orientation.signs 6 0x80944093905292a1a271a251)) = box17503_14_gram1601_run32 := by decide +kernel

private theorem box17503_14_gram1601_run : box17503_14_gram1597_right.bind (run row17503Orientation.signs 38 0x80944093905292a1a271a251502121a072969276954392a1a251725121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a89184a94387a184a140a1a381a081a25121a0) = box17503_14_gram1601_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x80944093905292a1a271a251502121a072969276954392a1a251725121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a89184a94387a184a140a1a381a081a25121a0 box17503_14_gram1601_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x80944093905292a1a271a251502121a072969276954392a1a251725121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a89184 box17503_14_gram1601_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x80944093905292a1a271a251502121a072969276954392a1a251725121a097a895a893a8a94375a154a14381 box17503_14_gram1601_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093905292a1a271a251502121a072969276954392a1a2517251 box17503_14_gram1601_run24_eq (box17503_14_gram1601_run32_eq))))

def box17503_14_gram1601 : Tree 11 := .close 38 0x80944093905292a1a271a251502121a072969276954392a1a251725121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a89184a94387a184a140a1a381a081a25121a0
private theorem box17503_14_gram1601_checked : box17503_14_gram1601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1597_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1601_run (by decide +kernel)

def box17503_14_gram1597 : Tree 11 := .split 14 0xa25121a093a887a575a14381a251a941215051a850a884a1a381a081 8 10 (-71218503672276) box17503_14_gram1598 box17503_14_gram1601
private theorem box17503_14_gram1597_checked : box17503_14_gram1597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1593_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1597_run box17503_14_gram1597_left_eq box17503_14_gram1597_right_eq box17503_14_gram1598_checked box17503_14_gram1601_checked

def box17503_14_gram1593 : Tree 11 := .split 4 0x903191a893818031 1 10 (108203419743134) box17503_14_gram1594 box17503_14_gram1597
private theorem box17503_14_gram1593_checked : box17503_14_gram1593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1589_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1593_run box17503_14_gram1593_left_eq box17503_14_gram1593_right_eq box17503_14_gram1594_checked box17503_14_gram1597_checked

def box17503_14_gram1589 : Tree 11 := .split 3 0x91a8a083a381 1 8 (188687280159868) box17503_14_gram1590 box17503_14_gram1593
private theorem box17503_14_gram1589_checked : box17503_14_gram1589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1588_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1589_run box17503_14_gram1589_left_eq box17503_14_gram1589_right_eq box17503_14_gram1590_checked box17503_14_gram1593_checked

private theorem box17503_14_gram1602_run : box17503_14_gram1588_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1588_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1588_right

private def box17503_14_gram1602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1588_right 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1602_left : Option (Grid 11) := box17503_14_gram1602_leftRows.map Grid.ofRows
private theorem box17503_14_gram1602_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1588_right 0 0 1 8 (188687280159868) false = box17503_14_gram1602_left := by decide +kernel

private def box17503_14_gram1602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1588_right 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1602_right : Option (Grid 11) := box17503_14_gram1602_rightRows.map Grid.ofRows
private theorem box17503_14_gram1602_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1588_right 0 0 1 8 (188687280159868) true = box17503_14_gram1602_right := by decide +kernel

private def box17503_14_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1602_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a28582a0a285918382a0a251903151a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_14_gram1603_run0 : Option (Grid 11) := box17503_14_gram1603_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1603_run0_eq : (box17503_14_gram1602_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a28582a0a285918382a0a251903151a89384918484a14381a0818031)) = box17503_14_gram1603_run0 := by decide +kernel

private def box17503_14_gram1603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1603_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a28582a0a285918382a0a251))).map Grid.toRows)
private def box17503_14_gram1603_run8 : Option (Grid 11) := box17503_14_gram1603_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1603_run8_eq : (box17503_14_gram1603_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a28582a0a285918382a0a251)) = box17503_14_gram1603_run8 := by decide +kernel

private def box17503_14_gram1603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1603_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183))).map Grid.toRows)
private def box17503_14_gram1603_run16 : Option (Grid 11) := box17503_14_gram1603_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1603_run16_eq : (box17503_14_gram1603_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183)) = box17503_14_gram1603_run16 := by decide +kernel

private def box17503_14_gram1603_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1603_run16.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_14_gram1603_run24 : Option (Grid 11) := box17503_14_gram1603_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1603_run24_eq : (box17503_14_gram1603_run16.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_14_gram1603_run24 := by decide +kernel

private theorem box17503_14_gram1603_run : box17503_14_gram1602_left.bind (run row17503Orientation.signs 26 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a28582a0a285918382a0a251903151a89384918484a14381a0818031) = box17503_14_gram1603_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a28582a0a285918382a0a251903151a89384918484a14381a0818031 box17503_14_gram1603_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a28582a0a285918382a0a251 box17503_14_gram1603_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a2859183938182a0a2859183 box17503_14_gram1603_run16_eq (box17503_14_gram1603_run24_eq)))

private def box17503_14_gram1603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1603_run24 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1603_left : Option (Grid 11) := box17503_14_gram1603_leftRows.map Grid.ofRows
private theorem box17503_14_gram1603_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1603_run24 0 0 1 10 (108203419743134) false = box17503_14_gram1603_left := by decide +kernel

private def box17503_14_gram1603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1603_run24 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1603_right : Option (Grid 11) := box17503_14_gram1603_rightRows.map Grid.ofRows
private theorem box17503_14_gram1603_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1603_run24 0 0 1 10 (108203419743134) true = box17503_14_gram1603_right := by decide +kernel

private def box17503_14_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1603_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a1a9409052928591839543938182a07296a285918354a192a1a98193814381725182a053a851a850a8a2859184908475a184a140a1a381a08182a021a0))).map Grid.toRows)
private def box17503_14_gram1604_run0 : Option (Grid 11) := box17503_14_gram1604_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1604_run0_eq : (box17503_14_gram1603_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a1a9409052928591839543938182a07296a285918354a192a1a98193814381725182a053a851a850a8a2859184908475a184a140a1a381a08182a021a0)) = box17503_14_gram1604_run0 := by decide +kernel

private def box17503_14_gram1604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1604_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a1a9409052928591839543938182a07296a285918354a192a1a98193814381725182a053a851a850a8a2859184))).map Grid.toRows)
private def box17503_14_gram1604_run8 : Option (Grid 11) := box17503_14_gram1604_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1604_run8_eq : (box17503_14_gram1604_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a1a9409052928591839543938182a07296a285918354a192a1a98193814381725182a053a851a850a8a2859184)) = box17503_14_gram1604_run8 := by decide +kernel

private def box17503_14_gram1604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1604_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a1a9409052928591839543938182a07296a285918354a192a1a9819381))).map Grid.toRows)
private def box17503_14_gram1604_run16 : Option (Grid 11) := box17503_14_gram1604_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1604_run16_eq : (box17503_14_gram1604_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a1a9409052928591839543938182a07296a285918354a192a1a9819381)) = box17503_14_gram1604_run16 := by decide +kernel

private def box17503_14_gram1604_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1604_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a1a94090529285918395439381))).map Grid.toRows)
private def box17503_14_gram1604_run24 : Option (Grid 11) := box17503_14_gram1604_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1604_run24_eq : (box17503_14_gram1604_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a1a94090529285918395439381)) = box17503_14_gram1604_run24 := by decide +kernel

private def box17503_14_gram1604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1604_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_14_gram1604_run32 : Option (Grid 11) := box17503_14_gram1604_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1604_run32_eq : (box17503_14_gram1604_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_14_gram1604_run32 := by decide +kernel

private theorem box17503_14_gram1604_run : box17503_14_gram1603_left.bind (run row17503Orientation.signs 37 0x21a7219772969276a285976297a1a9409052928591839543938182a07296a285918354a192a1a98193814381725182a053a851a850a8a2859184908475a184a140a1a381a08182a021a0) = box17503_14_gram1604_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a7219772969276a285976297a1a9409052928591839543938182a07296a285918354a192a1a98193814381725182a053a851a850a8a2859184908475a184a140a1a381a08182a021a0 box17503_14_gram1604_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a285976297a1a9409052928591839543938182a07296a285918354a192a1a98193814381725182a053a851a850a8a2859184 box17503_14_gram1604_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285976297a1a9409052928591839543938182a07296a285918354a192a1a9819381 box17503_14_gram1604_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285976297a1a94090529285918395439381 box17503_14_gram1604_run24_eq (box17503_14_gram1604_run32_eq))))

def box17503_14_gram1604 : Tree 11 := .close 37 0x21a7219772969276a285976297a1a9409052928591839543938182a07296a285918354a192a1a98193814381725182a053a851a850a8a2859184908475a184a140a1a381a08182a021a0
private theorem box17503_14_gram1604_checked : box17503_14_gram1604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1603_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1604_run (by decide +kernel)

private def box17503_14_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1603_right.bind (run row17503Orientation.signs 8 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a28592859183954390529381a94182a0a28592859183954375a154a19381438182a053a851a850a8a2859184908484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1605_run0 : Option (Grid 11) := box17503_14_gram1605_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1605_run0_eq : (box17503_14_gram1603_right.bind (run row17503Orientation.signs 8 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a28592859183954390529381a94182a0a28592859183954375a154a19381438182a053a851a850a8a2859184908484a140a1a381a08182a0)) = box17503_14_gram1605_run0 := by decide +kernel

private def box17503_14_gram1605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1605_run0.bind (run row17503Orientation.signs 8 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a28592859183954390529381a94182a0a28592859183954375a154a19381438182a053a851a850a8))).map Grid.toRows)
private def box17503_14_gram1605_run8 : Option (Grid 11) := box17503_14_gram1605_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1605_run8_eq : (box17503_14_gram1605_run0.bind (run row17503Orientation.signs 8 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a28592859183954390529381a94182a0a28592859183954375a154a19381438182a053a851a850a8)) = box17503_14_gram1605_run8 := by decide +kernel

private def box17503_14_gram1605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1605_run8.bind (run row17503Orientation.signs 8 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a28592859183954390529381a94182a0a285928591839543))).map Grid.toRows)
private def box17503_14_gram1605_run16 : Option (Grid 11) := box17503_14_gram1605_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1605_run16_eq : (box17503_14_gram1605_run8.bind (run row17503Orientation.signs 8 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a28592859183954390529381a94182a0a285928591839543)) = box17503_14_gram1605_run16 := by decide +kernel

private def box17503_14_gram1605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1605_run16.bind (run row17503Orientation.signs 8 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a285928591839543))).map Grid.toRows)
private def box17503_14_gram1605_run24 : Option (Grid 11) := box17503_14_gram1605_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1605_run24_eq : (box17503_14_gram1605_run16.bind (run row17503Orientation.signs 8 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a285928591839543)) = box17503_14_gram1605_run24 := by decide +kernel

private def box17503_14_gram1605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1605_run24.bind (run row17503Orientation.signs 8 0x7291725121a921a772969276a28592859543976297a1725182a0))).map Grid.toRows)
private def box17503_14_gram1605_run32 : Option (Grid 11) := box17503_14_gram1605_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1605_run32_eq : (box17503_14_gram1605_run24.bind (run row17503Orientation.signs 8 0x7291725121a921a772969276a28592859543976297a1725182a0)) = box17503_14_gram1605_run32 := by decide +kernel

private def box17503_14_gram1605_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1605_run32.bind (run row17503Orientation.signs 5 0x7291725121a921a77296))).map Grid.toRows)
private def box17503_14_gram1605_run40 : Option (Grid 11) := box17503_14_gram1605_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1605_run40_eq : (box17503_14_gram1605_run32.bind (run row17503Orientation.signs 5 0x7291725121a921a77296)) = box17503_14_gram1605_run40 := by decide +kernel

private theorem box17503_14_gram1605_run : box17503_14_gram1603_right.bind (run row17503Orientation.signs 45 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a28592859183954390529381a94182a0a28592859183954375a154a19381438182a053a851a850a8a2859184908484a140a1a381a08182a0) = box17503_14_gram1605_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a28592859183954390529381a94182a0a28592859183954375a154a19381438182a053a851a850a8a2859184908484a140a1a381a08182a0 box17503_14_gram1605_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a28592859183954390529381a94182a0a28592859183954375a154a19381438182a053a851a850a8 box17503_14_gram1605_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a28592859183954390529381a94182a0a285928591839543 box17503_14_gram1605_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a285928591839543 box17503_14_gram1605_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x7291725121a921a772969276a28592859543976297a1725182a0 box17503_14_gram1605_run32_eq (box17503_14_gram1605_run40_eq)))))

def box17503_14_gram1605 : Tree 11 := .close 45 0x7291725121a921a772969276a28592859543976297a1725182a021a0a94093a87296a28592859183954390529381a94182a0a28592859183954375a154a19381438182a053a851a850a8a2859184908484a140a1a381a08182a0
private theorem box17503_14_gram1605_checked : box17503_14_gram1605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1603_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1605_run (by decide +kernel)

def box17503_14_gram1603 : Tree 11 := .split 26 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a28582a0a285918382a0a251903151a89384918484a14381a0818031 1 10 (108203419743134) box17503_14_gram1604 box17503_14_gram1605
private theorem box17503_14_gram1603_checked : box17503_14_gram1603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1602_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1603_run box17503_14_gram1603_left_eq box17503_14_gram1603_right_eq box17503_14_gram1604_checked box17503_14_gram1605_checked

private def box17503_14_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1602_right.bind (run row17503Orientation.signs 6 0x903191a8938484a143818031))).map Grid.toRows)
private def box17503_14_gram1606_run0 : Option (Grid 11) := box17503_14_gram1606_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1606_run0_eq : (box17503_14_gram1602_right.bind (run row17503Orientation.signs 6 0x903191a8938484a143818031)) = box17503_14_gram1606_run0 := by decide +kernel

private theorem box17503_14_gram1606_run : box17503_14_gram1602_right.bind (run row17503Orientation.signs 6 0x903191a8938484a143818031) = box17503_14_gram1606_run0 :=
  box17503_14_gram1606_run0_eq

private def box17503_14_gram1606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1606_run0 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1606_left : Option (Grid 11) := box17503_14_gram1606_leftRows.map Grid.ofRows
private theorem box17503_14_gram1606_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1606_run0 0 0 1 10 (108203419743134) false = box17503_14_gram1606_left := by decide +kernel

private def box17503_14_gram1606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1606_run0 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1606_right : Option (Grid 11) := box17503_14_gram1606_rightRows.map Grid.ofRows
private theorem box17503_14_gram1606_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1606_run0 0 0 1 10 (108203419743134) true = box17503_14_gram1606_right := by decide +kernel

private def box17503_14_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1606_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543a25121a093a8a251a94121a09183a25121a093a875a154a14381a251a941215053a851a850a89384918484a1a381a081))).map Grid.toRows)
private def box17503_14_gram1607_run0 : Option (Grid 11) := box17503_14_gram1607_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1607_run0_eq : (box17503_14_gram1606_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543a25121a093a8a251a94121a09183a25121a093a875a154a14381a251a941215053a851a850a89384918484a1a381a081)) = box17503_14_gram1607_run0 := by decide +kernel

private def box17503_14_gram1607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1607_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543a25121a093a8a251a94121a09183a25121a093a875a154a14381a251a9412150))).map Grid.toRows)
private def box17503_14_gram1607_run8 : Option (Grid 11) := box17503_14_gram1607_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1607_run8_eq : (box17503_14_gram1607_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543a25121a093a8a251a94121a09183a25121a093a875a154a14381a251a9412150)) = box17503_14_gram1607_run8 := by decide +kernel

private def box17503_14_gram1607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1607_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543a25121a093a8a251a94121a09183a251))).map Grid.toRows)
private def box17503_14_gram1607_run16 : Option (Grid 11) := box17503_14_gram1607_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1607_run16_eq : (box17503_14_gram1607_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543a25121a093a8a251a94121a09183a251)) = box17503_14_gram1607_run16 := by decide +kernel

private def box17503_14_gram1607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1607_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543))).map Grid.toRows)
private def box17503_14_gram1607_run24 : Option (Grid 11) := box17503_14_gram1607_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1607_run24_eq : (box17503_14_gram1607_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543)) = box17503_14_gram1607_run24 := by decide +kernel

private def box17503_14_gram1607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1607_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285))).map Grid.toRows)
private def box17503_14_gram1607_run32 : Option (Grid 11) := box17503_14_gram1607_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1607_run32_eq : (box17503_14_gram1607_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285)) = box17503_14_gram1607_run32 := by decide +kernel

private def box17503_14_gram1607_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1607_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a2859285))).map Grid.toRows)
private def box17503_14_gram1607_run40 : Option (Grid 11) := box17503_14_gram1607_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1607_run40_eq : (box17503_14_gram1607_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a2859285)) = box17503_14_gram1607_run40 := by decide +kernel

private def box17503_14_gram1607_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1607_run40.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a1))).map Grid.toRows)
private def box17503_14_gram1607_run48 : Option (Grid 11) := box17503_14_gram1607_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1607_run48_eq : (box17503_14_gram1607_run40.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a1)) = box17503_14_gram1607_run48 := by decide +kernel

private def box17503_14_gram1607_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1607_run48.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290))).map Grid.toRows)
private def box17503_14_gram1607_run56 : Option (Grid 11) := box17503_14_gram1607_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1607_run56_eq : (box17503_14_gram1607_run48.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a04191a021a0a290)) = box17503_14_gram1607_run56 := by decide +kernel

private def box17503_14_gram1607_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1607_run56.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_14_gram1607_run64 : Option (Grid 11) := box17503_14_gram1607_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1607_run64_eq : (box17503_14_gram1607_run56.bind (run row17503Orientation.signs 1 0x9052)) = box17503_14_gram1607_run64 := by decide +kernel

private theorem box17503_14_gram1607_run : box17503_14_gram1606_left.bind (run row17503Orientation.signs 65 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543a25121a093a8a251a94121a09183a25121a093a875a154a14381a251a941215053a851a850a89384918484a1a381a081) = box17503_14_gram1607_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543a25121a093a8a251a94121a09183a25121a093a875a154a14381a251a941215053a851a850a89384918484a1a381a081 box17503_14_gram1607_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543a25121a093a8a251a94121a09183a25121a093a875a154a14381a251a9412150 box17503_14_gram1607_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543a25121a093a8a251a94121a09183a251 box17503_14_gram1607_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543 box17503_14_gram1607_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285 box17503_14_gram1607_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a2859285 box17503_14_gram1607_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a1 box17503_14_gram1607_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a190a150a1a251a04191a021a0a290 box17503_14_gram1607_run56_eq (box17503_14_gram1607_run64_eq))))))))

def box17503_14_gram1607 : Tree 11 := .close 65 0x905292a190a150a1a251a04191a021a0a290a980a94040989276a2859084905240a17251a04182a021a040989276a285928595439052725182a021a093a89276a285928597a17251a94182a021a091839543a25121a093a8a251a94121a09183a25121a093a875a154a14381a251a941215053a851a850a89384918484a1a381a081
private theorem box17503_14_gram1607_checked : box17503_14_gram1607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1606_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1607_run (by decide +kernel)

private def box17503_14_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1606_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a075a14381a251a941215091a851a850a8938484a1a381a081))).map Grid.toRows)
private def box17503_14_gram1608_run0 : Option (Grid 11) := box17503_14_gram1608_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1608_run0_eq : (box17503_14_gram1606_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a075a14381a251a941215091a851a850a8938484a1a381a081)) = box17503_14_gram1608_run0 := by decide +kernel

private def box17503_14_gram1608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1608_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a075a14381a251a941))).map Grid.toRows)
private def box17503_14_gram1608_run8 : Option (Grid 11) := box17503_14_gram1608_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1608_run8_eq : (box17503_14_gram1608_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a075a14381a251a941)) = box17503_14_gram1608_run8 := by decide +kernel

private def box17503_14_gram1608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1608_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8))).map Grid.toRows)
private def box17503_14_gram1608_run16 : Option (Grid 11) := box17503_14_gram1608_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1608_run16_eq : (box17503_14_gram1608_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a093a8)) = box17503_14_gram1608_run16 := by decide +kernel

private def box17503_14_gram1608_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1608_run16.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_14_gram1608_run24 : Option (Grid 11) := box17503_14_gram1608_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1608_run24_eq : (box17503_14_gram1608_run16.bind (run row17503Orientation.signs 1 0xa251)) = box17503_14_gram1608_run24 := by decide +kernel

private theorem box17503_14_gram1608_run : box17503_14_gram1606_right.bind (run row17503Orientation.signs 25 0xa25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a075a14381a251a941215091a851a850a8938484a1a381a081) = box17503_14_gram1608_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a075a14381a251a941215091a851a850a8938484a1a381a081 box17503_14_gram1608_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a075a14381a251a941 box17503_14_gram1608_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a25121a0a25121a093a8 box17503_14_gram1608_run16_eq (box17503_14_gram1608_run24_eq)))

private def box17503_14_gram1608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1608_run24 0 0 8 10 (-58890198315323) false).map Grid.toRows)
private def box17503_14_gram1608_left : Option (Grid 11) := box17503_14_gram1608_leftRows.map Grid.ofRows
private theorem box17503_14_gram1608_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1608_run24 0 0 8 10 (-58890198315323) false = box17503_14_gram1608_left := by decide +kernel

private def box17503_14_gram1608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1608_run24 0 0 8 10 (-58890198315323) true).map Grid.toRows)
private def box17503_14_gram1608_right : Option (Grid 11) := box17503_14_gram1608_rightRows.map Grid.ofRows
private theorem box17503_14_gram1608_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1608_run24 0 0 8 10 (-58890198315323) true = box17503_14_gram1608_right := by decide +kernel

private def box17503_14_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1608_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a093a89276a943954397a154a14381a2517251a941503121a095a893a853a891a851a850a8a2859184a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1609_run0 : Option (Grid 11) := box17503_14_gram1609_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1609_run0_eq : (box17503_14_gram1608_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a093a89276a943954397a154a14381a2517251a941503121a095a893a853a891a851a850a8a2859184a94384a140a1a381a08182a0)) = box17503_14_gram1609_run0 := by decide +kernel

private def box17503_14_gram1609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1609_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a093a89276a943954397a154a14381a2517251a941503121a095a893a853a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram1609_run8 : Option (Grid 11) := box17503_14_gram1609_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1609_run8_eq : (box17503_14_gram1609_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a093a89276a943954397a154a14381a2517251a941503121a095a893a853a891a851a850a8)) = box17503_14_gram1609_run8 := by decide +kernel

private def box17503_14_gram1609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1609_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a093a89276a943954397a154a14381a2517251a941))).map Grid.toRows)
private def box17503_14_gram1609_run16 : Option (Grid 11) := box17503_14_gram1609_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1609_run16_eq : (box17503_14_gram1609_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a093a89276a943954397a154a14381a2517251a941)) = box17503_14_gram1609_run16 := by decide +kernel

private def box17503_14_gram1609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1609_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a093a89276))).map Grid.toRows)
private def box17503_14_gram1609_run24 : Option (Grid 11) := box17503_14_gram1609_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1609_run24_eq : (box17503_14_gram1609_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a093a89276)) = box17503_14_gram1609_run24 := by decide +kernel

private theorem box17503_14_gram1609_run : box17503_14_gram1608_left.bind (run row17503Orientation.signs 32 0x80944093905292a1a25121a093a89276a943954397a154a14381a2517251a941503121a095a893a853a891a851a850a8a2859184a94384a140a1a381a08182a0) = box17503_14_gram1609_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x80944093905292a1a25121a093a89276a943954397a154a14381a2517251a941503121a095a893a853a891a851a850a8a2859184a94384a140a1a381a08182a0 box17503_14_gram1609_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x80944093905292a1a25121a093a89276a943954397a154a14381a2517251a941503121a095a893a853a891a851a850a8 box17503_14_gram1609_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x80944093905292a1a25121a093a89276a943954397a154a14381a2517251a941 box17503_14_gram1609_run16_eq (box17503_14_gram1609_run24_eq)))

def box17503_14_gram1609 : Tree 11 := .close 32 0x80944093905292a1a25121a093a89276a943954397a154a14381a2517251a941503121a095a893a853a891a851a850a8a2859184a94384a140a1a381a08182a0
private theorem box17503_14_gram1609_checked : box17503_14_gram1609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1608_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1609_run (by decide +kernel)

private def box17503_14_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1608_right.bind (run row17503Orientation.signs 8 0x8094905292769285954397a154a17251a94182a021a095a893a853a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1610_run0 : Option (Grid 11) := box17503_14_gram1610_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1610_run0_eq : (box17503_14_gram1608_right.bind (run row17503Orientation.signs 8 0x8094905292769285954397a154a17251a94182a021a095a893a853a851a850a89184a94384a140a1a381a081)) = box17503_14_gram1610_run0 := by decide +kernel

private def box17503_14_gram1610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1610_run0.bind (run row17503Orientation.signs 8 0x8094905292769285954397a154a17251a94182a021a095a893a853a8))).map Grid.toRows)
private def box17503_14_gram1610_run8 : Option (Grid 11) := box17503_14_gram1610_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1610_run8_eq : (box17503_14_gram1610_run0.bind (run row17503Orientation.signs 8 0x8094905292769285954397a154a17251a94182a021a095a893a853a8)) = box17503_14_gram1610_run8 := by decide +kernel

private def box17503_14_gram1610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1610_run8.bind (run row17503Orientation.signs 6 0x8094905292769285954397a1))).map Grid.toRows)
private def box17503_14_gram1610_run16 : Option (Grid 11) := box17503_14_gram1610_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1610_run16_eq : (box17503_14_gram1610_run8.bind (run row17503Orientation.signs 6 0x8094905292769285954397a1)) = box17503_14_gram1610_run16 := by decide +kernel

private theorem box17503_14_gram1610_run : box17503_14_gram1608_right.bind (run row17503Orientation.signs 22 0x8094905292769285954397a154a17251a94182a021a095a893a853a851a850a89184a94384a140a1a381a081) = box17503_14_gram1610_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094905292769285954397a154a17251a94182a021a095a893a853a851a850a89184a94384a140a1a381a081 box17503_14_gram1610_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292769285954397a154a17251a94182a021a095a893a853a8 box17503_14_gram1610_run8_eq (box17503_14_gram1610_run16_eq))

def box17503_14_gram1610 : Tree 11 := .close 22 0x8094905292769285954397a154a17251a94182a021a095a893a853a851a850a89184a94384a140a1a381a081
private theorem box17503_14_gram1610_checked : box17503_14_gram1610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1608_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1610_run (by decide +kernel)

def box17503_14_gram1608 : Tree 11 := .split 25 0xa25121a0a25121a0a25121a0a25121a093a8a25121a0a25121a075a14381a251a941215091a851a850a8938484a1a381a081 8 10 (-58890198315323) box17503_14_gram1609 box17503_14_gram1610
private theorem box17503_14_gram1608_checked : box17503_14_gram1608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1606_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1608_run box17503_14_gram1608_left_eq box17503_14_gram1608_right_eq box17503_14_gram1609_checked box17503_14_gram1610_checked

def box17503_14_gram1606 : Tree 11 := .split 6 0x903191a8938484a143818031 1 10 (108203419743134) box17503_14_gram1607 box17503_14_gram1608
private theorem box17503_14_gram1606_checked : box17503_14_gram1606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1602_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1606_run box17503_14_gram1606_left_eq box17503_14_gram1606_right_eq box17503_14_gram1607_checked box17503_14_gram1608_checked

def box17503_14_gram1602 : Tree 11 := .split 0 0x0 1 8 (188687280159868) box17503_14_gram1603 box17503_14_gram1606
private theorem box17503_14_gram1602_checked : box17503_14_gram1602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1588_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1602_run box17503_14_gram1602_left_eq box17503_14_gram1602_right_eq box17503_14_gram1603_checked box17503_14_gram1606_checked

def box17503_14_gram1588 : Tree 11 := .split 0 0x0 8 10 (-65054350993799) box17503_14_gram1589 box17503_14_gram1602
theorem box17503_14_gram1588_checked : box17503_14_gram1588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1587_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1588_run box17503_14_gram1588_left_eq box17503_14_gram1588_right_eq box17503_14_gram1589_checked box17503_14_gram1602_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

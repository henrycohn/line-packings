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
private theorem box17503_0_gram143_run : box17503_0_gram142_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram142_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram142_left

private def box17503_0_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram142_left 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram143_left : Option (Grid 11) := box17503_0_gram143_leftRows.map Grid.ofRows
private theorem box17503_0_gram143_left_eq : splitChild? row17503Orientation.signs box17503_0_gram142_left 0 0 8 10 (-116609310415178) false = box17503_0_gram143_left := by decide +kernel

private def box17503_0_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram142_left 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram143_right : Option (Grid 11) := box17503_0_gram143_rightRows.map Grid.ofRows
private theorem box17503_0_gram143_right_eq : splitChild? row17503Orientation.signs box17503_0_gram142_left 0 0 8 10 (-116609310415178) true = box17503_0_gram143_right := by decide +kernel

private def box17503_0_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram143_left.bind (run row17503Orientation.signs 3 0x53a882a5a285))).map Grid.toRows)
private def box17503_0_gram144_run0 : Option (Grid 11) := box17503_0_gram144_run0Rows.map Grid.ofRows
private theorem box17503_0_gram144_run0_eq : (box17503_0_gram143_left.bind (run row17503Orientation.signs 3 0x53a882a5a285)) = box17503_0_gram144_run0 := by decide +kernel

private theorem box17503_0_gram144_run : box17503_0_gram143_left.bind (run row17503Orientation.signs 3 0x53a882a5a285) = box17503_0_gram144_run0 :=
  box17503_0_gram144_run0_eq

private def box17503_0_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram144_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram144_left : Option (Grid 11) := box17503_0_gram144_leftRows.map Grid.ofRows
private theorem box17503_0_gram144_left_eq : splitChild? row17503Orientation.signs box17503_0_gram144_run0 0 0 1 8 (169508286910362) false = box17503_0_gram144_left := by decide +kernel

private def box17503_0_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram144_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram144_right : Option (Grid 11) := box17503_0_gram144_rightRows.map Grid.ofRows
private theorem box17503_0_gram144_right_eq : splitChild? row17503Orientation.signs box17503_0_gram144_run0 0 0 1 8 (169508286910362) true = box17503_0_gram144_right := by decide +kernel

private def box17503_0_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram144_left.bind (run row17503Orientation.signs 5 0x75a175a887a35183a381))).map Grid.toRows)
private def box17503_0_gram145_run0 : Option (Grid 11) := box17503_0_gram145_run0Rows.map Grid.ofRows
private theorem box17503_0_gram145_run0_eq : (box17503_0_gram144_left.bind (run row17503Orientation.signs 5 0x75a175a887a35183a381)) = box17503_0_gram145_run0 := by decide +kernel

private theorem box17503_0_gram145_run : box17503_0_gram144_left.bind (run row17503Orientation.signs 5 0x75a175a887a35183a381) = box17503_0_gram145_run0 :=
  box17503_0_gram145_run0_eq

private def box17503_0_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram145_run0 0 0 1 10 (51577403264202) false).map Grid.toRows)
private def box17503_0_gram145_left : Option (Grid 11) := box17503_0_gram145_leftRows.map Grid.ofRows
private theorem box17503_0_gram145_left_eq : splitChild? row17503Orientation.signs box17503_0_gram145_run0 0 0 1 10 (51577403264202) false = box17503_0_gram145_left := by decide +kernel

private def box17503_0_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram145_run0 0 0 1 10 (51577403264202) true).map Grid.toRows)
private def box17503_0_gram145_right : Option (Grid 11) := box17503_0_gram145_rightRows.map Grid.ofRows
private theorem box17503_0_gram145_right_eq : splitChild? row17503Orientation.signs box17503_0_gram145_run0 0 0 1 10 (51577403264202) true = box17503_0_gram145_right := by decide +kernel

private def box17503_0_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram145_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481a25151a85187a0879184708387a175a184a1a081))).map Grid.toRows)
private def box17503_0_gram146_run0 : Option (Grid 11) := box17503_0_gram146_run0Rows.map Grid.ofRows
private theorem box17503_0_gram146_run0_eq : (box17503_0_gram145_left.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481a25151a85187a0879184708387a175a184a1a081)) = box17503_0_gram146_run0 := by decide +kernel

private def box17503_0_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram146_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481a25151a8))).map Grid.toRows)
private def box17503_0_gram146_run8 : Option (Grid 11) := box17503_0_gram146_run8Rows.map Grid.ofRows
private theorem box17503_0_gram146_run8_eq : (box17503_0_gram146_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481a25151a8)) = box17503_0_gram146_run8 := by decide +kernel

private def box17503_0_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram146_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_0_gram146_run16 : Option (Grid 11) := box17503_0_gram146_run16Rows.map Grid.ofRows
private theorem box17503_0_gram146_run16_eq : (box17503_0_gram146_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_0_gram146_run16 := by decide +kernel

private theorem box17503_0_gram146_run : box17503_0_gram145_left.bind (run row17503Orientation.signs 18 0xa21021a99276a97474a172a197817481a25151a85187a0879184708387a175a184a1a081) = box17503_0_gram146_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a97474a172a197817481a25151a85187a0879184708387a175a184a1a081 box17503_0_gram146_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a97474a172a197817481a25151a8 box17503_0_gram146_run8_eq (box17503_0_gram146_run16_eq))

def box17503_0_gram146 : Tree 11 := .close 18 0xa21021a99276a97474a172a197817481a25151a85187a0879184708387a175a184a1a081
private theorem box17503_0_gram146_checked : box17503_0_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram145_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram146_run (by decide +kernel)

private def box17503_0_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram145_right.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a94298927697a49384a97474a154a172a1978174814381a25151a85187918487a184a1))).map Grid.toRows)
private def box17503_0_gram147_run0 : Option (Grid 11) := box17503_0_gram147_run0Rows.map Grid.ofRows
private theorem box17503_0_gram147_run0_eq : (box17503_0_gram145_right.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a94298927697a49384a97474a154a172a1978174814381a25151a85187918487a184a1)) = box17503_0_gram147_run0 := by decide +kernel

private def box17503_0_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram147_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a94298927697a49384a97474a154a172a19781))).map Grid.toRows)
private def box17503_0_gram147_run8 : Option (Grid 11) := box17503_0_gram147_run8Rows.map Grid.ofRows
private theorem box17503_0_gram147_run8_eq : (box17503_0_gram147_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a94298927697a49384a97474a154a172a19781)) = box17503_0_gram147_run8 := by decide +kernel

private def box17503_0_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram147_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a94298))).map Grid.toRows)
private def box17503_0_gram147_run16 : Option (Grid 11) := box17503_0_gram147_run16Rows.map Grid.ofRows
private theorem box17503_0_gram147_run16_eq : (box17503_0_gram147_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a94298)) = box17503_0_gram147_run16 := by decide +kernel

private def box17503_0_gram147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram147_run16.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_0_gram147_run24 : Option (Grid 11) := box17503_0_gram147_run24Rows.map Grid.ofRows
private theorem box17503_0_gram147_run24_eq : (box17503_0_gram147_run16.bind (run row17503Orientation.signs 1 0x9183)) = box17503_0_gram147_run24 := by decide +kernel

private theorem box17503_0_gram147_run : box17503_0_gram145_right.bind (run row17503Orientation.signs 25 0x9183934242a1a25142512130321021a94298927697a49384a97474a154a172a1978174814381a25151a85187918487a184a1) = box17503_0_gram147_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9183934242a1a25142512130321021a94298927697a49384a97474a154a172a1978174814381a25151a85187918487a184a1 box17503_0_gram147_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9183934242a1a25142512130321021a94298927697a49384a97474a154a172a19781 box17503_0_gram147_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9183934242a1a25142512130321021a94298 box17503_0_gram147_run16_eq (box17503_0_gram147_run24_eq)))

def box17503_0_gram147 : Tree 11 := .close 25 0x9183934242a1a25142512130321021a94298927697a49384a97474a154a172a1978174814381a25151a85187918487a184a1
private theorem box17503_0_gram147_checked : box17503_0_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram145_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram147_run (by decide +kernel)

def box17503_0_gram145 : Tree 11 := .split 5 0x75a175a887a35183a381 1 10 (51577403264202) box17503_0_gram146 box17503_0_gram147
private theorem box17503_0_gram145_checked : box17503_0_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram144_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram145_run box17503_0_gram145_left_eq box17503_0_gram145_right_eq box17503_0_gram146_checked box17503_0_gram147_checked

private def box17503_0_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram144_right.bind (run row17503Orientation.signs 4 0xa341438184318031))).map Grid.toRows)
private def box17503_0_gram148_run0 : Option (Grid 11) := box17503_0_gram148_run0Rows.map Grid.ofRows
private theorem box17503_0_gram148_run0_eq : (box17503_0_gram144_right.bind (run row17503Orientation.signs 4 0xa341438184318031)) = box17503_0_gram148_run0 := by decide +kernel

private theorem box17503_0_gram148_run : box17503_0_gram144_right.bind (run row17503Orientation.signs 4 0xa341438184318031) = box17503_0_gram148_run0 :=
  box17503_0_gram148_run0_eq

private def box17503_0_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram148_run0 0 0 1 10 (51577403264202) false).map Grid.toRows)
private def box17503_0_gram148_left : Option (Grid 11) := box17503_0_gram148_leftRows.map Grid.ofRows
private theorem box17503_0_gram148_left_eq : splitChild? row17503Orientation.signs box17503_0_gram148_run0 0 0 1 10 (51577403264202) false = box17503_0_gram148_left := by decide +kernel

private def box17503_0_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram148_run0 0 0 1 10 (51577403264202) true).map Grid.toRows)
private def box17503_0_gram148_right : Option (Grid 11) := box17503_0_gram148_rightRows.map Grid.ofRows
private theorem box17503_0_gram148_right_eq : splitChild? row17503Orientation.signs box17503_0_gram148_run0 0 0 1 10 (51577403264202) true = box17503_0_gram148_right := by decide +kernel

private def box17503_0_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram148_left.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_0_gram149_run0 : Option (Grid 11) := box17503_0_gram149_run0Rows.map Grid.ofRows
private theorem box17503_0_gram149_run0_eq : (box17503_0_gram148_left.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_0_gram149_run0 := by decide +kernel

private theorem box17503_0_gram149_run : box17503_0_gram148_left.bind (run row17503Orientation.signs 2 0xa0414031) = box17503_0_gram149_run0 :=
  box17503_0_gram149_run0_eq

private def box17503_0_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram149_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram149_left : Option (Grid 11) := box17503_0_gram149_leftRows.map Grid.ofRows
private theorem box17503_0_gram149_left_eq : splitChild? row17503Orientation.signs box17503_0_gram149_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram149_left := by decide +kernel

private def box17503_0_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram149_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram149_right : Option (Grid 11) := box17503_0_gram149_rightRows.map Grid.ofRows
private theorem box17503_0_gram149_right_eq : splitChild? row17503Orientation.signs box17503_0_gram149_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram149_right := by decide +kernel

private def box17503_0_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram149_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a950a89276a98597a4954374a154a172a17451a251a041403151a871a49384745375a154a14381512053a851a850a8918484a1a081))).map Grid.toRows)
private def box17503_0_gram150_run0 : Option (Grid 11) := box17503_0_gram150_run0Rows.map Grid.ofRows
private theorem box17503_0_gram150_run0_eq : (box17503_0_gram149_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a950a89276a98597a4954374a154a172a17451a251a041403151a871a49384745375a154a14381512053a851a850a8918484a1a081)) = box17503_0_gram150_run0 := by decide +kernel

private def box17503_0_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram150_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a950a89276a98597a4954374a154a172a17451a251a041403151a871a49384745375a154a1))).map Grid.toRows)
private def box17503_0_gram150_run8 : Option (Grid 11) := box17503_0_gram150_run8Rows.map Grid.ofRows
private theorem box17503_0_gram150_run8_eq : (box17503_0_gram150_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a950a89276a98597a4954374a154a172a17451a251a041403151a871a49384745375a154a1)) = box17503_0_gram150_run8 := by decide +kernel

private def box17503_0_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram150_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a950a89276a98597a4954374a154a172a17451a251))).map Grid.toRows)
private def box17503_0_gram150_run16 : Option (Grid 11) := box17503_0_gram150_run16Rows.map Grid.ofRows
private theorem box17503_0_gram150_run16_eq : (box17503_0_gram150_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a950a89276a98597a4954374a154a172a17451a251)) = box17503_0_gram150_run16 := by decide +kernel

private def box17503_0_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram150_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a950a89276))).map Grid.toRows)
private def box17503_0_gram150_run24 : Option (Grid 11) := box17503_0_gram150_run24Rows.map Grid.ofRows
private theorem box17503_0_gram150_run24_eq : (box17503_0_gram150_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a950a89276)) = box17503_0_gram150_run24 := by decide +kernel

private def box17503_0_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram150_run24.bind (run row17503Orientation.signs 3 0x976297a192a1))).map Grid.toRows)
private def box17503_0_gram150_run32 : Option (Grid 11) := box17503_0_gram150_run32Rows.map Grid.ofRows
private theorem box17503_0_gram150_run32_eq : (box17503_0_gram150_run24.bind (run row17503Orientation.signs 3 0x976297a192a1)) = box17503_0_gram150_run32 := by decide +kernel

private theorem box17503_0_gram150_run : box17503_0_gram149_left.bind (run row17503Orientation.signs 35 0x976297a192a172a1a251a92121a0512021a950a89276a98597a4954374a154a172a17451a251a041403151a871a49384745375a154a14381512053a851a850a8918484a1a081) = box17503_0_gram150_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x976297a192a172a1a251a92121a0512021a950a89276a98597a4954374a154a172a17451a251a041403151a871a49384745375a154a14381512053a851a850a8918484a1a081 box17503_0_gram150_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x976297a192a172a1a251a92121a0512021a950a89276a98597a4954374a154a172a17451a251a041403151a871a49384745375a154a1 box17503_0_gram150_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x976297a192a172a1a251a92121a0512021a950a89276a98597a4954374a154a172a17451a251 box17503_0_gram150_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x976297a192a172a1a251a92121a0512021a950a89276 box17503_0_gram150_run24_eq (box17503_0_gram150_run32_eq))))

def box17503_0_gram150 : Tree 11 := .close 35 0x976297a192a172a1a251a92121a0512021a950a89276a98597a4954374a154a172a17451a251a041403151a871a49384745375a154a14381512053a851a850a8918484a1a081
private theorem box17503_0_gram150_checked : box17503_0_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram149_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram150_run (by decide +kernel)

private def box17503_0_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram149_right.bind (run row17503Orientation.signs 8 0x512021a951875087927697a4a97475a174a172a19781a25151a871a487a17481512050a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram151_run0 : Option (Grid 11) := box17503_0_gram151_run0Rows.map Grid.ofRows
private theorem box17503_0_gram151_run0_eq : (box17503_0_gram149_right.bind (run row17503Orientation.signs 8 0x512021a951875087927697a4a97475a174a172a19781a25151a871a487a17481512050a8918487a384a1a381a081)) = box17503_0_gram151_run0 := by decide +kernel

private def box17503_0_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram151_run0.bind (run row17503Orientation.signs 8 0x512021a951875087927697a4a97475a174a172a19781a25151a871a487a1))).map Grid.toRows)
private def box17503_0_gram151_run8 : Option (Grid 11) := box17503_0_gram151_run8Rows.map Grid.ofRows
private theorem box17503_0_gram151_run8_eq : (box17503_0_gram151_run0.bind (run row17503Orientation.signs 8 0x512021a951875087927697a4a97475a174a172a19781a25151a871a487a1)) = box17503_0_gram151_run8 := by decide +kernel

private def box17503_0_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram151_run8.bind (run row17503Orientation.signs 7 0x512021a951875087927697a4a974))).map Grid.toRows)
private def box17503_0_gram151_run16 : Option (Grid 11) := box17503_0_gram151_run16Rows.map Grid.ofRows
private theorem box17503_0_gram151_run16_eq : (box17503_0_gram151_run8.bind (run row17503Orientation.signs 7 0x512021a951875087927697a4a974)) = box17503_0_gram151_run16 := by decide +kernel

private theorem box17503_0_gram151_run : box17503_0_gram149_right.bind (run row17503Orientation.signs 23 0x512021a951875087927697a4a97475a174a172a19781a25151a871a487a17481512050a8918487a384a1a381a081) = box17503_0_gram151_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x512021a951875087927697a4a97475a174a172a19781a25151a871a487a17481512050a8918487a384a1a381a081 box17503_0_gram151_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x512021a951875087927697a4a97475a174a172a19781a25151a871a487a1 box17503_0_gram151_run8_eq (box17503_0_gram151_run16_eq))

def box17503_0_gram151 : Tree 11 := .close 23 0x512021a951875087927697a4a97475a174a172a19781a25151a871a487a17481512050a8918487a384a1a381a081
private theorem box17503_0_gram151_checked : box17503_0_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram149_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram151_run (by decide +kernel)

def box17503_0_gram149 : Tree 11 := .split 2 0xa0414031 8 10 (-129615691845373) box17503_0_gram150 box17503_0_gram151
private theorem box17503_0_gram149_checked : box17503_0_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram148_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram149_run box17503_0_gram149_left_eq box17503_0_gram149_right_eq box17503_0_gram150_checked box17503_0_gram151_checked

private def box17503_0_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram148_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a081))).map Grid.toRows)
private def box17503_0_gram152_run0 : Option (Grid 11) := box17503_0_gram152_run0Rows.map Grid.ofRows
private theorem box17503_0_gram152_run0_eq : (box17503_0_gram148_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a081)) = box17503_0_gram152_run0 := by decide +kernel

private theorem box17503_0_gram152_run : box17503_0_gram148_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a081) = box17503_0_gram152_run0 :=
  box17503_0_gram152_run0_eq

private def box17503_0_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram152_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram152_left : Option (Grid 11) := box17503_0_gram152_leftRows.map Grid.ofRows
private theorem box17503_0_gram152_left_eq : splitChild? row17503Orientation.signs box17503_0_gram152_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram152_left := by decide +kernel

private def box17503_0_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram152_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram152_right : Option (Grid 11) := box17503_0_gram152_rightRows.map Grid.ofRows
private theorem box17503_0_gram152_right_eq : splitChild? row17503Orientation.signs box17503_0_gram152_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram152_right := by decide +kernel

private def box17503_0_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram152_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a121a064a771a4a97497a174a1a041403171a4745375a154a14381a9419041512053a891a851a850a8a28584a140a1a081))).map Grid.toRows)
private def box17503_0_gram153_run0 : Option (Grid 11) := box17503_0_gram153_run0Rows.map Grid.ofRows
private theorem box17503_0_gram153_run0_eq : (box17503_0_gram152_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a121a064a771a4a97497a174a1a041403171a4745375a154a14381a9419041512053a891a851a850a8a28584a140a1a081)) = box17503_0_gram153_run0 := by decide +kernel

private def box17503_0_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram153_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a121a064a771a4a97497a174a1a041403171a4745375a154a14381a94190415120))).map Grid.toRows)
private def box17503_0_gram153_run8 : Option (Grid 11) := box17503_0_gram153_run8Rows.map Grid.ofRows
private theorem box17503_0_gram153_run8_eq : (box17503_0_gram153_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a121a064a771a4a97497a174a1a041403171a4745375a154a14381a94190415120)) = box17503_0_gram153_run8 := by decide +kernel

private def box17503_0_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram153_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a121a064a771a4a97497a174a1a0414031))).map Grid.toRows)
private def box17503_0_gram153_run16 : Option (Grid 11) := box17503_0_gram153_run16Rows.map Grid.ofRows
private theorem box17503_0_gram153_run16_eq : (box17503_0_gram153_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a121a064a771a4a97497a174a1a0414031)) = box17503_0_gram153_run16 := by decide +kernel

private def box17503_0_gram153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram153_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a1))).map Grid.toRows)
private def box17503_0_gram153_run24 : Option (Grid 11) := box17503_0_gram153_run24Rows.map Grid.ofRows
private theorem box17503_0_gram153_run24_eq : (box17503_0_gram153_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a1)) = box17503_0_gram153_run24 := by decide +kernel

private def box17503_0_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram153_run24.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a6716571213051203210))).map Grid.toRows)
private def box17503_0_gram153_run32 : Option (Grid 11) := box17503_0_gram153_run32Rows.map Grid.ofRows
private theorem box17503_0_gram153_run32_eq : (box17503_0_gram153_run24.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a6716571213051203210)) = box17503_0_gram153_run32 := by decide +kernel

private def box17503_0_gram153_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram153_run32.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a8a0969276a97490626052))).map Grid.toRows)
private def box17503_0_gram153_run40 : Option (Grid 11) := box17503_0_gram153_run40Rows.map Grid.ofRows
private theorem box17503_0_gram153_run40_eq : (box17503_0_gram153_run32.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950a8a0969276a97490626052)) = box17503_0_gram153_run40 := by decide +kernel

private def box17503_0_gram153_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram153_run40.bind (run row17503Orientation.signs 3 0xa25121a05120))).map Grid.toRows)
private def box17503_0_gram153_run48 : Option (Grid 11) := box17503_0_gram153_run48Rows.map Grid.ofRows
private theorem box17503_0_gram153_run48_eq : (box17503_0_gram153_run40.bind (run row17503Orientation.signs 3 0xa25121a05120)) = box17503_0_gram153_run48 := by decide +kernel

private theorem box17503_0_gram153_run : box17503_0_gram152_left.bind (run row17503Orientation.signs 51 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a121a064a771a4a97497a174a1a041403171a4745375a154a14381a9419041512053a891a851a850a8a28584a140a1a081) = box17503_0_gram153_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a121a064a771a4a97497a174a1a041403171a4745375a154a14381a9419041512053a891a851a850a8a28584a140a1a081 box17503_0_gram153_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a121a064a771a4a97497a174a1a041403171a4745375a154a14381a94190415120 box17503_0_gram153_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a121a064a771a4a97497a174a1a0414031 box17503_0_gram153_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a1 box17503_0_gram153_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a6716571213051203210 box17503_0_gram153_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a05120a21021a950a8a0969276a97490626052 box17503_0_gram153_run40_eq (box17503_0_gram153_run48_eq))))))

def box17503_0_gram153 : Tree 11 := .close 51 0xa25121a05120a21021a950a8a0969276a9749062605297a172a190a1a671657121305120321021a992766194a974a67497a174a172a121a064a771a4a97497a174a1a041403171a4745375a154a14381a9419041512053a891a851a850a8a28584a140a1a081
private theorem box17503_0_gram153_checked : box17503_0_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram152_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram153_run (by decide +kernel)

private def box17503_0_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram152_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_0_gram154_run0 : Option (Grid 11) := box17503_0_gram154_run0Rows.map Grid.ofRows
private theorem box17503_0_gram154_run0_eq : (box17503_0_gram152_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_0_gram154_run0 := by decide +kernel

private theorem box17503_0_gram154_run : box17503_0_gram152_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_0_gram154_run0 :=
  box17503_0_gram154_run0_eq

private def box17503_0_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram154_run0 0 0 1 8 (182077942953354) false).map Grid.toRows)
private def box17503_0_gram154_left : Option (Grid 11) := box17503_0_gram154_leftRows.map Grid.ofRows
private theorem box17503_0_gram154_left_eq : splitChild? row17503Orientation.signs box17503_0_gram154_run0 0 0 1 8 (182077942953354) false = box17503_0_gram154_left := by decide +kernel

private def box17503_0_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram154_run0 0 0 1 8 (182077942953354) true).map Grid.toRows)
private def box17503_0_gram154_right : Option (Grid 11) := box17503_0_gram154_rightRows.map Grid.ofRows
private theorem box17503_0_gram154_right_eq : splitChild? row17503Orientation.signs box17503_0_gram154_run0 0 0 1 8 (182077942953354) true = box17503_0_gram154_right := by decide +kernel

private def box17503_0_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram154_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a25151a8918484a1))).map Grid.toRows)
private def box17503_0_gram155_run0 : Option (Grid 11) := box17503_0_gram155_run0Rows.map Grid.ofRows
private theorem box17503_0_gram155_run0_eq : (box17503_0_gram154_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a25151a8918484a1)) = box17503_0_gram155_run0 := by decide +kernel

private def box17503_0_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram155_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_0_gram155_run8 : Option (Grid 11) := box17503_0_gram155_run8Rows.map Grid.ofRows
private theorem box17503_0_gram155_run8_eq : (box17503_0_gram155_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_0_gram155_run8 := by decide +kernel

private theorem box17503_0_gram155_run : box17503_0_gram154_left.bind (run row17503Orientation.signs 9 0x927697a192a172a1a981a25151a8918484a1) = box17503_0_gram155_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a172a1a981a25151a8918484a1 box17503_0_gram155_run0_eq (box17503_0_gram155_run8_eq)

def box17503_0_gram155 : Tree 11 := .close 9 0x927697a192a172a1a981a25151a8918484a1
private theorem box17503_0_gram155_checked : box17503_0_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram154_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram155_run (by decide +kernel)

private def box17503_0_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram154_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a94121a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_0_gram156_run0 : Option (Grid 11) := box17503_0_gram156_run0Rows.map Grid.ofRows
private theorem box17503_0_gram156_run0_eq : (box17503_0_gram154_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a251a94121a051a8918484a1a0818031)) = box17503_0_gram156_run0 := by decide +kernel

private def box17503_0_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram156_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1))).map Grid.toRows)
private def box17503_0_gram156_run8 : Option (Grid 11) := box17503_0_gram156_run8Rows.map Grid.ofRows
private theorem box17503_0_gram156_run8_eq : (box17503_0_gram156_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1)) = box17503_0_gram156_run8 := by decide +kernel

private theorem box17503_0_gram156_run : box17503_0_gram154_right.bind (run row17503Orientation.signs 13 0x9276976297a192a172a1a251a94121a051a8918484a1a0818031) = box17503_0_gram156_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9276976297a192a172a1a251a94121a051a8918484a1a0818031 box17503_0_gram156_run0_eq (box17503_0_gram156_run8_eq)

def box17503_0_gram156 : Tree 11 := .close 13 0x9276976297a192a172a1a251a94121a051a8918484a1a0818031
private theorem box17503_0_gram156_checked : box17503_0_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram154_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram156_run (by decide +kernel)

def box17503_0_gram154 : Tree 11 := .split 2 0x512050a8 1 8 (182077942953354) box17503_0_gram155 box17503_0_gram156
private theorem box17503_0_gram154_checked : box17503_0_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram152_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram154_run box17503_0_gram154_left_eq box17503_0_gram154_right_eq box17503_0_gram155_checked box17503_0_gram156_checked

def box17503_0_gram152 : Tree 11 := .split 5 0xa0414031438184a1a081 8 10 (-129615691845373) box17503_0_gram153 box17503_0_gram154
private theorem box17503_0_gram152_checked : box17503_0_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram148_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram152_run box17503_0_gram152_left_eq box17503_0_gram152_right_eq box17503_0_gram153_checked box17503_0_gram154_checked

def box17503_0_gram148 : Tree 11 := .split 4 0xa341438184318031 1 10 (51577403264202) box17503_0_gram149 box17503_0_gram152
private theorem box17503_0_gram148_checked : box17503_0_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram144_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram148_run box17503_0_gram148_left_eq box17503_0_gram148_right_eq box17503_0_gram149_checked box17503_0_gram152_checked

def box17503_0_gram144 : Tree 11 := .split 3 0x53a882a5a285 1 8 (169508286910362) box17503_0_gram145 box17503_0_gram148
private theorem box17503_0_gram144_checked : box17503_0_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram143_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram144_run box17503_0_gram144_left_eq box17503_0_gram144_right_eq box17503_0_gram145_checked box17503_0_gram148_checked

private theorem box17503_0_gram157_run : box17503_0_gram143_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram143_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram143_right

private def box17503_0_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram143_right 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram157_left : Option (Grid 11) := box17503_0_gram157_leftRows.map Grid.ofRows
private theorem box17503_0_gram157_left_eq : splitChild? row17503Orientation.signs box17503_0_gram143_right 0 0 1 8 (169508286910362) false = box17503_0_gram157_left := by decide +kernel

private def box17503_0_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram143_right 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram157_right : Option (Grid 11) := box17503_0_gram157_rightRows.map Grid.ofRows
private theorem box17503_0_gram157_right_eq : splitChild? row17503Orientation.signs box17503_0_gram143_right 0 0 1 8 (169508286910362) true = box17503_0_gram157_right := by decide +kernel

private def box17503_0_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram157_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a182a19781a25151a85187a08771a47083a07387a1748175a887a384a1a381))).map Grid.toRows)
private def box17503_0_gram158_run0 : Option (Grid 11) := box17503_0_gram158_run0Rows.map Grid.ofRows
private theorem box17503_0_gram158_run0_eq : (box17503_0_gram157_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a182a19781a25151a85187a08771a47083a07387a1748175a887a384a1a381)) = box17503_0_gram158_run0 := by decide +kernel

private def box17503_0_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram158_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a182a19781a25151a85187a08771a4))).map Grid.toRows)
private def box17503_0_gram158_run8 : Option (Grid 11) := box17503_0_gram158_run8Rows.map Grid.ofRows
private theorem box17503_0_gram158_run8_eq : (box17503_0_gram158_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a182a19781a25151a85187a08771a4)) = box17503_0_gram158_run8 := by decide +kernel

private def box17503_0_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram158_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a2857285a97475a1))).map Grid.toRows)
private def box17503_0_gram158_run16 : Option (Grid 11) := box17503_0_gram158_run16Rows.map Grid.ofRows
private theorem box17503_0_gram158_run16_eq : (box17503_0_gram158_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a2857285a97475a1)) = box17503_0_gram158_run16 := by decide +kernel

private theorem box17503_0_gram158_run : box17503_0_gram157_left.bind (run row17503Orientation.signs 23 0xa21021a99276a2857285a97475a174a182a19781a25151a85187a08771a47083a07387a1748175a887a384a1a381) = box17503_0_gram158_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a2857285a97475a174a182a19781a25151a85187a08771a47083a07387a1748175a887a384a1a381 box17503_0_gram158_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a2857285a97475a174a182a19781a25151a85187a08771a4 box17503_0_gram158_run8_eq (box17503_0_gram158_run16_eq))

def box17503_0_gram158 : Tree 11 := .close 23 0xa21021a99276a2857285a97475a174a182a19781a25151a85187a08771a47083a07387a1748175a887a384a1a381
private theorem box17503_0_gram158_checked : box17503_0_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram157_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram158_run (by decide +kernel)

private def box17503_0_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram157_right.bind (run row17503Orientation.signs 8 0x40315183438175a853a884a1a38184318031))).map Grid.toRows)
private def box17503_0_gram159_run0 : Option (Grid 11) := box17503_0_gram159_run0Rows.map Grid.ofRows
private theorem box17503_0_gram159_run0_eq : (box17503_0_gram157_right.bind (run row17503Orientation.signs 8 0x40315183438175a853a884a1a38184318031)) = box17503_0_gram159_run0 := by decide +kernel

private def box17503_0_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram159_run0.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_0_gram159_run8 : Option (Grid 11) := box17503_0_gram159_run8Rows.map Grid.ofRows
private theorem box17503_0_gram159_run8_eq : (box17503_0_gram159_run0.bind (run row17503Orientation.signs 1 0x4031)) = box17503_0_gram159_run8 := by decide +kernel

private theorem box17503_0_gram159_run : box17503_0_gram157_right.bind (run row17503Orientation.signs 9 0x40315183438175a853a884a1a38184318031) = box17503_0_gram159_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x40315183438175a853a884a1a38184318031 box17503_0_gram159_run0_eq (box17503_0_gram159_run8_eq)

private def box17503_0_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram159_run8 0 0 1 10 (51577403264202) false).map Grid.toRows)
private def box17503_0_gram159_left : Option (Grid 11) := box17503_0_gram159_leftRows.map Grid.ofRows
private theorem box17503_0_gram159_left_eq : splitChild? row17503Orientation.signs box17503_0_gram159_run8 0 0 1 10 (51577403264202) false = box17503_0_gram159_left := by decide +kernel

private def box17503_0_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram159_run8 0 0 1 10 (51577403264202) true).map Grid.toRows)
private def box17503_0_gram159_right : Option (Grid 11) := box17503_0_gram159_rightRows.map Grid.ofRows
private theorem box17503_0_gram159_right_eq : splitChild? row17503Orientation.signs box17503_0_gram159_run8 0 0 1 10 (51577403264202) true = box17503_0_gram159_right := by decide +kernel

private def box17503_0_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram159_left.bind (run row17503Orientation.signs 8 0x21a77296978592a4a974954375a174a154a142a197817451a251425121a05187a0879384918387a175a154a14381a25151a85187938487a375a184a1a381a081a041))).map Grid.toRows)
private def box17503_0_gram160_run0 : Option (Grid 11) := box17503_0_gram160_run0Rows.map Grid.ofRows
private theorem box17503_0_gram160_run0_eq : (box17503_0_gram159_left.bind (run row17503Orientation.signs 8 0x21a77296978592a4a974954375a174a154a142a197817451a251425121a05187a0879384918387a175a154a14381a25151a85187938487a375a184a1a381a081a041)) = box17503_0_gram160_run0 := by decide +kernel

private def box17503_0_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram160_run0.bind (run row17503Orientation.signs 8 0x21a77296978592a4a974954375a174a154a142a197817451a251425121a05187a0879384918387a175a154a14381a25151a8))).map Grid.toRows)
private def box17503_0_gram160_run8 : Option (Grid 11) := box17503_0_gram160_run8Rows.map Grid.ofRows
private theorem box17503_0_gram160_run8_eq : (box17503_0_gram160_run0.bind (run row17503Orientation.signs 8 0x21a77296978592a4a974954375a174a154a142a197817451a251425121a05187a0879384918387a175a154a14381a25151a8)) = box17503_0_gram160_run8 := by decide +kernel

private def box17503_0_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram160_run8.bind (run row17503Orientation.signs 8 0x21a77296978592a4a974954375a174a154a142a197817451a251425121a05187a087))).map Grid.toRows)
private def box17503_0_gram160_run16 : Option (Grid 11) := box17503_0_gram160_run16Rows.map Grid.ofRows
private theorem box17503_0_gram160_run16_eq : (box17503_0_gram160_run8.bind (run row17503Orientation.signs 8 0x21a77296978592a4a974954375a174a154a142a197817451a251425121a05187a087)) = box17503_0_gram160_run16 := by decide +kernel

private def box17503_0_gram160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram160_run16.bind (run row17503Orientation.signs 8 0x21a77296978592a4a974954375a174a154a1))).map Grid.toRows)
private def box17503_0_gram160_run24 : Option (Grid 11) := box17503_0_gram160_run24Rows.map Grid.ofRows
private theorem box17503_0_gram160_run24_eq : (box17503_0_gram160_run16.bind (run row17503Orientation.signs 8 0x21a77296978592a4a974954375a174a154a1)) = box17503_0_gram160_run24 := by decide +kernel

private def box17503_0_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram160_run24.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_0_gram160_run32 : Option (Grid 11) := box17503_0_gram160_run32Rows.map Grid.ofRows
private theorem box17503_0_gram160_run32_eq : (box17503_0_gram160_run24.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_0_gram160_run32 := by decide +kernel

private theorem box17503_0_gram160_run : box17503_0_gram159_left.bind (run row17503Orientation.signs 33 0x21a77296978592a4a974954375a174a154a142a197817451a251425121a05187a0879384918387a175a154a14381a25151a85187938487a375a184a1a381a081a041) = box17503_0_gram160_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21a77296978592a4a974954375a174a154a142a197817451a251425121a05187a0879384918387a175a154a14381a25151a85187938487a375a184a1a381a081a041 box17503_0_gram160_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21a77296978592a4a974954375a174a154a142a197817451a251425121a05187a0879384918387a175a154a14381a25151a8 box17503_0_gram160_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296978592a4a974954375a174a154a142a197817451a251425121a05187a087 box17503_0_gram160_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296978592a4a974954375a174a154a1 box17503_0_gram160_run24_eq (box17503_0_gram160_run32_eq))))

def box17503_0_gram160 : Tree 11 := .close 33 0x21a77296978592a4a974954375a174a154a142a197817451a251425121a05187a0879384918387a175a154a14381a25151a85187938487a375a184a1a381a081a041
private theorem box17503_0_gram160_checked : box17503_0_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram159_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram160_run (by decide +kernel)

private def box17503_0_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram159_right.bind (run row17503Orientation.signs 8 0x918375a1a04140319384438151a884a1))).map Grid.toRows)
private def box17503_0_gram161_run0 : Option (Grid 11) := box17503_0_gram161_run0Rows.map Grid.ofRows
private theorem box17503_0_gram161_run0_eq : (box17503_0_gram159_right.bind (run row17503Orientation.signs 8 0x918375a1a04140319384438151a884a1)) = box17503_0_gram161_run0 := by decide +kernel

private theorem box17503_0_gram161_run : box17503_0_gram159_right.bind (run row17503Orientation.signs 8 0x918375a1a04140319384438151a884a1) = box17503_0_gram161_run0 :=
  box17503_0_gram161_run0_eq

private def box17503_0_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram161_run0 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram161_left : Option (Grid 11) := box17503_0_gram161_leftRows.map Grid.ofRows
private theorem box17503_0_gram161_left_eq : splitChild? row17503Orientation.signs box17503_0_gram161_run0 0 0 8 10 (-103602928984983) false = box17503_0_gram161_left := by decide +kernel

private def box17503_0_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram161_run0 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram161_right : Option (Grid 11) := box17503_0_gram161_rightRows.map Grid.ofRows
private theorem box17503_0_gram161_right_eq : splitChild? row17503Orientation.signs box17503_0_gram161_run0 0 0 8 10 (-103602928984983) true = box17503_0_gram161_right := by decide +kernel

private def box17503_0_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram161_left.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a94298927682a5a9859785954375a154a1a251725175a851a85187a087938487a1438153a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram162_run0 : Option (Grid 11) := box17503_0_gram162_run0Rows.map Grid.ofRows
private theorem box17503_0_gram162_run0_eq : (box17503_0_gram161_left.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a94298927682a5a9859785954375a154a1a251725175a851a85187a087938487a1438153a8918487a384a1a381a081)) = box17503_0_gram162_run0 := by decide +kernel

private def box17503_0_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram162_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a94298927682a5a9859785954375a154a1a251725175a851a85187a0879384))).map Grid.toRows)
private def box17503_0_gram162_run8 : Option (Grid 11) := box17503_0_gram162_run8Rows.map Grid.ofRows
private theorem box17503_0_gram162_run8_eq : (box17503_0_gram162_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a94298927682a5a9859785954375a154a1a251725175a851a85187a0879384)) = box17503_0_gram162_run8 := by decide +kernel

private def box17503_0_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram162_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a94298927682a5a9859785954375a1))).map Grid.toRows)
private def box17503_0_gram162_run16 : Option (Grid 11) := box17503_0_gram162_run16Rows.map Grid.ofRows
private theorem box17503_0_gram162_run16_eq : (box17503_0_gram162_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a0321021a94298927682a5a9859785954375a1)) = box17503_0_gram162_run16 := by decide +kernel

private def box17503_0_gram162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram162_run16.bind (run row17503Orientation.signs 7 0x439292a142a1a251425121a03210))).map Grid.toRows)
private def box17503_0_gram162_run24 : Option (Grid 11) := box17503_0_gram162_run24Rows.map Grid.ofRows
private theorem box17503_0_gram162_run24_eq : (box17503_0_gram162_run16.bind (run row17503Orientation.signs 7 0x439292a142a1a251425121a03210)) = box17503_0_gram162_run24 := by decide +kernel

private theorem box17503_0_gram162_run : box17503_0_gram161_left.bind (run row17503Orientation.signs 31 0x439292a142a1a251425121a0321021a94298927682a5a9859785954375a154a1a251725175a851a85187a087938487a1438153a8918487a384a1a381a081) = box17503_0_gram162_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x439292a142a1a251425121a0321021a94298927682a5a9859785954375a154a1a251725175a851a85187a087938487a1438153a8918487a384a1a381a081 box17503_0_gram162_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x439292a142a1a251425121a0321021a94298927682a5a9859785954375a154a1a251725175a851a85187a0879384 box17503_0_gram162_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x439292a142a1a251425121a0321021a94298927682a5a9859785954375a1 box17503_0_gram162_run16_eq (box17503_0_gram162_run24_eq)))

def box17503_0_gram162 : Tree 11 := .close 31 0x439292a142a1a251425121a0321021a94298927682a5a9859785954375a154a1a251725175a851a85187a087938487a1438153a8918487a384a1a381a081
private theorem box17503_0_gram162_checked : box17503_0_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram161_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram162_run (by decide +kernel)

private def box17503_0_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram161_right.bind (run row17503Orientation.signs 8 0x512021a95187508792769785954387a175a154a172a14381a251a94153a851a851879384918487a384a1a381))).map Grid.toRows)
private def box17503_0_gram163_run0 : Option (Grid 11) := box17503_0_gram163_run0Rows.map Grid.ofRows
private theorem box17503_0_gram163_run0_eq : (box17503_0_gram161_right.bind (run row17503Orientation.signs 8 0x512021a95187508792769785954387a175a154a172a14381a251a94153a851a851879384918487a384a1a381)) = box17503_0_gram163_run0 := by decide +kernel

private def box17503_0_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram163_run0.bind (run row17503Orientation.signs 8 0x512021a95187508792769785954387a175a154a172a14381a251a941))).map Grid.toRows)
private def box17503_0_gram163_run8 : Option (Grid 11) := box17503_0_gram163_run8Rows.map Grid.ofRows
private theorem box17503_0_gram163_run8_eq : (box17503_0_gram163_run0.bind (run row17503Orientation.signs 8 0x512021a95187508792769785954387a175a154a172a14381a251a941)) = box17503_0_gram163_run8 := by decide +kernel

private def box17503_0_gram163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram163_run8.bind (run row17503Orientation.signs 6 0x512021a95187508792769785))).map Grid.toRows)
private def box17503_0_gram163_run16 : Option (Grid 11) := box17503_0_gram163_run16Rows.map Grid.ofRows
private theorem box17503_0_gram163_run16_eq : (box17503_0_gram163_run8.bind (run row17503Orientation.signs 6 0x512021a95187508792769785)) = box17503_0_gram163_run16 := by decide +kernel

private theorem box17503_0_gram163_run : box17503_0_gram161_right.bind (run row17503Orientation.signs 22 0x512021a95187508792769785954387a175a154a172a14381a251a94153a851a851879384918487a384a1a381) = box17503_0_gram163_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x512021a95187508792769785954387a175a154a172a14381a251a94153a851a851879384918487a384a1a381 box17503_0_gram163_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x512021a95187508792769785954387a175a154a172a14381a251a941 box17503_0_gram163_run8_eq (box17503_0_gram163_run16_eq))

def box17503_0_gram163 : Tree 11 := .close 22 0x512021a95187508792769785954387a175a154a172a14381a251a94153a851a851879384918487a384a1a381
private theorem box17503_0_gram163_checked : box17503_0_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram161_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram163_run (by decide +kernel)

def box17503_0_gram161 : Tree 11 := .split 8 0x918375a1a04140319384438151a884a1 8 10 (-103602928984983) box17503_0_gram162 box17503_0_gram163
private theorem box17503_0_gram161_checked : box17503_0_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram159_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram161_run box17503_0_gram161_left_eq box17503_0_gram161_right_eq box17503_0_gram162_checked box17503_0_gram163_checked

def box17503_0_gram159 : Tree 11 := .split 9 0x40315183438175a853a884a1a38184318031 1 10 (51577403264202) box17503_0_gram160 box17503_0_gram161
private theorem box17503_0_gram159_checked : box17503_0_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram157_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram159_run box17503_0_gram159_left_eq box17503_0_gram159_right_eq box17503_0_gram160_checked box17503_0_gram161_checked

def box17503_0_gram157 : Tree 11 := .split 0 0x0 1 8 (169508286910362) box17503_0_gram158 box17503_0_gram159
private theorem box17503_0_gram157_checked : box17503_0_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram143_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram157_run box17503_0_gram157_left_eq box17503_0_gram157_right_eq box17503_0_gram158_checked box17503_0_gram159_checked

def box17503_0_gram143 : Tree 11 := .split 0 0x0 8 10 (-116609310415178) box17503_0_gram144 box17503_0_gram157
theorem box17503_0_gram143_checked : box17503_0_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram142_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram143_run box17503_0_gram143_left_eq box17503_0_gram143_right_eq box17503_0_gram144_checked box17503_0_gram157_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

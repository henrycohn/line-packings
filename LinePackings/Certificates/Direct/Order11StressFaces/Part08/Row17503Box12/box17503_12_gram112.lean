module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram111_left.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_12_gram112_run0 : Option (Grid 11) := box17503_12_gram112_run0Rows.map Grid.ofRows
private theorem box17503_12_gram112_run0_eq : (box17503_12_gram111_left.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_12_gram112_run0 := by decide +kernel

private theorem box17503_12_gram112_run : box17503_12_gram111_left.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_12_gram112_run0 :=
  box17503_12_gram112_run0_eq

private def box17503_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram112_run0 0 0 1 10 (25825980293135) false).map Grid.toRows)
private def box17503_12_gram112_left : Option (Grid 11) := box17503_12_gram112_leftRows.map Grid.ofRows
private theorem box17503_12_gram112_left_eq : splitChild? row17503Orientation.signs box17503_12_gram112_run0 0 0 1 10 (25825980293135) false = box17503_12_gram112_left := by decide +kernel

private def box17503_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram112_run0 0 0 1 10 (25825980293135) true).map Grid.toRows)
private def box17503_12_gram112_right : Option (Grid 11) := box17503_12_gram112_rightRows.map Grid.ofRows
private theorem box17503_12_gram112_right_eq : splitChild? row17503Orientation.signs box17503_12_gram112_run0 0 0 1 10 (25825980293135) true = box17503_12_gram112_right := by decide +kernel

private def box17503_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram112_left.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a285728575a1a9819781a081a87182718731803151877583718351837083817387a187a350a2a381a081a371a041))).map Grid.toRows)
private def box17503_12_gram113_run0 : Option (Grid 11) := box17503_12_gram113_run0Rows.map Grid.ofRows
private theorem box17503_12_gram113_run0_eq : (box17503_12_gram112_left.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a285728575a1a9819781a081a87182718731803151877583718351837083817387a187a350a2a381a081a371a041)) = box17503_12_gram113_run0 := by decide +kernel

private def box17503_12_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram113_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a285728575a1a9819781a081a87182718731803151877583718351837083))).map Grid.toRows)
private def box17503_12_gram113_run8 : Option (Grid 11) := box17503_12_gram113_run8Rows.map Grid.ofRows
private theorem box17503_12_gram113_run8_eq : (box17503_12_gram113_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a285728575a1a9819781a081a87182718731803151877583718351837083)) = box17503_12_gram113_run8 := by decide +kernel

private def box17503_12_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram113_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a285728575a1a9819781a081a871))).map Grid.toRows)
private def box17503_12_gram113_run16 : Option (Grid 11) := box17503_12_gram113_run16Rows.map Grid.ofRows
private theorem box17503_12_gram113_run16_eq : (box17503_12_gram113_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a285728575a1a9819781a081a871)) = box17503_12_gram113_run16 := by decide +kernel

private def box17503_12_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram113_run16.bind (run row17503Orientation.signs 5 0x521021a950a85187a087))).map Grid.toRows)
private def box17503_12_gram113_run24 : Option (Grid 11) := box17503_12_gram113_run24Rows.map Grid.ofRows
private theorem box17503_12_gram113_run24_eq : (box17503_12_gram113_run16.bind (run row17503Orientation.signs 5 0x521021a950a85187a087)) = box17503_12_gram113_run24 := by decide +kernel

private theorem box17503_12_gram113_run : box17503_12_gram112_left.bind (run row17503Orientation.signs 29 0x521021a950a85187a0879276a285728575a1a9819781a081a87182718731803151877583718351837083817387a187a350a2a381a081a371a041) = box17503_12_gram113_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x521021a950a85187a0879276a285728575a1a9819781a081a87182718731803151877583718351837083817387a187a350a2a381a081a371a041 box17503_12_gram113_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x521021a950a85187a0879276a285728575a1a9819781a081a87182718731803151877583718351837083 box17503_12_gram113_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x521021a950a85187a0879276a285728575a1a9819781a081a871 box17503_12_gram113_run16_eq (box17503_12_gram113_run24_eq)))

def box17503_12_gram113 : Tree 11 := .close 29 0x521021a950a85187a0879276a285728575a1a9819781a081a87182718731803151877583718351837083817387a187a350a2a381a081a371a041
private theorem box17503_12_gram113_checked : box17503_12_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram112_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram113_run (by decide +kernel)

private def box17503_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram112_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram114_run0 : Option (Grid 11) := box17503_12_gram114_run0Rows.map Grid.ofRows
private theorem box17503_12_gram114_run0_eq : (box17503_12_gram112_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram114_run0 := by decide +kernel

private theorem box17503_12_gram114_run : box17503_12_gram112_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram114_run0 :=
  box17503_12_gram114_run0_eq

private def box17503_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram114_run0 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram114_left : Option (Grid 11) := box17503_12_gram114_leftRows.map Grid.ofRows
private theorem box17503_12_gram114_left_eq : splitChild? row17503Orientation.signs box17503_12_gram114_run0 0 0 8 10 (-125243122861796) false = box17503_12_gram114_left := by decide +kernel

private def box17503_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram114_run0 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram114_right : Option (Grid 11) := box17503_12_gram114_rightRows.map Grid.ofRows
private theorem box17503_12_gram114_right_eq : splitChild? row17503Orientation.signs box17503_12_gram114_run0 0 0 8 10 (-125243122861796) true = box17503_12_gram114_right := by decide +kernel

private def box17503_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram114_left.bind (run row17503Orientation.signs 2 0x53a882a5))).map Grid.toRows)
private def box17503_12_gram115_run0 : Option (Grid 11) := box17503_12_gram115_run0Rows.map Grid.ofRows
private theorem box17503_12_gram115_run0_eq : (box17503_12_gram114_left.bind (run row17503Orientation.signs 2 0x53a882a5)) = box17503_12_gram115_run0 := by decide +kernel

private theorem box17503_12_gram115_run : box17503_12_gram114_left.bind (run row17503Orientation.signs 2 0x53a882a5) = box17503_12_gram115_run0 :=
  box17503_12_gram115_run0_eq

private def box17503_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram115_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram115_left : Option (Grid 11) := box17503_12_gram115_leftRows.map Grid.ofRows
private theorem box17503_12_gram115_left_eq : splitChild? row17503Orientation.signs box17503_12_gram115_run0 0 0 1 8 (127412003606019) false = box17503_12_gram115_left := by decide +kernel

private def box17503_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram115_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram115_right : Option (Grid 11) := box17503_12_gram115_rightRows.map Grid.ofRows
private theorem box17503_12_gram115_right_eq : splitChild? row17503Orientation.signs box17503_12_gram115_run0 0 0 1 8 (127412003606019) true = box17503_12_gram115_right := by decide +kernel

private def box17503_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram115_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_12_gram116_run0 : Option (Grid 11) := box17503_12_gram116_run0Rows.map Grid.ofRows
private theorem box17503_12_gram116_run0_eq : (box17503_12_gram115_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_12_gram116_run0 := by decide +kernel

private theorem box17503_12_gram116_run : box17503_12_gram115_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_12_gram116_run0 :=
  box17503_12_gram116_run0_eq

def box17503_12_gram116 : Tree 11 := .close 2 0x817387a1
private theorem box17503_12_gram116_checked : box17503_12_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram115_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram116_run (by decide +kernel)

private def box17503_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram115_right.bind (run row17503Orientation.signs 8 0x9142913242a142a021a0321021a942989276a285728575a1978182a0a9805187a087a285718387a182a14081a251904151a870a8918487a3518384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram117_run0 : Option (Grid 11) := box17503_12_gram117_run0Rows.map Grid.ofRows
private theorem box17503_12_gram117_run0_eq : (box17503_12_gram115_right.bind (run row17503Orientation.signs 8 0x9142913242a142a021a0321021a942989276a285728575a1978182a0a9805187a087a285718387a182a14081a251904151a870a8918487a3518384a1a3819381a0818031)) = box17503_12_gram117_run0 := by decide +kernel

private def box17503_12_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram117_run0.bind (run row17503Orientation.signs 8 0x9142913242a142a021a0321021a942989276a285728575a1978182a0a9805187a087a285718387a182a14081a251904151a870a8))).map Grid.toRows)
private def box17503_12_gram117_run8 : Option (Grid 11) := box17503_12_gram117_run8Rows.map Grid.ofRows
private theorem box17503_12_gram117_run8_eq : (box17503_12_gram117_run0.bind (run row17503Orientation.signs 8 0x9142913242a142a021a0321021a942989276a285728575a1978182a0a9805187a087a285718387a182a14081a251904151a870a8)) = box17503_12_gram117_run8 := by decide +kernel

private def box17503_12_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram117_run8.bind (run row17503Orientation.signs 8 0x9142913242a142a021a0321021a942989276a285728575a1978182a0a9805187a087a285))).map Grid.toRows)
private def box17503_12_gram117_run16 : Option (Grid 11) := box17503_12_gram117_run16Rows.map Grid.ofRows
private theorem box17503_12_gram117_run16_eq : (box17503_12_gram117_run8.bind (run row17503Orientation.signs 8 0x9142913242a142a021a0321021a942989276a285728575a1978182a0a9805187a087a285)) = box17503_12_gram117_run16 := by decide +kernel

private def box17503_12_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram117_run16.bind (run row17503Orientation.signs 8 0x9142913242a142a021a0321021a942989276a285))).map Grid.toRows)
private def box17503_12_gram117_run24 : Option (Grid 11) := box17503_12_gram117_run24Rows.map Grid.ofRows
private theorem box17503_12_gram117_run24_eq : (box17503_12_gram117_run16.bind (run row17503Orientation.signs 8 0x9142913242a142a021a0321021a942989276a285)) = box17503_12_gram117_run24 := by decide +kernel

private def box17503_12_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram117_run24.bind (run row17503Orientation.signs 2 0x91429132))).map Grid.toRows)
private def box17503_12_gram117_run32 : Option (Grid 11) := box17503_12_gram117_run32Rows.map Grid.ofRows
private theorem box17503_12_gram117_run32_eq : (box17503_12_gram117_run24.bind (run row17503Orientation.signs 2 0x91429132)) = box17503_12_gram117_run32 := by decide +kernel

private theorem box17503_12_gram117_run : box17503_12_gram115_right.bind (run row17503Orientation.signs 34 0x9142913242a142a021a0321021a942989276a285728575a1978182a0a9805187a087a285718387a182a14081a251904151a870a8918487a3518384a1a3819381a0818031) = box17503_12_gram117_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9142913242a142a021a0321021a942989276a285728575a1978182a0a9805187a087a285718387a182a14081a251904151a870a8918487a3518384a1a3819381a0818031 box17503_12_gram117_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9142913242a142a021a0321021a942989276a285728575a1978182a0a9805187a087a285718387a182a14081a251904151a870a8 box17503_12_gram117_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9142913242a142a021a0321021a942989276a285728575a1978182a0a9805187a087a285 box17503_12_gram117_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9142913242a142a021a0321021a942989276a285 box17503_12_gram117_run24_eq (box17503_12_gram117_run32_eq))))

def box17503_12_gram117 : Tree 11 := .close 34 0x9142913242a142a021a0321021a942989276a285728575a1978182a0a9805187a087a285718387a182a14081a251904151a870a8918487a3518384a1a3819381a0818031
private theorem box17503_12_gram117_checked : box17503_12_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram115_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram117_run (by decide +kernel)

def box17503_12_gram115 : Tree 11 := .split 2 0x53a882a5 1 8 (127412003606019) box17503_12_gram116 box17503_12_gram117
private theorem box17503_12_gram115_checked : box17503_12_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram114_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram115_run box17503_12_gram115_left_eq box17503_12_gram115_right_eq box17503_12_gram116_checked box17503_12_gram117_checked

private def box17503_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram114_right.bind (run row17503Orientation.signs 7 0xa28582a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_12_gram118_run0 : Option (Grid 11) := box17503_12_gram118_run0Rows.map Grid.ofRows
private theorem box17503_12_gram118_run0_eq : (box17503_12_gram114_right.bind (run row17503Orientation.signs 7 0xa28582a1a25151a8518353a8a381)) = box17503_12_gram118_run0 := by decide +kernel

private theorem box17503_12_gram118_run : box17503_12_gram114_right.bind (run row17503Orientation.signs 7 0xa28582a1a25151a8518353a8a381) = box17503_12_gram118_run0 :=
  box17503_12_gram118_run0_eq

private def box17503_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram118_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram118_left : Option (Grid 11) := box17503_12_gram118_leftRows.map Grid.ofRows
private theorem box17503_12_gram118_left_eq : splitChild? row17503Orientation.signs box17503_12_gram118_run0 0 0 1 8 (127412003606019) false = box17503_12_gram118_left := by decide +kernel

private def box17503_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram118_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram118_right : Option (Grid 11) := box17503_12_gram118_rightRows.map Grid.ofRows
private theorem box17503_12_gram118_right_eq : splitChild? row17503Orientation.signs box17503_12_gram118_run0 0 0 1 8 (127412003606019) true = box17503_12_gram118_right := by decide +kernel

private def box17503_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram118_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_12_gram119_run0 : Option (Grid 11) := box17503_12_gram119_run0Rows.map Grid.ofRows
private theorem box17503_12_gram119_run0_eq : (box17503_12_gram118_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_12_gram119_run0 := by decide +kernel

private theorem box17503_12_gram119_run : box17503_12_gram118_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_12_gram119_run0 :=
  box17503_12_gram119_run0_eq

def box17503_12_gram119 : Tree 11 := .close 2 0x87a18731
private theorem box17503_12_gram119_checked : box17503_12_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram118_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram119_run (by decide +kernel)

private def box17503_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram118_right.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251873121a05187a08792767285918471837083817387a175a19781873171a851a8a28587a384a182a1a3818031))).map Grid.toRows)
private def box17503_12_gram120_run0 : Option (Grid 11) := box17503_12_gram120_run0Rows.map Grid.ofRows
private theorem box17503_12_gram120_run0_eq : (box17503_12_gram118_right.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251873121a05187a08792767285918471837083817387a175a19781873171a851a8a28587a384a182a1a3818031)) = box17503_12_gram120_run0 := by decide +kernel

private def box17503_12_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram120_run0.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251873121a05187a08792767285918471837083817387a175a197818731))).map Grid.toRows)
private def box17503_12_gram120_run8 : Option (Grid 11) := box17503_12_gram120_run8Rows.map Grid.ofRows
private theorem box17503_12_gram120_run8_eq : (box17503_12_gram120_run0.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251873121a05187a08792767285918471837083817387a175a197818731)) = box17503_12_gram120_run8 := by decide +kernel

private def box17503_12_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram120_run8.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251873121a05187a08792767285))).map Grid.toRows)
private def box17503_12_gram120_run16 : Option (Grid 11) := box17503_12_gram120_run16Rows.map Grid.ofRows
private theorem box17503_12_gram120_run16_eq : (box17503_12_gram120_run8.bind (run row17503Orientation.signs 8 0x976292a172a1a9819781a871a251873121a05187a08792767285)) = box17503_12_gram120_run16 := by decide +kernel

private def box17503_12_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram120_run16.bind (run row17503Orientation.signs 5 0x976292a172a1a9819781))).map Grid.toRows)
private def box17503_12_gram120_run24 : Option (Grid 11) := box17503_12_gram120_run24Rows.map Grid.ofRows
private theorem box17503_12_gram120_run24_eq : (box17503_12_gram120_run16.bind (run row17503Orientation.signs 5 0x976292a172a1a9819781)) = box17503_12_gram120_run24 := by decide +kernel

private theorem box17503_12_gram120_run : box17503_12_gram118_right.bind (run row17503Orientation.signs 29 0x976292a172a1a9819781a871a251873121a05187a08792767285918471837083817387a175a19781873171a851a8a28587a384a182a1a3818031) = box17503_12_gram120_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x976292a172a1a9819781a871a251873121a05187a08792767285918471837083817387a175a19781873171a851a8a28587a384a182a1a3818031 box17503_12_gram120_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x976292a172a1a9819781a871a251873121a05187a08792767285918471837083817387a175a197818731 box17503_12_gram120_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x976292a172a1a9819781a871a251873121a05187a08792767285 box17503_12_gram120_run16_eq (box17503_12_gram120_run24_eq)))

def box17503_12_gram120 : Tree 11 := .close 29 0x976292a172a1a9819781a871a251873121a05187a08792767285918471837083817387a175a19781873171a851a8a28587a384a182a1a3818031
private theorem box17503_12_gram120_checked : box17503_12_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram118_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram120_run (by decide +kernel)

def box17503_12_gram118 : Tree 11 := .split 7 0xa28582a1a25151a8518353a8a381 1 8 (127412003606019) box17503_12_gram119 box17503_12_gram120
private theorem box17503_12_gram118_checked : box17503_12_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram114_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram118_run box17503_12_gram118_left_eq box17503_12_gram118_right_eq box17503_12_gram119_checked box17503_12_gram120_checked

def box17503_12_gram114 : Tree 11 := .split 1 0xa041 8 10 (-125243122861796) box17503_12_gram115 box17503_12_gram118
private theorem box17503_12_gram114_checked : box17503_12_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram112_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram114_run box17503_12_gram114_left_eq box17503_12_gram114_right_eq box17503_12_gram115_checked box17503_12_gram118_checked

def box17503_12_gram112 : Tree 11 := .split 2 0x408184a1 1 10 (25825980293135) box17503_12_gram113 box17503_12_gram114
theorem box17503_12_gram112_checked : box17503_12_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram111_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram112_run box17503_12_gram112_left_eq box17503_12_gram112_right_eq box17503_12_gram113_checked box17503_12_gram114_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

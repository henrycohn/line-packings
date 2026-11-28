module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram925_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_8_gram926_run0 : Option (Grid 11) := box17503_8_gram926_run0Rows.map Grid.ofRows
private theorem box17503_8_gram926_run0_eq : (box17503_8_gram925_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_8_gram926_run0 := by decide +kernel

private theorem box17503_8_gram926_run : box17503_8_gram925_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_8_gram926_run0 :=
  box17503_8_gram926_run0_eq

private def box17503_8_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram926_run0 0 0 8 10 (-71858036567558) false).map Grid.toRows)
private def box17503_8_gram926_left : Option (Grid 11) := box17503_8_gram926_leftRows.map Grid.ofRows
private theorem box17503_8_gram926_left_eq : splitChild? row17503Orientation.signs box17503_8_gram926_run0 0 0 8 10 (-71858036567558) false = box17503_8_gram926_left := by decide +kernel

private def box17503_8_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram926_run0 0 0 8 10 (-71858036567558) true).map Grid.toRows)
private def box17503_8_gram926_right : Option (Grid 11) := box17503_8_gram926_rightRows.map Grid.ofRows
private theorem box17503_8_gram926_right_eq : splitChild? row17503Orientation.signs box17503_8_gram926_run0 0 0 8 10 (-71858036567558) true = box17503_8_gram926_right := by decide +kernel

private theorem box17503_8_gram927_run : box17503_8_gram926_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram926_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram926_left

private def box17503_8_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram926_left 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram927_left : Option (Grid 11) := box17503_8_gram927_leftRows.map Grid.ofRows
private theorem box17503_8_gram927_left_eq : splitChild? row17503Orientation.signs box17503_8_gram926_left 0 0 1 8 (124662301298082) false = box17503_8_gram927_left := by decide +kernel

private def box17503_8_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram926_left 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram927_right : Option (Grid 11) := box17503_8_gram927_rightRows.map Grid.ofRows
private theorem box17503_8_gram927_right_eq : splitChild? row17503Orientation.signs box17503_8_gram926_left 0 0 1 8 (124662301298082) true = box17503_8_gram927_right := by decide +kernel

private def box17503_8_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram927_left.bind (run row17503Orientation.signs 8 0x904151a85183a081408153a89184a08384a1a38187318031))).map Grid.toRows)
private def box17503_8_gram928_run0 : Option (Grid 11) := box17503_8_gram928_run0Rows.map Grid.ofRows
private theorem box17503_8_gram928_run0_eq : (box17503_8_gram927_left.bind (run row17503Orientation.signs 8 0x904151a85183a081408153a89184a08384a1a38187318031)) = box17503_8_gram928_run0 := by decide +kernel

private def box17503_8_gram928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram928_run0.bind (run row17503Orientation.signs 4 0x904151a85183a081))).map Grid.toRows)
private def box17503_8_gram928_run8 : Option (Grid 11) := box17503_8_gram928_run8Rows.map Grid.ofRows
private theorem box17503_8_gram928_run8_eq : (box17503_8_gram928_run0.bind (run row17503Orientation.signs 4 0x904151a85183a081)) = box17503_8_gram928_run8 := by decide +kernel

private theorem box17503_8_gram928_run : box17503_8_gram927_left.bind (run row17503Orientation.signs 12 0x904151a85183a081408153a89184a08384a1a38187318031) = box17503_8_gram928_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x904151a85183a081408153a89184a08384a1a38187318031 box17503_8_gram928_run0_eq (box17503_8_gram928_run8_eq)

private def box17503_8_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram928_run8 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram928_left : Option (Grid 11) := box17503_8_gram928_leftRows.map Grid.ofRows
private theorem box17503_8_gram928_left_eq : splitChild? row17503Orientation.signs box17503_8_gram928_run8 0 0 1 10 (109726581454583) false = box17503_8_gram928_left := by decide +kernel

private def box17503_8_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram928_run8 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram928_right : Option (Grid 11) := box17503_8_gram928_rightRows.map Grid.ofRows
private theorem box17503_8_gram928_right_eq : splitChild? row17503Orientation.signs box17503_8_gram928_run8 0 0 1 10 (109726581454583) true = box17503_8_gram928_right := by decide +kernel

private def box17503_8_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram928_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285728587a175a1a9819781938182a075a871a851a8a285918487a384a182a1a381a081a25184a0))).map Grid.toRows)
private def box17503_8_gram929_run0 : Option (Grid 11) := box17503_8_gram929_run0Rows.map Grid.ofRows
private theorem box17503_8_gram929_run0_eq : (box17503_8_gram928_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285728587a175a1a9819781938182a075a871a851a8a285918487a384a182a1a381a081a25184a0)) = box17503_8_gram929_run0 := by decide +kernel

private def box17503_8_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram929_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285728587a175a1a9819781938182a075a871a851a8a285))).map Grid.toRows)
private def box17503_8_gram929_run8 : Option (Grid 11) := box17503_8_gram929_run8Rows.map Grid.ofRows
private theorem box17503_8_gram929_run8_eq : (box17503_8_gram929_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285728587a175a1a9819781938182a075a871a851a8a285)) = box17503_8_gram929_run8 := by decide +kernel

private def box17503_8_gram929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram929_run8.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285728587a175a1))).map Grid.toRows)
private def box17503_8_gram929_run16 : Option (Grid 11) := box17503_8_gram929_run16Rows.map Grid.ofRows
private theorem box17503_8_gram929_run16_eq : (box17503_8_gram929_run8.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285728587a175a1)) = box17503_8_gram929_run16 := by decide +kernel

private def box17503_8_gram929_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram929_run16.bind (run row17503Orientation.signs 2 0x932121a0))).map Grid.toRows)
private def box17503_8_gram929_run24 : Option (Grid 11) := box17503_8_gram929_run24Rows.map Grid.ofRows
private theorem box17503_8_gram929_run24_eq : (box17503_8_gram929_run16.bind (run row17503Orientation.signs 2 0x932121a0)) = box17503_8_gram929_run24 := by decide +kernel

private theorem box17503_8_gram929_run : box17503_8_gram928_left.bind (run row17503Orientation.signs 26 0x932121a0321021a9a0879276a285728587a175a1a9819781938182a075a871a851a8a285918487a384a182a1a381a081a25184a0) = box17503_8_gram929_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x932121a0321021a9a0879276a285728587a175a1a9819781938182a075a871a851a8a285918487a384a182a1a381a081a25184a0 box17503_8_gram929_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x932121a0321021a9a0879276a285728587a175a1a9819781938182a075a871a851a8a285 box17503_8_gram929_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x932121a0321021a9a0879276a285728587a175a1 box17503_8_gram929_run16_eq (box17503_8_gram929_run24_eq)))

def box17503_8_gram929 : Tree 11 := .close 26 0x932121a0321021a9a0879276a285728587a175a1a9819781938182a075a871a851a8a285918487a384a182a1a381a081a25184a0
private theorem box17503_8_gram929_checked : box17503_8_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram928_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram929_run (by decide +kernel)

private def box17503_8_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram928_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728575a1978182a0958050a85187a087a285918490847183708387a182a14081a25184a075a851a887a3a381a041))).map Grid.toRows)
private def box17503_8_gram930_run0 : Option (Grid 11) := box17503_8_gram930_run0Rows.map Grid.ofRows
private theorem box17503_8_gram930_run0_eq : (box17503_8_gram928_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728575a1978182a0958050a85187a087a285918490847183708387a182a14081a25184a075a851a887a3a381a041)) = box17503_8_gram930_run0 := by decide +kernel

private def box17503_8_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram930_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728575a1978182a0958050a85187a087a285918490847183708387a182a1))).map Grid.toRows)
private def box17503_8_gram930_run8 : Option (Grid 11) := box17503_8_gram930_run8Rows.map Grid.ofRows
private theorem box17503_8_gram930_run8_eq : (box17503_8_gram930_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728575a1978182a0958050a85187a087a285918490847183708387a182a1)) = box17503_8_gram930_run8 := by decide +kernel

private def box17503_8_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram930_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728575a1978182a0958050a85187))).map Grid.toRows)
private def box17503_8_gram930_run16 : Option (Grid 11) := box17503_8_gram930_run16Rows.map Grid.ofRows
private theorem box17503_8_gram930_run16_eq : (box17503_8_gram930_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728575a1978182a0958050a85187)) = box17503_8_gram930_run16 := by decide +kernel

private def box17503_8_gram930_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram930_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_8_gram930_run24 : Option (Grid 11) := box17503_8_gram930_run24Rows.map Grid.ofRows
private theorem box17503_8_gram930_run24_eq : (box17503_8_gram930_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_8_gram930_run24 := by decide +kernel

private theorem box17503_8_gram930_run : box17503_8_gram928_right.bind (run row17503Orientation.signs 29 0x21a7219772969276a2859285728575a1978182a0958050a85187a087a285918490847183708387a182a14081a25184a075a851a887a3a381a041) = box17503_8_gram930_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a2859285728575a1978182a0958050a85187a087a285918490847183708387a182a14081a25184a075a851a887a3a381a041 box17503_8_gram930_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a2859285728575a1978182a0958050a85187a087a285918490847183708387a182a1 box17503_8_gram930_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a2859285728575a1978182a0958050a85187 box17503_8_gram930_run16_eq (box17503_8_gram930_run24_eq)))

def box17503_8_gram930 : Tree 11 := .close 29 0x21a7219772969276a2859285728575a1978182a0958050a85187a087a285918490847183708387a182a14081a25184a075a851a887a3a381a041
private theorem box17503_8_gram930_checked : box17503_8_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram928_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram930_run (by decide +kernel)

def box17503_8_gram928 : Tree 11 := .split 12 0x904151a85183a081408153a89184a08384a1a38187318031 1 10 (109726581454583) box17503_8_gram929 box17503_8_gram930
private theorem box17503_8_gram928_checked : box17503_8_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram927_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram928_run box17503_8_gram928_left_eq box17503_8_gram928_right_eq box17503_8_gram929_checked box17503_8_gram930_checked

private def box17503_8_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram927_right.bind (run row17503Orientation.signs 8 0x408184a0a0814081a08384a1a3818031))).map Grid.toRows)
private def box17503_8_gram931_run0 : Option (Grid 11) := box17503_8_gram931_run0Rows.map Grid.ofRows
private theorem box17503_8_gram931_run0_eq : (box17503_8_gram927_right.bind (run row17503Orientation.signs 8 0x408184a0a0814081a08384a1a3818031)) = box17503_8_gram931_run0 := by decide +kernel

private theorem box17503_8_gram931_run : box17503_8_gram927_right.bind (run row17503Orientation.signs 8 0x408184a0a0814081a08384a1a3818031) = box17503_8_gram931_run0 :=
  box17503_8_gram931_run0_eq

private def box17503_8_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram931_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram931_left : Option (Grid 11) := box17503_8_gram931_leftRows.map Grid.ofRows
private theorem box17503_8_gram931_left_eq : splitChild? row17503Orientation.signs box17503_8_gram931_run0 0 0 1 10 (109726581454583) false = box17503_8_gram931_left := by decide +kernel

private def box17503_8_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram931_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram931_right : Option (Grid 11) := box17503_8_gram931_rightRows.map Grid.ofRows
private theorem box17503_8_gram931_right_eq : splitChild? row17503Orientation.signs box17503_8_gram931_run0 0 0 1 10 (109726581454583) true = box17503_8_gram931_right := by decide +kernel

private def box17503_8_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram931_left.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285728591a49184a97475a174a19781748184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram932_run0 : Option (Grid 11) := box17503_8_gram932_run0Rows.map Grid.ofRows
private theorem box17503_8_gram932_run0_eq : (box17503_8_gram931_left.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285728591a49184a97475a174a19781748184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081)) = box17503_8_gram932_run0 := by decide +kernel

private def box17503_8_gram932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram932_run0.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285728591a49184a97475a174a19781748184a082a05187a08791847183708387a175a14081))).map Grid.toRows)
private def box17503_8_gram932_run8 : Option (Grid 11) := box17503_8_gram932_run8Rows.map Grid.ofRows
private theorem box17503_8_gram932_run8_eq : (box17503_8_gram932_run0.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285728591a49184a97475a174a19781748184a082a05187a08791847183708387a175a14081)) = box17503_8_gram932_run8 := by decide +kernel

private def box17503_8_gram932_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram932_run8.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285728591a49184a97475a174a19781748184a082a0))).map Grid.toRows)
private def box17503_8_gram932_run16 : Option (Grid 11) := box17503_8_gram932_run16Rows.map Grid.ofRows
private theorem box17503_8_gram932_run16_eq : (box17503_8_gram932_run8.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285728591a49184a97475a174a19781748184a082a0)) = box17503_8_gram932_run16 := by decide +kernel

private def box17503_8_gram932_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram932_run16.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285728591a4))).map Grid.toRows)
private def box17503_8_gram932_run24 : Option (Grid 11) := box17503_8_gram932_run24Rows.map Grid.ofRows
private theorem box17503_8_gram932_run24_eq : (box17503_8_gram932_run16.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285728591a4)) = box17503_8_gram932_run24 := by decide +kernel

private theorem box17503_8_gram932_run : box17503_8_gram931_left.bind (run row17503Orientation.signs 32 0xa9212130321021a99276a285728591a49184a97475a174a19781748184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081) = box17503_8_gram932_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa9212130321021a99276a285728591a49184a97475a174a19781748184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081 box17503_8_gram932_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa9212130321021a99276a285728591a49184a97475a174a19781748184a082a05187a08791847183708387a175a14081 box17503_8_gram932_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa9212130321021a99276a285728591a49184a97475a174a19781748184a082a0 box17503_8_gram932_run16_eq (box17503_8_gram932_run24_eq)))

def box17503_8_gram932 : Tree 11 := .close 32 0xa9212130321021a99276a285728591a49184a97475a174a19781748184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081
private theorem box17503_8_gram932_checked : box17503_8_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram931_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram932_run (by decide +kernel)

private def box17503_8_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram931_right.bind (run row17503Orientation.signs 5 0xa25151a851a484a1a041))).map Grid.toRows)
private def box17503_8_gram933_run0 : Option (Grid 11) := box17503_8_gram933_run0Rows.map Grid.ofRows
private theorem box17503_8_gram933_run0_eq : (box17503_8_gram931_right.bind (run row17503Orientation.signs 5 0xa25151a851a484a1a041)) = box17503_8_gram933_run0 := by decide +kernel

private theorem box17503_8_gram933_run : box17503_8_gram931_right.bind (run row17503Orientation.signs 5 0xa25151a851a484a1a041) = box17503_8_gram933_run0 :=
  box17503_8_gram933_run0_eq

private def box17503_8_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram933_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram933_left : Option (Grid 11) := box17503_8_gram933_leftRows.map Grid.ofRows
private theorem box17503_8_gram933_left_eq : splitChild? row17503Orientation.signs box17503_8_gram933_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram933_left := by decide +kernel

private def box17503_8_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram933_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram933_right : Option (Grid 11) := box17503_8_gram933_rightRows.map Grid.ofRows
private theorem box17503_8_gram933_right_eq : splitChild? row17503Orientation.signs box17503_8_gram933_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram933_right := by decide +kernel

private def box17503_8_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram933_left.bind (run row17503Orientation.signs 8 0xa421429821a772969276a28592a172a1a981978182a042a021a0a28582a0a285918487a184a082a082a587a3a381a081))).map Grid.toRows)
private def box17503_8_gram934_run0 : Option (Grid 11) := box17503_8_gram934_run0Rows.map Grid.ofRows
private theorem box17503_8_gram934_run0_eq : (box17503_8_gram933_left.bind (run row17503Orientation.signs 8 0xa421429821a772969276a28592a172a1a981978182a042a021a0a28582a0a285918487a184a082a082a587a3a381a081)) = box17503_8_gram934_run0 := by decide +kernel

private def box17503_8_gram934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram934_run0.bind (run row17503Orientation.signs 8 0xa421429821a772969276a28592a172a1a981978182a042a021a0a28582a0a285))).map Grid.toRows)
private def box17503_8_gram934_run8 : Option (Grid 11) := box17503_8_gram934_run8Rows.map Grid.ofRows
private theorem box17503_8_gram934_run8_eq : (box17503_8_gram934_run0.bind (run row17503Orientation.signs 8 0xa421429821a772969276a28592a172a1a981978182a042a021a0a28582a0a285)) = box17503_8_gram934_run8 := by decide +kernel

private def box17503_8_gram934_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram934_run8.bind (run row17503Orientation.signs 8 0xa421429821a772969276a28592a172a1))).map Grid.toRows)
private def box17503_8_gram934_run16 : Option (Grid 11) := box17503_8_gram934_run16Rows.map Grid.ofRows
private theorem box17503_8_gram934_run16_eq : (box17503_8_gram934_run8.bind (run row17503Orientation.signs 8 0xa421429821a772969276a28592a172a1)) = box17503_8_gram934_run16 := by decide +kernel

private theorem box17503_8_gram934_run : box17503_8_gram933_left.bind (run row17503Orientation.signs 24 0xa421429821a772969276a28592a172a1a981978182a042a021a0a28582a0a285918487a184a082a082a587a3a381a081) = box17503_8_gram934_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa421429821a772969276a28592a172a1a981978182a042a021a0a28582a0a285918487a184a082a082a587a3a381a081 box17503_8_gram934_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa421429821a772969276a28592a172a1a981978182a042a021a0a28582a0a285 box17503_8_gram934_run8_eq (box17503_8_gram934_run16_eq))

def box17503_8_gram934 : Tree 11 := .close 24 0xa421429821a772969276a28592a172a1a981978182a042a021a0a28582a0a285918487a184a082a082a587a3a381a081
private theorem box17503_8_gram934_checked : box17503_8_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram933_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram934_run (by decide +kernel)

private def box17503_8_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram933_right.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285954375a1a98197819381438182a0a087a2859184718387a154a184a082a075a853a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram935_run0 : Option (Grid 11) := box17503_8_gram935_run0Rows.map Grid.ofRows
private theorem box17503_8_gram935_run0_eq : (box17503_8_gram933_right.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285954375a1a98197819381438182a0a087a2859184718387a154a184a082a075a853a851a887a384a1a381a081)) = box17503_8_gram935_run0 := by decide +kernel

private def box17503_8_gram935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram935_run0.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285954375a1a98197819381438182a0a087a2859184718387a154a184a0))).map Grid.toRows)
private def box17503_8_gram935_run8 : Option (Grid 11) := box17503_8_gram935_run8Rows.map Grid.ofRows
private theorem box17503_8_gram935_run8_eq : (box17503_8_gram935_run0.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285954375a1a98197819381438182a0a087a2859184718387a154a184a0)) = box17503_8_gram935_run8 := by decide +kernel

private def box17503_8_gram935_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram935_run8.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285954375a1a981978193814381))).map Grid.toRows)
private def box17503_8_gram935_run16 : Option (Grid 11) := box17503_8_gram935_run16Rows.map Grid.ofRows
private theorem box17503_8_gram935_run16_eq : (box17503_8_gram935_run8.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285954375a1a981978193814381)) = box17503_8_gram935_run16 := by decide +kernel

private def box17503_8_gram935_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram935_run16.bind (run row17503Orientation.signs 7 0xa24142a021a021a942989276a285))).map Grid.toRows)
private def box17503_8_gram935_run24 : Option (Grid 11) := box17503_8_gram935_run24Rows.map Grid.ofRows
private theorem box17503_8_gram935_run24_eq : (box17503_8_gram935_run16.bind (run row17503Orientation.signs 7 0xa24142a021a021a942989276a285)) = box17503_8_gram935_run24 := by decide +kernel

private theorem box17503_8_gram935_run : box17503_8_gram933_right.bind (run row17503Orientation.signs 31 0xa24142a021a021a942989276a28592857285954375a1a98197819381438182a0a087a2859184718387a154a184a082a075a853a851a887a384a1a381a081) = box17503_8_gram935_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa24142a021a021a942989276a28592857285954375a1a98197819381438182a0a087a2859184718387a154a184a082a075a853a851a887a384a1a381a081 box17503_8_gram935_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa24142a021a021a942989276a28592857285954375a1a98197819381438182a0a087a2859184718387a154a184a0 box17503_8_gram935_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa24142a021a021a942989276a28592857285954375a1a981978193814381 box17503_8_gram935_run16_eq (box17503_8_gram935_run24_eq)))

def box17503_8_gram935 : Tree 11 := .close 31 0xa24142a021a021a942989276a28592857285954375a1a98197819381438182a0a087a2859184718387a154a184a082a075a853a851a887a384a1a381a081
private theorem box17503_8_gram935_checked : box17503_8_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram933_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram935_run (by decide +kernel)

def box17503_8_gram933 : Tree 11 := .split 5 0xa25151a851a484a1a041 8 10 (-84480884863233) box17503_8_gram934 box17503_8_gram935
private theorem box17503_8_gram933_checked : box17503_8_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram931_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram933_run box17503_8_gram933_left_eq box17503_8_gram933_right_eq box17503_8_gram934_checked box17503_8_gram935_checked

def box17503_8_gram931 : Tree 11 := .split 8 0x408184a0a0814081a08384a1a3818031 1 10 (109726581454583) box17503_8_gram932 box17503_8_gram933
private theorem box17503_8_gram931_checked : box17503_8_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram927_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram931_run box17503_8_gram931_left_eq box17503_8_gram931_right_eq box17503_8_gram932_checked box17503_8_gram933_checked

def box17503_8_gram927 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram928 box17503_8_gram931
private theorem box17503_8_gram927_checked : box17503_8_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram926_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram927_run box17503_8_gram927_left_eq box17503_8_gram927_right_eq box17503_8_gram928_checked box17503_8_gram931_checked

private def box17503_8_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram926_right.bind (run row17503Orientation.signs 4 0x40a153a8a083a381))).map Grid.toRows)
private def box17503_8_gram936_run0 : Option (Grid 11) := box17503_8_gram936_run0Rows.map Grid.ofRows
private theorem box17503_8_gram936_run0_eq : (box17503_8_gram926_right.bind (run row17503Orientation.signs 4 0x40a153a8a083a381)) = box17503_8_gram936_run0 := by decide +kernel

private theorem box17503_8_gram936_run : box17503_8_gram926_right.bind (run row17503Orientation.signs 4 0x40a153a8a083a381) = box17503_8_gram936_run0 :=
  box17503_8_gram936_run0_eq

private def box17503_8_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram936_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram936_left : Option (Grid 11) := box17503_8_gram936_leftRows.map Grid.ofRows
private theorem box17503_8_gram936_left_eq : splitChild? row17503Orientation.signs box17503_8_gram936_run0 0 0 1 8 (124662301298082) false = box17503_8_gram936_left := by decide +kernel

private def box17503_8_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram936_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram936_right : Option (Grid 11) := box17503_8_gram936_rightRows.map Grid.ofRows
private theorem box17503_8_gram936_right_eq : splitChild? row17503Orientation.signs box17503_8_gram936_run0 0 0 1 8 (124662301298082) true = box17503_8_gram936_right := by decide +kernel

private def box17503_8_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram936_left.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130321021a8a28591849381408184a082a0a285408184a082a0a28591a482a1a9814081a25184a051a85183a08140818031))).map Grid.toRows)
private def box17503_8_gram937_run0 : Option (Grid 11) := box17503_8_gram937_run0Rows.map Grid.ofRows
private theorem box17503_8_gram937_run0_eq : (box17503_8_gram936_left.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130321021a8a28591849381408184a082a0a285408184a082a0a28591a482a1a9814081a25184a051a85183a08140818031)) = box17503_8_gram937_run0 := by decide +kernel

private def box17503_8_gram937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram937_run0.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130321021a8a28591849381408184a082a0a285408184a082a0a28591a482a1a981))).map Grid.toRows)
private def box17503_8_gram937_run8 : Option (Grid 11) := box17503_8_gram937_run8Rows.map Grid.ofRows
private theorem box17503_8_gram937_run8_eq : (box17503_8_gram937_run0.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130321021a8a28591849381408184a082a0a285408184a082a0a28591a482a1a981)) = box17503_8_gram937_run8 := by decide +kernel

private def box17503_8_gram937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram937_run8.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130321021a8a28591849381408184a082a0))).map Grid.toRows)
private def box17503_8_gram937_run16 : Option (Grid 11) := box17503_8_gram937_run16Rows.map Grid.ofRows
private theorem box17503_8_gram937_run16_eq : (box17503_8_gram937_run8.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130321021a8a28591849381408184a082a0)) = box17503_8_gram937_run16 := by decide +kernel

private def box17503_8_gram937_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram937_run16.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130))).map Grid.toRows)
private def box17503_8_gram937_run24 : Option (Grid 11) := box17503_8_gram937_run24Rows.map Grid.ofRows
private theorem box17503_8_gram937_run24_eq : (box17503_8_gram937_run16.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130)) = box17503_8_gram937_run24 := by decide +kernel

private def box17503_8_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram937_run24.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a2859231))).map Grid.toRows)
private def box17503_8_gram937_run32 : Option (Grid 11) := box17503_8_gram937_run32Rows.map Grid.ofRows
private theorem box17503_8_gram937_run32_eq : (box17503_8_gram937_run24.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a2859231)) = box17503_8_gram937_run32 := by decide +kernel

private def box17503_8_gram937_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram937_run32.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a4))).map Grid.toRows)
private def box17503_8_gram937_run40 : Option (Grid 11) := box17503_8_gram937_run40Rows.map Grid.ofRows
private theorem box17503_8_gram937_run40_eq : (box17503_8_gram937_run32.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a4)) = box17503_8_gram937_run40 := by decide +kernel

private def box17503_8_gram937_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram937_run40.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152))).map Grid.toRows)
private def box17503_8_gram937_run48 : Option (Grid 11) := box17503_8_gram937_run48Rows.map Grid.ofRows
private theorem box17503_8_gram937_run48_eq : (box17503_8_gram937_run40.bind (run row17503Orientation.signs 8 0xa2717261723121306120321061982176a28586526152)) = box17503_8_gram937_run48 := by decide +kernel

private def box17503_8_gram937_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram937_run48.bind (run row17503Orientation.signs 3 0xa27172617231))).map Grid.toRows)
private def box17503_8_gram937_run56 : Option (Grid 11) := box17503_8_gram937_run56Rows.map Grid.ofRows
private theorem box17503_8_gram937_run56_eq : (box17503_8_gram937_run48.bind (run row17503Orientation.signs 3 0xa27172617231)) = box17503_8_gram937_run56 := by decide +kernel

private theorem box17503_8_gram937_run : box17503_8_gram936_left.bind (run row17503Orientation.signs 59 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130321021a8a28591849381408184a082a0a285408184a082a0a28591a482a1a9814081a25184a051a85183a08140818031) = box17503_8_gram937_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130321021a8a28591849381408184a082a0a285408184a082a0a28591a482a1a9814081a25184a051a85183a08140818031 box17503_8_gram937_run0_eq (run_from_eq row17503Orientation.signs 8 43 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130321021a8a28591849381408184a082a0a285408184a082a0a28591a482a1a981 box17503_8_gram937_run8_eq (run_from_eq row17503Orientation.signs 8 35 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130321021a8a28591849381408184a082a0 box17503_8_gram937_run16_eq (run_from_eq row17503Orientation.signs 8 27 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130 box17503_8_gram937_run24_eq (run_from_eq row17503Orientation.signs 8 19 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a2859231 box17503_8_gram937_run32_eq (run_from_eq row17503Orientation.signs 8 11 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a4 box17503_8_gram937_run40_eq (run_from_eq row17503Orientation.signs 8 3 0xa2717261723121306120321061982176a28586526152 box17503_8_gram937_run48_eq (box17503_8_gram937_run56_eq)))))))

def box17503_8_gram937 : Tree 11 := .close 59 0xa2717261723121306120321061982176a28586526152603272a182a0213032106198a28521a491846582865282a042a04298a285923184a082a02130321021a8a28582a02130321021a8a28591849381408184a082a0a285408184a082a0a28591a482a1a9814081a25184a051a85183a08140818031
private theorem box17503_8_gram937_checked : box17503_8_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram936_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram937_run (by decide +kernel)

private def box17503_8_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram936_right.bind (run row17503Orientation.signs 8 0x904191845183408184a084a1a0818031))).map Grid.toRows)
private def box17503_8_gram938_run0 : Option (Grid 11) := box17503_8_gram938_run0Rows.map Grid.ofRows
private theorem box17503_8_gram938_run0_eq : (box17503_8_gram936_right.bind (run row17503Orientation.signs 8 0x904191845183408184a084a1a0818031)) = box17503_8_gram938_run0 := by decide +kernel

private theorem box17503_8_gram938_run : box17503_8_gram936_right.bind (run row17503Orientation.signs 8 0x904191845183408184a084a1a0818031) = box17503_8_gram938_run0 :=
  box17503_8_gram938_run0_eq

private def box17503_8_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram938_run0 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram938_left : Option (Grid 11) := box17503_8_gram938_leftRows.map Grid.ofRows
private theorem box17503_8_gram938_left_eq : splitChild? row17503Orientation.signs box17503_8_gram938_run0 0 0 8 10 (-59235188271883) false = box17503_8_gram938_left := by decide +kernel

private def box17503_8_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram938_run0 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram938_right : Option (Grid 11) := box17503_8_gram938_rightRows.map Grid.ofRows
private theorem box17503_8_gram938_right_eq : splitChild? row17503Orientation.signs box17503_8_gram938_run0 0 0 8 10 (-59235188271883) true = box17503_8_gram938_right := by decide +kernel

private def box17503_8_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram938_left.bind (run row17503Orientation.signs 8 0xa2877296a2859285978182a0958050a8a087a28591849084718387a184a082a0a08787a575a1a25175a851a887a3a381408184a0))).map Grid.toRows)
private def box17503_8_gram939_run0 : Option (Grid 11) := box17503_8_gram939_run0Rows.map Grid.ofRows
private theorem box17503_8_gram939_run0_eq : (box17503_8_gram938_left.bind (run row17503Orientation.signs 8 0xa2877296a2859285978182a0958050a8a087a28591849084718387a184a082a0a08787a575a1a25175a851a887a3a381408184a0)) = box17503_8_gram939_run0 := by decide +kernel

private def box17503_8_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram939_run0.bind (run row17503Orientation.signs 8 0xa2877296a2859285978182a0958050a8a087a28591849084718387a184a082a0a08787a5))).map Grid.toRows)
private def box17503_8_gram939_run8 : Option (Grid 11) := box17503_8_gram939_run8Rows.map Grid.ofRows
private theorem box17503_8_gram939_run8_eq : (box17503_8_gram939_run0.bind (run row17503Orientation.signs 8 0xa2877296a2859285978182a0958050a8a087a28591849084718387a184a082a0a08787a5)) = box17503_8_gram939_run8 := by decide +kernel

private def box17503_8_gram939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram939_run8.bind (run row17503Orientation.signs 8 0xa2877296a2859285978182a0958050a8a087a285))).map Grid.toRows)
private def box17503_8_gram939_run16 : Option (Grid 11) := box17503_8_gram939_run16Rows.map Grid.ofRows
private theorem box17503_8_gram939_run16_eq : (box17503_8_gram939_run8.bind (run row17503Orientation.signs 8 0xa2877296a2859285978182a0958050a8a087a285)) = box17503_8_gram939_run16 := by decide +kernel

private def box17503_8_gram939_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram939_run16.bind (run row17503Orientation.signs 2 0xa2877296))).map Grid.toRows)
private def box17503_8_gram939_run24 : Option (Grid 11) := box17503_8_gram939_run24Rows.map Grid.ofRows
private theorem box17503_8_gram939_run24_eq : (box17503_8_gram939_run16.bind (run row17503Orientation.signs 2 0xa2877296)) = box17503_8_gram939_run24 := by decide +kernel

private theorem box17503_8_gram939_run : box17503_8_gram938_left.bind (run row17503Orientation.signs 26 0xa2877296a2859285978182a0958050a8a087a28591849084718387a184a082a0a08787a575a1a25175a851a887a3a381408184a0) = box17503_8_gram939_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa2877296a2859285978182a0958050a8a087a28591849084718387a184a082a0a08787a575a1a25175a851a887a3a381408184a0 box17503_8_gram939_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa2877296a2859285978182a0958050a8a087a28591849084718387a184a082a0a08787a5 box17503_8_gram939_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa2877296a2859285978182a0958050a8a087a285 box17503_8_gram939_run16_eq (box17503_8_gram939_run24_eq)))

def box17503_8_gram939 : Tree 11 := .close 26 0xa2877296a2859285978182a0958050a8a087a28591849084718387a184a082a0a08787a575a1a25175a851a887a3a381408184a0
private theorem box17503_8_gram939_checked : box17503_8_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram938_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram939_run (by decide +kernel)

private def box17503_8_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram938_right.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a28572859184a97487a175a174a197819381745184a082a071a8a08787a5918475a154a14081a25184a075a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram940_run0 : Option (Grid 11) := box17503_8_gram940_run0Rows.map Grid.ofRows
private theorem box17503_8_gram940_run0_eq : (box17503_8_gram938_right.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a28572859184a97487a175a174a197819381745184a082a071a8a08787a5918475a154a14081a25184a075a851a887a384a1a381a081)) = box17503_8_gram940_run0 := by decide +kernel

private def box17503_8_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram940_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a28572859184a97487a175a174a197819381745184a082a071a8a08787a5918475a154a14081))).map Grid.toRows)
private def box17503_8_gram940_run8 : Option (Grid 11) := box17503_8_gram940_run8Rows.map Grid.ofRows
private theorem box17503_8_gram940_run8_eq : (box17503_8_gram940_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a28572859184a97487a175a174a197819381745184a082a071a8a08787a5918475a154a14081)) = box17503_8_gram940_run8 := by decide +kernel

private def box17503_8_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram940_run8.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a28572859184a97487a175a174a197819381745184a0))).map Grid.toRows)
private def box17503_8_gram940_run16 : Option (Grid 11) := box17503_8_gram940_run16Rows.map Grid.ofRows
private theorem box17503_8_gram940_run16_eq : (box17503_8_gram940_run8.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a28572859184a97487a175a174a197819381745184a0)) = box17503_8_gram940_run16 := by decide +kernel

private def box17503_8_gram940_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram940_run16.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a28572859184))).map Grid.toRows)
private def box17503_8_gram940_run24 : Option (Grid 11) := box17503_8_gram940_run24Rows.map Grid.ofRows
private theorem box17503_8_gram940_run24_eq : (box17503_8_gram940_run16.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a28572859184)) = box17503_8_gram940_run24 := by decide +kernel

private def box17503_8_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram940_run24.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_8_gram940_run32 : Option (Grid 11) := box17503_8_gram940_run32Rows.map Grid.ofRows
private theorem box17503_8_gram940_run32_eq : (box17503_8_gram940_run24.bind (run row17503Orientation.signs 1 0x9321)) = box17503_8_gram940_run32 := by decide +kernel

private theorem box17503_8_gram940_run : box17503_8_gram938_right.bind (run row17503Orientation.signs 33 0x932121a0321021a9a0879276a28572859184a97487a175a174a197819381745184a082a071a8a08787a5918475a154a14081a25184a075a851a887a384a1a381a081) = box17503_8_gram940_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x932121a0321021a9a0879276a28572859184a97487a175a174a197819381745184a082a071a8a08787a5918475a154a14081a25184a075a851a887a384a1a381a081 box17503_8_gram940_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x932121a0321021a9a0879276a28572859184a97487a175a174a197819381745184a082a071a8a08787a5918475a154a14081 box17503_8_gram940_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x932121a0321021a9a0879276a28572859184a97487a175a174a197819381745184a0 box17503_8_gram940_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x932121a0321021a9a0879276a28572859184 box17503_8_gram940_run24_eq (box17503_8_gram940_run32_eq))))

def box17503_8_gram940 : Tree 11 := .close 33 0x932121a0321021a9a0879276a28572859184a97487a175a174a197819381745184a082a071a8a08787a5918475a154a14081a25184a075a851a887a384a1a381a081
private theorem box17503_8_gram940_checked : box17503_8_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram938_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram940_run (by decide +kernel)

def box17503_8_gram938 : Tree 11 := .split 8 0x904191845183408184a084a1a0818031 8 10 (-59235188271883) box17503_8_gram939 box17503_8_gram940
private theorem box17503_8_gram938_checked : box17503_8_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram936_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram938_run box17503_8_gram938_left_eq box17503_8_gram938_right_eq box17503_8_gram939_checked box17503_8_gram940_checked

def box17503_8_gram936 : Tree 11 := .split 4 0x40a153a8a083a381 1 8 (124662301298082) box17503_8_gram937 box17503_8_gram938
private theorem box17503_8_gram936_checked : box17503_8_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram926_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram936_run box17503_8_gram936_left_eq box17503_8_gram936_right_eq box17503_8_gram937_checked box17503_8_gram938_checked

def box17503_8_gram926 : Tree 11 := .split 1 0xa371 8 10 (-71858036567558) box17503_8_gram927 box17503_8_gram936
theorem box17503_8_gram926_checked : box17503_8_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram925_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram926_run box17503_8_gram926_left_eq box17503_8_gram926_right_eq box17503_8_gram927_checked box17503_8_gram936_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

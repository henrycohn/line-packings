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
private def box17503_8_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram366_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_8_gram378_run0 : Option (Grid 11) := box17503_8_gram378_run0Rows.map Grid.ofRows
private theorem box17503_8_gram378_run0_eq : (box17503_8_gram366_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_8_gram378_run0 := by decide +kernel

private theorem box17503_8_gram378_run : box17503_8_gram366_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_8_gram378_run0 :=
  box17503_8_gram378_run0_eq

private def box17503_8_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram378_run0 0 0 8 10 (-71858036567558) false).map Grid.toRows)
private def box17503_8_gram378_left : Option (Grid 11) := box17503_8_gram378_leftRows.map Grid.ofRows
private theorem box17503_8_gram378_left_eq : splitChild? row17503Orientation.signs box17503_8_gram378_run0 0 0 8 10 (-71858036567558) false = box17503_8_gram378_left := by decide +kernel

private def box17503_8_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram378_run0 0 0 8 10 (-71858036567558) true).map Grid.toRows)
private def box17503_8_gram378_right : Option (Grid 11) := box17503_8_gram378_rightRows.map Grid.ofRows
private theorem box17503_8_gram378_right_eq : splitChild? row17503Orientation.signs box17503_8_gram378_run0 0 0 8 10 (-71858036567558) true = box17503_8_gram378_right := by decide +kernel

private theorem box17503_8_gram379_run : box17503_8_gram378_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram378_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram378_left

private def box17503_8_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram378_left 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram379_left : Option (Grid 11) := box17503_8_gram379_leftRows.map Grid.ofRows
private theorem box17503_8_gram379_left_eq : splitChild? row17503Orientation.signs box17503_8_gram378_left 0 0 1 8 (173611780115567) false = box17503_8_gram379_left := by decide +kernel

private def box17503_8_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram378_left 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram379_right : Option (Grid 11) := box17503_8_gram379_rightRows.map Grid.ofRows
private theorem box17503_8_gram379_right_eq : splitChild? row17503Orientation.signs box17503_8_gram378_left 0 0 1 8 (173611780115567) true = box17503_8_gram379_right := by decide +kernel

private def box17503_8_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram379_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031))).map Grid.toRows)
private def box17503_8_gram380_run0 : Option (Grid 11) := box17503_8_gram380_run0Rows.map Grid.ofRows
private theorem box17503_8_gram380_run0_eq : (box17503_8_gram379_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031)) = box17503_8_gram380_run0 := by decide +kernel

private theorem box17503_8_gram380_run : box17503_8_gram379_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031) = box17503_8_gram380_run0 :=
  box17503_8_gram380_run0_eq

private def box17503_8_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram380_run0 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram380_left : Option (Grid 11) := box17503_8_gram380_leftRows.map Grid.ofRows
private theorem box17503_8_gram380_left_eq : splitChild? row17503Orientation.signs box17503_8_gram380_run0 0 0 1 10 (84480884863232) false = box17503_8_gram380_left := by decide +kernel

private def box17503_8_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram380_run0 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram380_right : Option (Grid 11) := box17503_8_gram380_rightRows.map Grid.ofRows
private theorem box17503_8_gram380_right_eq : splitChild? row17503Orientation.signs box17503_8_gram380_run0 0 0 1 10 (84480884863232) true = box17503_8_gram380_right := by decide +kernel

private def box17503_8_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram380_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950879276a2857285a97475a174a19781745182a05187a087918387a175a19381a25151a8918487a384a154a1a381a081))).map Grid.toRows)
private def box17503_8_gram381_run0 : Option (Grid 11) := box17503_8_gram381_run0Rows.map Grid.ofRows
private theorem box17503_8_gram381_run0_eq : (box17503_8_gram380_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950879276a2857285a97475a174a19781745182a05187a087918387a175a19381a25151a8918487a384a154a1a381a081)) = box17503_8_gram381_run0 := by decide +kernel

private def box17503_8_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram381_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950879276a2857285a97475a174a19781745182a05187a087918387a175a19381))).map Grid.toRows)
private def box17503_8_gram381_run8 : Option (Grid 11) := box17503_8_gram381_run8Rows.map Grid.ofRows
private theorem box17503_8_gram381_run8_eq : (box17503_8_gram381_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950879276a2857285a97475a174a19781745182a05187a087918387a175a19381)) = box17503_8_gram381_run8 := by decide +kernel

private def box17503_8_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram381_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950879276a2857285a97475a174a19781))).map Grid.toRows)
private def box17503_8_gram381_run16 : Option (Grid 11) := box17503_8_gram381_run16Rows.map Grid.ofRows
private theorem box17503_8_gram381_run16_eq : (box17503_8_gram381_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a950879276a2857285a97475a174a19781)) = box17503_8_gram381_run16 := by decide +kernel

private def box17503_8_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram381_run16.bind (run row17503Orientation.signs 5 0xa25121a05120a21021a9))).map Grid.toRows)
private def box17503_8_gram381_run24 : Option (Grid 11) := box17503_8_gram381_run24Rows.map Grid.ofRows
private theorem box17503_8_gram381_run24_eq : (box17503_8_gram381_run16.bind (run row17503Orientation.signs 5 0xa25121a05120a21021a9)) = box17503_8_gram381_run24 := by decide +kernel

private theorem box17503_8_gram381_run : box17503_8_gram380_left.bind (run row17503Orientation.signs 29 0xa25121a05120a21021a950879276a2857285a97475a174a19781745182a05187a087918387a175a19381a25151a8918487a384a154a1a381a081) = box17503_8_gram381_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa25121a05120a21021a950879276a2857285a97475a174a19781745182a05187a087918387a175a19381a25151a8918487a384a154a1a381a081 box17503_8_gram381_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa25121a05120a21021a950879276a2857285a97475a174a19781745182a05187a087918387a175a19381 box17503_8_gram381_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a05120a21021a950879276a2857285a97475a174a19781 box17503_8_gram381_run16_eq (box17503_8_gram381_run24_eq)))

def box17503_8_gram381 : Tree 11 := .close 29 0xa25121a05120a21021a950879276a2857285a97475a174a19781745182a05187a087918387a175a19381a25151a8918487a384a154a1a381a081
private theorem box17503_8_gram381_checked : box17503_8_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram380_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram381_run (by decide +kernel)

private def box17503_8_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram380_right.bind (run row17503Orientation.signs 8 0x9276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a2519041518797a4918375a174a140a1748151a8a0875183708387a153a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_8_gram382_run0 : Option (Grid 11) := box17503_8_gram382_run0Rows.map Grid.ofRows
private theorem box17503_8_gram382_run0_eq : (box17503_8_gram380_right.bind (run row17503Orientation.signs 8 0x9276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a2519041518797a4918375a174a140a1748151a8a0875183708387a153a8918487a384a1a381a081a371)) = box17503_8_gram382_run0 := by decide +kernel

private def box17503_8_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram382_run0.bind (run row17503Orientation.signs 8 0x9276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a2519041518797a4918375a174a140a1748151a8a08751837083))).map Grid.toRows)
private def box17503_8_gram382_run8 : Option (Grid 11) := box17503_8_gram382_run8Rows.map Grid.ofRows
private theorem box17503_8_gram382_run8_eq : (box17503_8_gram382_run0.bind (run row17503Orientation.signs 8 0x9276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a2519041518797a4918375a174a140a1748151a8a08751837083)) = box17503_8_gram382_run8 := by decide +kernel

private def box17503_8_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram382_run8.bind (run row17503Orientation.signs 8 0x9276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a2519041518797a49183))).map Grid.toRows)
private def box17503_8_gram382_run16 : Option (Grid 11) := box17503_8_gram382_run16Rows.map Grid.ofRows
private theorem box17503_8_gram382_run16_eq : (box17503_8_gram382_run8.bind (run row17503Orientation.signs 8 0x9276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a2519041518797a49183)) = box17503_8_gram382_run16 := by decide +kernel

private def box17503_8_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram382_run16.bind (run row17503Orientation.signs 8 0x9276a28572a182a021a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_8_gram382_run24 : Option (Grid 11) := box17503_8_gram382_run24Rows.map Grid.ofRows
private theorem box17503_8_gram382_run24_eq : (box17503_8_gram382_run16.bind (run row17503Orientation.signs 8 0x9276a28572a182a021a0a28582a0a28582a0a285)) = box17503_8_gram382_run24 := by decide +kernel

private def box17503_8_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram382_run24.bind (run row17503Orientation.signs 2 0x9276a285))).map Grid.toRows)
private def box17503_8_gram382_run32 : Option (Grid 11) := box17503_8_gram382_run32Rows.map Grid.ofRows
private theorem box17503_8_gram382_run32_eq : (box17503_8_gram382_run24.bind (run row17503Orientation.signs 2 0x9276a285)) = box17503_8_gram382_run32 := by decide +kernel

private theorem box17503_8_gram382_run : box17503_8_gram380_right.bind (run row17503Orientation.signs 34 0x9276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a2519041518797a4918375a174a140a1748151a8a0875183708387a153a8918487a384a1a381a081a371) = box17503_8_gram382_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a2519041518797a4918375a174a140a1748151a8a0875183708387a153a8918487a384a1a381a081a371 box17503_8_gram382_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a2519041518797a4918375a174a140a1748151a8a08751837083 box17503_8_gram382_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a2519041518797a49183 box17503_8_gram382_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9276a28572a182a021a0a28582a0a28582a0a285 box17503_8_gram382_run24_eq (box17503_8_gram382_run32_eq))))

private def box17503_8_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram382_run32 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram382_left : Option (Grid 11) := box17503_8_gram382_leftRows.map Grid.ofRows
private theorem box17503_8_gram382_left_eq : splitChild? row17503Orientation.signs box17503_8_gram382_run32 0 0 8 10 (-84480884863233) false = box17503_8_gram382_left := by decide +kernel

private def box17503_8_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram382_run32 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram382_right : Option (Grid 11) := box17503_8_gram382_rightRows.map Grid.ofRows
private theorem box17503_8_gram382_right_eq : splitChild? row17503Orientation.signs box17503_8_gram382_run32 0 0 8 10 (-84480884863233) true = box17503_8_gram382_right := by decide +kernel

private def box17503_8_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram382_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94150a8a285918491a284a1a980))).map Grid.toRows)
private def box17503_8_gram383_run0 : Option (Grid 11) := box17503_8_gram383_run0Rows.map Grid.ofRows
private theorem box17503_8_gram383_run0_eq : (box17503_8_gram382_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a94150a8a285918491a284a1a980)) = box17503_8_gram383_run0 := by decide +kernel

private def box17503_8_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram383_run0.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_8_gram383_run8 : Option (Grid 11) := box17503_8_gram383_run8Rows.map Grid.ofRows
private theorem box17503_8_gram383_run8_eq : (box17503_8_gram383_run0.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_8_gram383_run8 := by decide +kernel

private theorem box17503_8_gram383_run : box17503_8_gram382_left.bind (run row17503Orientation.signs 11 0x809490a2905292a1a94150a8a285918491a284a1a980) = box17503_8_gram383_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a94150a8a285918491a284a1a980 box17503_8_gram383_run0_eq (box17503_8_gram383_run8_eq)

def box17503_8_gram383 : Tree 11 := .close 11 0x809490a2905292a1a94150a8a285918491a284a1a980
private theorem box17503_8_gram383_checked : box17503_8_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram382_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram383_run (by decide +kernel)

private def box17503_8_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram382_right.bind (run row17503Orientation.signs 8 0x8094905295a192a140a1a981a92121a051a850a8a0879276a285918487a184a172a1a08182a021a0))).map Grid.toRows)
private def box17503_8_gram384_run0 : Option (Grid 11) := box17503_8_gram384_run0Rows.map Grid.ofRows
private theorem box17503_8_gram384_run0_eq : (box17503_8_gram382_right.bind (run row17503Orientation.signs 8 0x8094905295a192a140a1a981a92121a051a850a8a0879276a285918487a184a172a1a08182a021a0)) = box17503_8_gram384_run0 := by decide +kernel

private def box17503_8_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram384_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a140a1a981a92121a051a850a8a0879276))).map Grid.toRows)
private def box17503_8_gram384_run8 : Option (Grid 11) := box17503_8_gram384_run8Rows.map Grid.ofRows
private theorem box17503_8_gram384_run8_eq : (box17503_8_gram384_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a140a1a981a92121a051a850a8a0879276)) = box17503_8_gram384_run8 := by decide +kernel

private def box17503_8_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram384_run8.bind (run row17503Orientation.signs 4 0x8094905295a192a1))).map Grid.toRows)
private def box17503_8_gram384_run16 : Option (Grid 11) := box17503_8_gram384_run16Rows.map Grid.ofRows
private theorem box17503_8_gram384_run16_eq : (box17503_8_gram384_run8.bind (run row17503Orientation.signs 4 0x8094905295a192a1)) = box17503_8_gram384_run16 := by decide +kernel

private theorem box17503_8_gram384_run : box17503_8_gram382_right.bind (run row17503Orientation.signs 20 0x8094905295a192a140a1a981a92121a051a850a8a0879276a285918487a184a172a1a08182a021a0) = box17503_8_gram384_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905295a192a140a1a981a92121a051a850a8a0879276a285918487a184a172a1a08182a021a0 box17503_8_gram384_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905295a192a140a1a981a92121a051a850a8a0879276 box17503_8_gram384_run8_eq (box17503_8_gram384_run16_eq))

def box17503_8_gram384 : Tree 11 := .close 20 0x8094905295a192a140a1a981a92121a051a850a8a0879276a285918487a184a172a1a08182a021a0
private theorem box17503_8_gram384_checked : box17503_8_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram382_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram384_run (by decide +kernel)

def box17503_8_gram382 : Tree 11 := .split 34 0x9276a28572a182a021a0a28582a0a28582a0a28582a0a28582a0a2519041518797a4918375a174a140a1748151a8a0875183708387a153a8918487a384a1a381a081a371 8 10 (-84480884863233) box17503_8_gram383 box17503_8_gram384
private theorem box17503_8_gram382_checked : box17503_8_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram380_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram382_run box17503_8_gram382_left_eq box17503_8_gram382_right_eq box17503_8_gram383_checked box17503_8_gram384_checked

def box17503_8_gram380 : Tree 11 := .split 5 0x518353a8a083a3818031 1 10 (84480884863232) box17503_8_gram381 box17503_8_gram382
private theorem box17503_8_gram380_checked : box17503_8_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram379_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram380_run box17503_8_gram380_left_eq box17503_8_gram380_right_eq box17503_8_gram381_checked box17503_8_gram382_checked

private def box17503_8_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram379_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_8_gram385_run0 : Option (Grid 11) := box17503_8_gram385_run0Rows.map Grid.ofRows
private theorem box17503_8_gram385_run0_eq : (box17503_8_gram379_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram385_run0 := by decide +kernel

private theorem box17503_8_gram385_run : box17503_8_gram379_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram385_run0 :=
  box17503_8_gram385_run0_eq

private def box17503_8_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram385_run0 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram385_left : Option (Grid 11) := box17503_8_gram385_leftRows.map Grid.ofRows
private theorem box17503_8_gram385_left_eq : splitChild? row17503Orientation.signs box17503_8_gram385_run0 0 0 1 10 (84480884863232) false = box17503_8_gram385_left := by decide +kernel

private def box17503_8_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram385_run0 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram385_right : Option (Grid 11) := box17503_8_gram385_rightRows.map Grid.ofRows
private theorem box17503_8_gram385_right_eq : splitChild? row17503Orientation.signs box17503_8_gram385_run0 0 0 1 10 (84480884863232) true = box17503_8_gram385_right := by decide +kernel

private theorem box17503_8_gram386_run : box17503_8_gram385_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram385_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram385_left

private def box17503_8_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram385_left 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram386_left : Option (Grid 11) := box17503_8_gram386_leftRows.map Grid.ofRows
private theorem box17503_8_gram386_left_eq : splitChild? row17503Orientation.signs box17503_8_gram385_left 0 0 8 10 (-84480884863233) false = box17503_8_gram386_left := by decide +kernel

private def box17503_8_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram385_left 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram386_right : Option (Grid 11) := box17503_8_gram386_rightRows.map Grid.ofRows
private theorem box17503_8_gram386_right_eq : splitChild? row17503Orientation.signs box17503_8_gram385_left 0 0 8 10 (-84480884863233) true = box17503_8_gram386_right := by decide +kernel

private def box17503_8_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram386_left.bind (run row17503Orientation.signs 3 0xa08384a1a381))).map Grid.toRows)
private def box17503_8_gram387_run0 : Option (Grid 11) := box17503_8_gram387_run0Rows.map Grid.ofRows
private theorem box17503_8_gram387_run0_eq : (box17503_8_gram386_left.bind (run row17503Orientation.signs 3 0xa08384a1a381)) = box17503_8_gram387_run0 := by decide +kernel

private theorem box17503_8_gram387_run : box17503_8_gram386_left.bind (run row17503Orientation.signs 3 0xa08384a1a381) = box17503_8_gram387_run0 :=
  box17503_8_gram387_run0_eq

private def box17503_8_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram387_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram387_left : Option (Grid 11) := box17503_8_gram387_leftRows.map Grid.ofRows
private theorem box17503_8_gram387_left_eq : splitChild? row17503Orientation.signs box17503_8_gram387_run0 0 0 1 8 (185849149819938) false = box17503_8_gram387_left := by decide +kernel

private def box17503_8_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram387_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram387_right : Option (Grid 11) := box17503_8_gram387_rightRows.map Grid.ofRows
private theorem box17503_8_gram387_right_eq : splitChild? row17503Orientation.signs box17503_8_gram387_run0 0 0 1 8 (185849149819938) true = box17503_8_gram387_right := by decide +kernel

private def box17503_8_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram387_left.bind (run row17503Orientation.signs 8 0x8541512021a992769785954387a175a154a172a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram388_run0 : Option (Grid 11) := box17503_8_gram388_run0Rows.map Grid.ofRows
private theorem box17503_8_gram388_run0_eq : (box17503_8_gram387_left.bind (run row17503Orientation.signs 8 0x8541512021a992769785954387a175a154a172a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031)) = box17503_8_gram388_run0 := by decide +kernel

private def box17503_8_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram388_run0.bind (run row17503Orientation.signs 8 0x8541512021a992769785954387a175a154a172a1a9814381a251215053a851a850a8))).map Grid.toRows)
private def box17503_8_gram388_run8 : Option (Grid 11) := box17503_8_gram388_run8Rows.map Grid.ofRows
private theorem box17503_8_gram388_run8_eq : (box17503_8_gram388_run0.bind (run row17503Orientation.signs 8 0x8541512021a992769785954387a175a154a172a1a9814381a251215053a851a850a8)) = box17503_8_gram388_run8 := by decide +kernel

private def box17503_8_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram388_run8.bind (run row17503Orientation.signs 8 0x8541512021a992769785954387a175a154a1))).map Grid.toRows)
private def box17503_8_gram388_run16 : Option (Grid 11) := box17503_8_gram388_run16Rows.map Grid.ofRows
private theorem box17503_8_gram388_run16_eq : (box17503_8_gram388_run8.bind (run row17503Orientation.signs 8 0x8541512021a992769785954387a175a154a1)) = box17503_8_gram388_run16 := by decide +kernel

private def box17503_8_gram388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram388_run16.bind (run row17503Orientation.signs 1 0x8541))).map Grid.toRows)
private def box17503_8_gram388_run24 : Option (Grid 11) := box17503_8_gram388_run24Rows.map Grid.ofRows
private theorem box17503_8_gram388_run24_eq : (box17503_8_gram388_run16.bind (run row17503Orientation.signs 1 0x8541)) = box17503_8_gram388_run24 := by decide +kernel

private theorem box17503_8_gram388_run : box17503_8_gram387_left.bind (run row17503Orientation.signs 25 0x8541512021a992769785954387a175a154a172a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031) = box17503_8_gram388_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8541512021a992769785954387a175a154a172a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031 box17503_8_gram388_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8541512021a992769785954387a175a154a172a1a9814381a251215053a851a850a8 box17503_8_gram388_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8541512021a992769785954387a175a154a1 box17503_8_gram388_run16_eq (box17503_8_gram388_run24_eq)))

def box17503_8_gram388 : Tree 11 := .close 25 0x8541512021a992769785954387a175a154a172a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031
private theorem box17503_8_gram388_checked : box17503_8_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram387_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram388_run (by decide +kernel)

private def box17503_8_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram387_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a09785954387a175a154a1a251a941215053a891a851a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram389_run0 : Option (Grid 11) := box17503_8_gram389_run0Rows.map Grid.ofRows
private theorem box17503_8_gram389_run0_eq : (box17503_8_gram387_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a09785954387a175a154a1a251a941215053a891a851a850a89384918487a384a1a3814381a0818031)) = box17503_8_gram389_run0 := by decide +kernel

private def box17503_8_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram389_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a09785954387a175a154a1a251a941215053a891a851a850a8))).map Grid.toRows)
private def box17503_8_gram389_run8 : Option (Grid 11) := box17503_8_gram389_run8Rows.map Grid.ofRows
private theorem box17503_8_gram389_run8_eq : (box17503_8_gram389_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a09785954387a175a154a1a251a941215053a891a851a850a8)) = box17503_8_gram389_run8 := by decide +kernel

private def box17503_8_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram389_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a09785954387a175a1))).map Grid.toRows)
private def box17503_8_gram389_run16 : Option (Grid 11) := box17503_8_gram389_run16Rows.map Grid.ofRows
private theorem box17503_8_gram389_run16_eq : (box17503_8_gram389_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a09785954387a175a1)) = box17503_8_gram389_run16 := by decide +kernel

private def box17503_8_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram389_run16.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_8_gram389_run24 : Option (Grid 11) := box17503_8_gram389_run24Rows.map Grid.ofRows
private theorem box17503_8_gram389_run24_eq : (box17503_8_gram389_run16.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_8_gram389_run24 := by decide +kernel

private theorem box17503_8_gram389_run : box17503_8_gram387_right.bind (run row17503Orientation.signs 27 0xa21021a9927697a1a251725121a09785954387a175a154a1a251a941215053a891a851a850a89384918487a384a1a3814381a0818031) = box17503_8_gram389_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa21021a9927697a1a251725121a09785954387a175a154a1a251a941215053a891a851a850a89384918487a384a1a3814381a0818031 box17503_8_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a9927697a1a251725121a09785954387a175a154a1a251a941215053a891a851a850a8 box17503_8_gram389_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a9927697a1a251725121a09785954387a175a1 box17503_8_gram389_run16_eq (box17503_8_gram389_run24_eq)))

def box17503_8_gram389 : Tree 11 := .close 27 0xa21021a9927697a1a251725121a09785954387a175a154a1a251a941215053a891a851a850a89384918487a384a1a3814381a0818031
private theorem box17503_8_gram389_checked : box17503_8_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram387_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram389_run (by decide +kernel)

def box17503_8_gram387 : Tree 11 := .split 3 0xa08384a1a381 1 8 (185849149819938) box17503_8_gram388 box17503_8_gram389
private theorem box17503_8_gram387_checked : box17503_8_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram386_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram387_run box17503_8_gram387_left_eq box17503_8_gram387_right_eq box17503_8_gram388_checked box17503_8_gram389_checked

private def box17503_8_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram386_right.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a08384a1a381))).map Grid.toRows)
private def box17503_8_gram390_run0 : Option (Grid 11) := box17503_8_gram390_run0Rows.map Grid.ofRows
private theorem box17503_8_gram390_run0_eq : (box17503_8_gram386_right.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a08384a1a381)) = box17503_8_gram390_run0 := by decide +kernel

private def box17503_8_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram390_run0.bind (run row17503Orientation.signs 2 0x87a187a5))).map Grid.toRows)
private def box17503_8_gram390_run8 : Option (Grid 11) := box17503_8_gram390_run8Rows.map Grid.ofRows
private theorem box17503_8_gram390_run8_eq : (box17503_8_gram390_run0.bind (run row17503Orientation.signs 2 0x87a187a5)) = box17503_8_gram390_run8 := by decide +kernel

private theorem box17503_8_gram390_run : box17503_8_gram386_right.bind (run row17503Orientation.signs 10 0x87a187a575a1a25151a8518353a8a08384a1a381) = box17503_8_gram390_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x87a187a575a1a25151a8518353a8a08384a1a381 box17503_8_gram390_run0_eq (box17503_8_gram390_run8_eq)

private def box17503_8_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram390_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram390_left : Option (Grid 11) := box17503_8_gram390_leftRows.map Grid.ofRows
private theorem box17503_8_gram390_left_eq : splitChild? row17503Orientation.signs box17503_8_gram390_run8 0 0 1 8 (185849149819938) false = box17503_8_gram390_left := by decide +kernel

private def box17503_8_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram390_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram390_right : Option (Grid 11) := box17503_8_gram390_rightRows.map Grid.ofRows
private theorem box17503_8_gram390_right_eq : splitChild? row17503Orientation.signs box17503_8_gram390_run8 0 0 1 8 (185849149819938) true = box17503_8_gram390_right := by decide +kernel

private def box17503_8_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram390_left.bind (run row17503Orientation.signs 8 0x927692857285954397a175a154a1a981978182a053a851a8a0879384918487a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram391_run0 : Option (Grid 11) := box17503_8_gram391_run0Rows.map Grid.ofRows
private theorem box17503_8_gram391_run0_eq : (box17503_8_gram390_left.bind (run row17503Orientation.signs 8 0x927692857285954397a175a154a1a981978182a053a851a8a0879384918487a184a1a3814381a0818031)) = box17503_8_gram391_run0 := by decide +kernel

private def box17503_8_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram391_run0.bind (run row17503Orientation.signs 8 0x927692857285954397a175a154a1a981978182a053a851a8a087))).map Grid.toRows)
private def box17503_8_gram391_run8 : Option (Grid 11) := box17503_8_gram391_run8Rows.map Grid.ofRows
private theorem box17503_8_gram391_run8_eq : (box17503_8_gram391_run0.bind (run row17503Orientation.signs 8 0x927692857285954397a175a154a1a981978182a053a851a8a087)) = box17503_8_gram391_run8 := by decide +kernel

private def box17503_8_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram391_run8.bind (run row17503Orientation.signs 5 0x927692857285954397a1))).map Grid.toRows)
private def box17503_8_gram391_run16 : Option (Grid 11) := box17503_8_gram391_run16Rows.map Grid.ofRows
private theorem box17503_8_gram391_run16_eq : (box17503_8_gram391_run8.bind (run row17503Orientation.signs 5 0x927692857285954397a1)) = box17503_8_gram391_run16 := by decide +kernel

private theorem box17503_8_gram391_run : box17503_8_gram390_left.bind (run row17503Orientation.signs 21 0x927692857285954397a175a154a1a981978182a053a851a8a0879384918487a184a1a3814381a0818031) = box17503_8_gram391_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x927692857285954397a175a154a1a981978182a053a851a8a0879384918487a184a1a3814381a0818031 box17503_8_gram391_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x927692857285954397a175a154a1a981978182a053a851a8a087 box17503_8_gram391_run8_eq (box17503_8_gram391_run16_eq))

def box17503_8_gram391 : Tree 11 := .close 21 0x927692857285954397a175a154a1a981978182a053a851a8a0879384918487a184a1a3814381a0818031
private theorem box17503_8_gram391_checked : box17503_8_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram390_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram391_run (by decide +kernel)

private def box17503_8_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram390_right.bind (run row17503Orientation.signs 8 0x512021a992769785a285954375a154a143817251a94182a021a091a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_8_gram392_run0 : Option (Grid 11) := box17503_8_gram392_run0Rows.map Grid.ofRows
private theorem box17503_8_gram392_run0_eq : (box17503_8_gram390_right.bind (run row17503Orientation.signs 8 0x512021a992769785a285954375a154a143817251a94182a021a091a851a850a89384918484a14381a0818031)) = box17503_8_gram392_run0 := by decide +kernel

private def box17503_8_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram392_run0.bind (run row17503Orientation.signs 8 0x512021a992769785a285954375a154a143817251a94182a021a091a8))).map Grid.toRows)
private def box17503_8_gram392_run8 : Option (Grid 11) := box17503_8_gram392_run8Rows.map Grid.ofRows
private theorem box17503_8_gram392_run8_eq : (box17503_8_gram392_run0.bind (run row17503Orientation.signs 8 0x512021a992769785a285954375a154a143817251a94182a021a091a8)) = box17503_8_gram392_run8 := by decide +kernel

private def box17503_8_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram392_run8.bind (run row17503Orientation.signs 6 0x512021a992769785a2859543))).map Grid.toRows)
private def box17503_8_gram392_run16 : Option (Grid 11) := box17503_8_gram392_run16Rows.map Grid.ofRows
private theorem box17503_8_gram392_run16_eq : (box17503_8_gram392_run8.bind (run row17503Orientation.signs 6 0x512021a992769785a2859543)) = box17503_8_gram392_run16 := by decide +kernel

private theorem box17503_8_gram392_run : box17503_8_gram390_right.bind (run row17503Orientation.signs 22 0x512021a992769785a285954375a154a143817251a94182a021a091a851a850a89384918484a14381a0818031) = box17503_8_gram392_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x512021a992769785a285954375a154a143817251a94182a021a091a851a850a89384918484a14381a0818031 box17503_8_gram392_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x512021a992769785a285954375a154a143817251a94182a021a091a8 box17503_8_gram392_run8_eq (box17503_8_gram392_run16_eq))

def box17503_8_gram392 : Tree 11 := .close 22 0x512021a992769785a285954375a154a143817251a94182a021a091a851a850a89384918484a14381a0818031
private theorem box17503_8_gram392_checked : box17503_8_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram390_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram392_run (by decide +kernel)

def box17503_8_gram390 : Tree 11 := .split 10 0x87a187a575a1a25151a8518353a8a08384a1a381 1 8 (185849149819938) box17503_8_gram391 box17503_8_gram392
private theorem box17503_8_gram390_checked : box17503_8_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram386_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram390_run box17503_8_gram390_left_eq box17503_8_gram390_right_eq box17503_8_gram391_checked box17503_8_gram392_checked

def box17503_8_gram386 : Tree 11 := .split 0 0x0 8 10 (-84480884863233) box17503_8_gram387 box17503_8_gram390
private theorem box17503_8_gram386_checked : box17503_8_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram385_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram386_run box17503_8_gram386_left_eq box17503_8_gram386_right_eq box17503_8_gram387_checked box17503_8_gram390_checked

private def box17503_8_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram385_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_8_gram393_run0 : Option (Grid 11) := box17503_8_gram393_run0Rows.map Grid.ofRows
private theorem box17503_8_gram393_run0_eq : (box17503_8_gram385_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_8_gram393_run0 := by decide +kernel

private theorem box17503_8_gram393_run : box17503_8_gram385_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_8_gram393_run0 :=
  box17503_8_gram393_run0_eq

private def box17503_8_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram393_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram393_left : Option (Grid 11) := box17503_8_gram393_leftRows.map Grid.ofRows
private theorem box17503_8_gram393_left_eq : splitChild? row17503Orientation.signs box17503_8_gram393_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram393_left := by decide +kernel

private def box17503_8_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram393_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram393_right : Option (Grid 11) := box17503_8_gram393_rightRows.map Grid.ofRows
private theorem box17503_8_gram393_right_eq : splitChild? row17503Orientation.signs box17503_8_gram393_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram393_right := by decide +kernel

private def box17503_8_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram393_left.bind (run row17503Orientation.signs 7 0xa041403154a1438175a851a884a1))).map Grid.toRows)
private def box17503_8_gram394_run0 : Option (Grid 11) := box17503_8_gram394_run0Rows.map Grid.ofRows
private theorem box17503_8_gram394_run0_eq : (box17503_8_gram393_left.bind (run row17503Orientation.signs 7 0xa041403154a1438175a851a884a1)) = box17503_8_gram394_run0 := by decide +kernel

private theorem box17503_8_gram394_run : box17503_8_gram393_left.bind (run row17503Orientation.signs 7 0xa041403154a1438175a851a884a1) = box17503_8_gram394_run0 :=
  box17503_8_gram394_run0_eq

private def box17503_8_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram394_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram394_left : Option (Grid 11) := box17503_8_gram394_leftRows.map Grid.ofRows
private theorem box17503_8_gram394_left_eq : splitChild? row17503Orientation.signs box17503_8_gram394_run0 0 0 1 8 (185849149819938) false = box17503_8_gram394_left := by decide +kernel

private def box17503_8_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram394_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram394_right : Option (Grid 11) := box17503_8_gram394_rightRows.map Grid.ofRows
private theorem box17503_8_gram394_right_eq : splitChild? row17503Orientation.signs box17503_8_gram394_run0 0 0 1 8 (185849149819938) true = box17503_8_gram394_right := by decide +kernel

private def box17503_8_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram394_left.bind (run row17503Orientation.signs 8 0x934242a1a25121a0321021a942989276a9859785a285928595437251425182a021a082a5938487a175a154a14381a25153a851a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram395_run0 : Option (Grid 11) := box17503_8_gram395_run0Rows.map Grid.ofRows
private theorem box17503_8_gram395_run0_eq : (box17503_8_gram394_left.bind (run row17503Orientation.signs 8 0x934242a1a25121a0321021a942989276a9859785a285928595437251425182a021a082a5938487a175a154a14381a25153a851a8918487a384a1a381a0818031)) = box17503_8_gram395_run0 := by decide +kernel

private def box17503_8_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram395_run0.bind (run row17503Orientation.signs 8 0x934242a1a25121a0321021a942989276a9859785a285928595437251425182a021a082a5938487a175a154a14381a251))).map Grid.toRows)
private def box17503_8_gram395_run8 : Option (Grid 11) := box17503_8_gram395_run8Rows.map Grid.ofRows
private theorem box17503_8_gram395_run8_eq : (box17503_8_gram395_run0.bind (run row17503Orientation.signs 8 0x934242a1a25121a0321021a942989276a9859785a285928595437251425182a021a082a5938487a175a154a14381a251)) = box17503_8_gram395_run8 := by decide +kernel

private def box17503_8_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram395_run8.bind (run row17503Orientation.signs 8 0x934242a1a25121a0321021a942989276a9859785a285928595437251425182a0))).map Grid.toRows)
private def box17503_8_gram395_run16 : Option (Grid 11) := box17503_8_gram395_run16Rows.map Grid.ofRows
private theorem box17503_8_gram395_run16_eq : (box17503_8_gram395_run8.bind (run row17503Orientation.signs 8 0x934242a1a25121a0321021a942989276a9859785a285928595437251425182a0)) = box17503_8_gram395_run16 := by decide +kernel

private def box17503_8_gram395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram395_run16.bind (run row17503Orientation.signs 8 0x934242a1a25121a0321021a942989276))).map Grid.toRows)
private def box17503_8_gram395_run24 : Option (Grid 11) := box17503_8_gram395_run24Rows.map Grid.ofRows
private theorem box17503_8_gram395_run24_eq : (box17503_8_gram395_run16.bind (run row17503Orientation.signs 8 0x934242a1a25121a0321021a942989276)) = box17503_8_gram395_run24 := by decide +kernel

private theorem box17503_8_gram395_run : box17503_8_gram394_left.bind (run row17503Orientation.signs 32 0x934242a1a25121a0321021a942989276a9859785a285928595437251425182a021a082a5938487a175a154a14381a25153a851a8918487a384a1a381a0818031) = box17503_8_gram395_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x934242a1a25121a0321021a942989276a9859785a285928595437251425182a021a082a5938487a175a154a14381a25153a851a8918487a384a1a381a0818031 box17503_8_gram395_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x934242a1a25121a0321021a942989276a9859785a285928595437251425182a021a082a5938487a175a154a14381a251 box17503_8_gram395_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x934242a1a25121a0321021a942989276a9859785a285928595437251425182a0 box17503_8_gram395_run16_eq (box17503_8_gram395_run24_eq)))

def box17503_8_gram395 : Tree 11 := .close 32 0x934242a1a25121a0321021a942989276a9859785a285928595437251425182a021a082a5938487a175a154a14381a25153a851a8918487a384a1a381a0818031
private theorem box17503_8_gram395_checked : box17503_8_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram394_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram395_run (by decide +kernel)

private def box17503_8_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram394_right.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084954397a175a174a154a190a143817451a251a9419041215053a891a851a850a89384918484a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram396_run0 : Option (Grid 11) := box17503_8_gram396_run0Rows.map Grid.ofRows
private theorem box17503_8_gram396_run0_eq : (box17503_8_gram394_right.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084954397a175a174a154a190a143817451a251a9419041215053a891a851a850a89384918484a140a1a3814381a0818031)) = box17503_8_gram396_run0 := by decide +kernel

private def box17503_8_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram396_run0.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084954397a175a174a154a190a143817451a251a9419041215053a891a851a850a8))).map Grid.toRows)
private def box17503_8_gram396_run8 : Option (Grid 11) := box17503_8_gram396_run8Rows.map Grid.ofRows
private theorem box17503_8_gram396_run8_eq : (box17503_8_gram396_run0.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084954397a175a174a154a190a143817451a251a9419041215053a891a851a850a8)) = box17503_8_gram396_run8 := by decide +kernel

private def box17503_8_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram396_run8.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084954397a175a174a154a190a143817451))).map Grid.toRows)
private def box17503_8_gram396_run16 : Option (Grid 11) := box17503_8_gram396_run16Rows.map Grid.ofRows
private theorem box17503_8_gram396_run16_eq : (box17503_8_gram396_run8.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084954397a175a174a154a190a143817451)) = box17503_8_gram396_run16 := by decide +kernel

private def box17503_8_gram396_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram396_run16.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084))).map Grid.toRows)
private def box17503_8_gram396_run24 : Option (Grid 11) := box17503_8_gram396_run24Rows.map Grid.ofRows
private theorem box17503_8_gram396_run24_eq : (box17503_8_gram396_run16.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084)) = box17503_8_gram396_run24 := by decide +kernel

private def box17503_8_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram396_run24.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a0321042969276))).map Grid.toRows)
private def box17503_8_gram396_run32 : Option (Grid 11) := box17503_8_gram396_run32Rows.map Grid.ofRows
private theorem box17503_8_gram396_run32_eq : (box17503_8_gram396_run24.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a0321042969276)) = box17503_8_gram396_run32 := by decide +kernel

private def box17503_8_gram396_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram396_run32.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1))).map Grid.toRows)
private def box17503_8_gram396_run40 : Option (Grid 11) := box17503_8_gram396_run40Rows.map Grid.ofRows
private theorem box17503_8_gram396_run40_eq : (box17503_8_gram396_run32.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1)) = box17503_8_gram396_run40 := by decide +kernel

private def box17503_8_gram396_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram396_run40.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098))).map Grid.toRows)
private def box17503_8_gram396_run48 : Option (Grid 11) := box17503_8_gram396_run48Rows.map Grid.ofRows
private theorem box17503_8_gram396_run48_eq : (box17503_8_gram396_run40.bind (run row17503Orientation.signs 8 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098)) = box17503_8_gram396_run48 := by decide +kernel

private def box17503_8_gram396_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram396_run48.bind (run row17503Orientation.signs 6 0x7092976297a192a170a1a251))).map Grid.toRows)
private def box17503_8_gram396_run56 : Option (Grid 11) := box17503_8_gram396_run56Rows.map Grid.ofRows
private theorem box17503_8_gram396_run56_eq : (box17503_8_gram396_run48.bind (run row17503Orientation.signs 6 0x7092976297a192a170a1a251)) = box17503_8_gram396_run56 := by decide +kernel

private theorem box17503_8_gram396_run : box17503_8_gram394_right.bind (run row17503Orientation.signs 62 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084954397a175a174a154a190a143817451a251a9419041215053a891a851a850a89384918484a140a1a3814381a0818031) = box17503_8_gram396_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084954397a175a174a154a190a143817451a251a9419041215053a891a851a850a89384918484a140a1a3814381a0818031 box17503_8_gram396_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084954397a175a174a154a190a143817451a251a9419041215053a891a851a850a8 box17503_8_gram396_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084954397a175a174a154a190a143817451 box17503_8_gram396_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084 box17503_8_gram396_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a0321042969276 box17503_8_gram396_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1 box17503_8_gram396_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098 box17503_8_gram396_run48_eq (box17503_8_gram396_run56_eq)))))))

def box17503_8_gram396 : Tree 11 := .close 62 0x7092976297a192a170a1a2517251a941a0412130a920321021a94098729692763294924391a2905292a142a1a25172514251502121a032104296927692a1a251725121a064a771a493849084954397a175a174a154a190a143817451a251a9419041215053a891a851a850a89384918484a140a1a3814381a0818031
private theorem box17503_8_gram396_checked : box17503_8_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram394_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram396_run (by decide +kernel)

def box17503_8_gram394 : Tree 11 := .split 7 0xa041403154a1438175a851a884a1 1 8 (185849149819938) box17503_8_gram395 box17503_8_gram396
private theorem box17503_8_gram394_checked : box17503_8_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram393_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram394_run box17503_8_gram394_left_eq box17503_8_gram394_right_eq box17503_8_gram395_checked box17503_8_gram396_checked

private def box17503_8_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram393_right.bind (run row17503Orientation.signs 8 0x97a474a1745187a575a154a1a25191a851a8a083a381))).map Grid.toRows)
private def box17503_8_gram397_run0 : Option (Grid 11) := box17503_8_gram397_run0Rows.map Grid.ofRows
private theorem box17503_8_gram397_run0_eq : (box17503_8_gram393_right.bind (run row17503Orientation.signs 8 0x97a474a1745187a575a154a1a25191a851a8a083a381)) = box17503_8_gram397_run0 := by decide +kernel

private def box17503_8_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram397_run0.bind (run row17503Orientation.signs 3 0x97a474a17451))).map Grid.toRows)
private def box17503_8_gram397_run8 : Option (Grid 11) := box17503_8_gram397_run8Rows.map Grid.ofRows
private theorem box17503_8_gram397_run8_eq : (box17503_8_gram397_run0.bind (run row17503Orientation.signs 3 0x97a474a17451)) = box17503_8_gram397_run8 := by decide +kernel

private theorem box17503_8_gram397_run : box17503_8_gram393_right.bind (run row17503Orientation.signs 11 0x97a474a1745187a575a154a1a25191a851a8a083a381) = box17503_8_gram397_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x97a474a1745187a575a154a1a25191a851a8a083a381 box17503_8_gram397_run0_eq (box17503_8_gram397_run8_eq)

private def box17503_8_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram397_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram397_left : Option (Grid 11) := box17503_8_gram397_leftRows.map Grid.ofRows
private theorem box17503_8_gram397_left_eq : splitChild? row17503Orientation.signs box17503_8_gram397_run8 0 0 1 8 (185849149819938) false = box17503_8_gram397_left := by decide +kernel

private def box17503_8_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram397_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram397_right : Option (Grid 11) := box17503_8_gram397_rightRows.map Grid.ofRows
private theorem box17503_8_gram397_right_eq : splitChild? row17503Orientation.signs box17503_8_gram397_run8 0 0 1 8 (185849149819938) true = box17503_8_gram397_right := by decide +kernel

private def box17503_8_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram397_left.bind (run row17503Orientation.signs 8 0x9052502121a021a992769785a28592859084954375a154a1a9819381438140817251903182a0215053a851a850a8918487a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram398_run0 : Option (Grid 11) := box17503_8_gram398_run0Rows.map Grid.ofRows
private theorem box17503_8_gram398_run0_eq : (box17503_8_gram397_left.bind (run row17503Orientation.signs 8 0x9052502121a021a992769785a28592859084954375a154a1a9819381438140817251903182a0215053a851a850a8918487a184a1a3819381a0818031)) = box17503_8_gram398_run0 := by decide +kernel

private def box17503_8_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram398_run0.bind (run row17503Orientation.signs 8 0x9052502121a021a992769785a28592859084954375a154a1a9819381438140817251903182a0215053a851a8))).map Grid.toRows)
private def box17503_8_gram398_run8 : Option (Grid 11) := box17503_8_gram398_run8Rows.map Grid.ofRows
private theorem box17503_8_gram398_run8_eq : (box17503_8_gram398_run0.bind (run row17503Orientation.signs 8 0x9052502121a021a992769785a28592859084954375a154a1a9819381438140817251903182a0215053a851a8)) = box17503_8_gram398_run8 := by decide +kernel

private def box17503_8_gram398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram398_run8.bind (run row17503Orientation.signs 8 0x9052502121a021a992769785a28592859084954375a154a1a9819381))).map Grid.toRows)
private def box17503_8_gram398_run16 : Option (Grid 11) := box17503_8_gram398_run16Rows.map Grid.ofRows
private theorem box17503_8_gram398_run16_eq : (box17503_8_gram398_run8.bind (run row17503Orientation.signs 8 0x9052502121a021a992769785a28592859084954375a154a1a9819381)) = box17503_8_gram398_run16 := by decide +kernel

private def box17503_8_gram398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram398_run16.bind (run row17503Orientation.signs 6 0x9052502121a021a992769785))).map Grid.toRows)
private def box17503_8_gram398_run24 : Option (Grid 11) := box17503_8_gram398_run24Rows.map Grid.ofRows
private theorem box17503_8_gram398_run24_eq : (box17503_8_gram398_run16.bind (run row17503Orientation.signs 6 0x9052502121a021a992769785)) = box17503_8_gram398_run24 := by decide +kernel

private theorem box17503_8_gram398_run : box17503_8_gram397_left.bind (run row17503Orientation.signs 30 0x9052502121a021a992769785a28592859084954375a154a1a9819381438140817251903182a0215053a851a850a8918487a184a1a3819381a0818031) = box17503_8_gram398_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9052502121a021a992769785a28592859084954375a154a1a9819381438140817251903182a0215053a851a850a8918487a184a1a3819381a0818031 box17503_8_gram398_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9052502121a021a992769785a28592859084954375a154a1a9819381438140817251903182a0215053a851a8 box17503_8_gram398_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9052502121a021a992769785a28592859084954375a154a1a9819381 box17503_8_gram398_run16_eq (box17503_8_gram398_run24_eq)))

def box17503_8_gram398 : Tree 11 := .close 30 0x9052502121a021a992769785a28592859084954375a154a1a9819381438140817251903182a0215053a851a850a8918487a184a1a3819381a0818031
private theorem box17503_8_gram398_checked : box17503_8_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram397_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram398_run (by decide +kernel)

private def box17503_8_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram397_right.bind (run row17503Orientation.signs 8 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a072969276a28592859543725182a021a0a285938454a14381a94182a053a891a851a850a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram399_run0 : Option (Grid 11) := box17503_8_gram399_run0Rows.map Grid.ofRows
private theorem box17503_8_gram399_run0_eq : (box17503_8_gram397_right.bind (run row17503Orientation.signs 8 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a072969276a28592859543725182a021a0a285938454a14381a94182a053a891a851a850a890a4918484a140a1a381a0818031)) = box17503_8_gram399_run0 := by decide +kernel

private def box17503_8_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram399_run0.bind (run row17503Orientation.signs 8 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a072969276a28592859543725182a021a0a285938454a14381a94182a053a891a851a8))).map Grid.toRows)
private def box17503_8_gram399_run8 : Option (Grid 11) := box17503_8_gram399_run8Rows.map Grid.ofRows
private theorem box17503_8_gram399_run8_eq : (box17503_8_gram399_run0.bind (run row17503Orientation.signs 8 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a072969276a28592859543725182a021a0a285938454a14381a94182a053a891a851a8)) = box17503_8_gram399_run8 := by decide +kernel

private def box17503_8_gram399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram399_run8.bind (run row17503Orientation.signs 8 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a072969276a28592859543725182a021a0a285))).map Grid.toRows)
private def box17503_8_gram399_run16 : Option (Grid 11) := box17503_8_gram399_run16Rows.map Grid.ofRows
private theorem box17503_8_gram399_run16_eq : (box17503_8_gram399_run8.bind (run row17503Orientation.signs 8 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a072969276a28592859543725182a021a0a285)) = box17503_8_gram399_run16 := by decide +kernel

private def box17503_8_gram399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram399_run16.bind (run row17503Orientation.signs 8 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a07296))).map Grid.toRows)
private def box17503_8_gram399_run24 : Option (Grid 11) := box17503_8_gram399_run24Rows.map Grid.ofRows
private theorem box17503_8_gram399_run24_eq : (box17503_8_gram399_run16.bind (run row17503Orientation.signs 8 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a07296)) = box17503_8_gram399_run24 := by decide +kernel

private def box17503_8_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram399_run24.bind (run row17503Orientation.signs 8 0x809490a29052a941a04140989276a285928591a2))).map Grid.toRows)
private def box17503_8_gram399_run32 : Option (Grid 11) := box17503_8_gram399_run32Rows.map Grid.ofRows
private theorem box17503_8_gram399_run32_eq : (box17503_8_gram399_run24.bind (run row17503Orientation.signs 8 0x809490a29052a941a04140989276a285928591a2)) = box17503_8_gram399_run32 := by decide +kernel

private def box17503_8_gram399_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram399_run32.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_8_gram399_run40 : Option (Grid 11) := box17503_8_gram399_run40Rows.map Grid.ofRows
private theorem box17503_8_gram399_run40_eq : (box17503_8_gram399_run32.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_8_gram399_run40 := by decide +kernel

private theorem box17503_8_gram399_run : box17503_8_gram397_right.bind (run row17503Orientation.signs 42 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a072969276a28592859543725182a021a0a285938454a14381a94182a053a891a851a850a890a4918484a140a1a381a0818031) = box17503_8_gram399_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a072969276a28592859543725182a021a0a285938454a14381a94182a053a891a851a850a890a4918484a140a1a381a0818031 box17503_8_gram399_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a072969276a28592859543725182a021a0a285938454a14381a94182a053a891a851a8 box17503_8_gram399_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a072969276a28592859543725182a021a0a285 box17503_8_gram399_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a07296 box17503_8_gram399_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a29052a941a04140989276a285928591a2 box17503_8_gram399_run32_eq (box17503_8_gram399_run40_eq)))))

def box17503_8_gram399 : Tree 11 := .close 42 0x809490a29052a941a04140989276a285928591a2905292a1a2517251502182a021a072969276a28592859543725182a021a0a285938454a14381a94182a053a891a851a850a890a4918484a140a1a381a0818031
private theorem box17503_8_gram399_checked : box17503_8_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram397_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram399_run (by decide +kernel)

def box17503_8_gram397 : Tree 11 := .split 11 0x97a474a1745187a575a154a1a25191a851a8a083a381 1 8 (185849149819938) box17503_8_gram398 box17503_8_gram399
private theorem box17503_8_gram397_checked : box17503_8_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram393_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram397_run box17503_8_gram397_left_eq box17503_8_gram397_right_eq box17503_8_gram398_checked box17503_8_gram399_checked

def box17503_8_gram393 : Tree 11 := .split 1 0x51a4 8 10 (-84480884863233) box17503_8_gram394 box17503_8_gram397
private theorem box17503_8_gram393_checked : box17503_8_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram385_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram393_run box17503_8_gram393_left_eq box17503_8_gram393_right_eq box17503_8_gram394_checked box17503_8_gram397_checked

def box17503_8_gram385 : Tree 11 := .split 1 0x8431 1 10 (84480884863232) box17503_8_gram386 box17503_8_gram393
private theorem box17503_8_gram385_checked : box17503_8_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram379_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram385_run box17503_8_gram385_left_eq box17503_8_gram385_right_eq box17503_8_gram386_checked box17503_8_gram393_checked

def box17503_8_gram379 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram380 box17503_8_gram385
private theorem box17503_8_gram379_checked : box17503_8_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram378_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram379_run box17503_8_gram379_left_eq box17503_8_gram379_right_eq box17503_8_gram380_checked box17503_8_gram385_checked

private theorem box17503_8_gram400_run : box17503_8_gram378_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram378_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram378_right

private def box17503_8_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram378_right 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram400_left : Option (Grid 11) := box17503_8_gram400_leftRows.map Grid.ofRows
private theorem box17503_8_gram400_left_eq : splitChild? row17503Orientation.signs box17503_8_gram378_right 0 0 1 8 (173611780115567) false = box17503_8_gram400_left := by decide +kernel

private def box17503_8_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram378_right 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram400_right : Option (Grid 11) := box17503_8_gram400_rightRows.map Grid.ofRows
private theorem box17503_8_gram400_right_eq : splitChild? row17503Orientation.signs box17503_8_gram378_right 0 0 1 8 (173611780115567) true = box17503_8_gram400_right := by decide +kernel

private def box17503_8_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram400_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a2859183708387a140a19381745182a0a08787a575a154a1a25151a870a891835183a08153a8918487a3a08384a1a3818031))).map Grid.toRows)
private def box17503_8_gram401_run0 : Option (Grid 11) := box17503_8_gram401_run0Rows.map Grid.ofRows
private theorem box17503_8_gram401_run0_eq : (box17503_8_gram400_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a2859183708387a140a19381745182a0a08787a575a154a1a25151a870a891835183a08153a8918487a3a08384a1a3818031)) = box17503_8_gram401_run0 := by decide +kernel

private def box17503_8_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram401_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a2859183708387a140a19381745182a0a08787a575a154a1a25151a870a891835183))).map Grid.toRows)
private def box17503_8_gram401_run8 : Option (Grid 11) := box17503_8_gram401_run8Rows.map Grid.ofRows
private theorem box17503_8_gram401_run8_eq : (box17503_8_gram401_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a2859183708387a140a19381745182a0a08787a575a154a1a25151a870a891835183)) = box17503_8_gram401_run8 := by decide +kernel

private def box17503_8_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram401_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a2859183708387a140a19381745182a0a087))).map Grid.toRows)
private def box17503_8_gram401_run16 : Option (Grid 11) := box17503_8_gram401_run16Rows.map Grid.ofRows
private theorem box17503_8_gram401_run16_eq : (box17503_8_gram401_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a2859183708387a140a19381745182a0a087)) = box17503_8_gram401_run16 := by decide +kernel

private def box17503_8_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram401_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a285))).map Grid.toRows)
private def box17503_8_gram401_run24 : Option (Grid 11) := box17503_8_gram401_run24Rows.map Grid.ofRows
private theorem box17503_8_gram401_run24_eq : (box17503_8_gram401_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a285)) = box17503_8_gram401_run24 := by decide +kernel

private def box17503_8_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram401_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a1))).map Grid.toRows)
private def box17503_8_gram401_run32 : Option (Grid 11) := box17503_8_gram401_run32Rows.map Grid.ofRows
private theorem box17503_8_gram401_run32_eq : (box17503_8_gram401_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a1)) = box17503_8_gram401_run32 := by decide +kernel

private theorem box17503_8_gram401_run : box17503_8_gram400_left.bind (run row17503Orientation.signs 40 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a2859183708387a140a19381745182a0a08787a575a154a1a25151a870a891835183a08153a8918487a3a08384a1a3818031) = box17503_8_gram401_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a2859183708387a140a19381745182a0a08787a575a154a1a25151a870a891835183a08153a8918487a3a08384a1a3818031 box17503_8_gram401_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a2859183708387a140a19381745182a0a08787a575a154a1a25151a870a891835183 box17503_8_gram401_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a2859183708387a140a19381745182a0a087 box17503_8_gram401_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a285 box17503_8_gram401_run24_eq (box17503_8_gram401_run32_eq))))

def box17503_8_gram401 : Tree 11 := .close 40 0xa21021a99276a28572859184a97475a174a1978184a082a071a85187a087a2859183708387a140a19381745182a0a08787a575a154a1a25151a870a891835183a08153a8918487a3a08384a1a3818031
private theorem box17503_8_gram401_checked : box17503_8_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram400_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram401_run (by decide +kernel)

private def box17503_8_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram400_right.bind (run row17503Orientation.signs 4 0xa083a38184318031))).map Grid.toRows)
private def box17503_8_gram402_run0 : Option (Grid 11) := box17503_8_gram402_run0Rows.map Grid.ofRows
private theorem box17503_8_gram402_run0_eq : (box17503_8_gram400_right.bind (run row17503Orientation.signs 4 0xa083a38184318031)) = box17503_8_gram402_run0 := by decide +kernel

private theorem box17503_8_gram402_run : box17503_8_gram400_right.bind (run row17503Orientation.signs 4 0xa083a38184318031) = box17503_8_gram402_run0 :=
  box17503_8_gram402_run0_eq

private def box17503_8_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram402_run0 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram402_left : Option (Grid 11) := box17503_8_gram402_leftRows.map Grid.ofRows
private theorem box17503_8_gram402_left_eq : splitChild? row17503Orientation.signs box17503_8_gram402_run0 0 0 1 10 (84480884863232) false = box17503_8_gram402_left := by decide +kernel

private def box17503_8_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram402_run0 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram402_right : Option (Grid 11) := box17503_8_gram402_rightRows.map Grid.ofRows
private theorem box17503_8_gram402_right_eq : splitChild? row17503Orientation.signs box17503_8_gram402_run0 0 0 1 10 (84480884863232) true = box17503_8_gram402_right := by decide +kernel

private def box17503_8_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram402_left.bind (run row17503Orientation.signs 8 0x9183938191839381918487a3918384a1a381a371))).map Grid.toRows)
private def box17503_8_gram403_run0 : Option (Grid 11) := box17503_8_gram403_run0Rows.map Grid.ofRows
private theorem box17503_8_gram403_run0_eq : (box17503_8_gram402_left.bind (run row17503Orientation.signs 8 0x9183938191839381918487a3918384a1a381a371)) = box17503_8_gram403_run0 := by decide +kernel

private def box17503_8_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram403_run0.bind (run row17503Orientation.signs 2 0x91839381))).map Grid.toRows)
private def box17503_8_gram403_run8 : Option (Grid 11) := box17503_8_gram403_run8Rows.map Grid.ofRows
private theorem box17503_8_gram403_run8_eq : (box17503_8_gram403_run0.bind (run row17503Orientation.signs 2 0x91839381)) = box17503_8_gram403_run8 := by decide +kernel

private theorem box17503_8_gram403_run : box17503_8_gram402_left.bind (run row17503Orientation.signs 10 0x9183938191839381918487a3918384a1a381a371) = box17503_8_gram403_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9183938191839381918487a3918384a1a381a371 box17503_8_gram403_run0_eq (box17503_8_gram403_run8_eq)

private def box17503_8_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram403_run8 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram403_left : Option (Grid 11) := box17503_8_gram403_leftRows.map Grid.ofRows
private theorem box17503_8_gram403_left_eq : splitChild? row17503Orientation.signs box17503_8_gram403_run8 0 0 8 10 (-59235188271883) false = box17503_8_gram403_left := by decide +kernel

private def box17503_8_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram403_run8 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram403_right : Option (Grid 11) := box17503_8_gram403_rightRows.map Grid.ofRows
private theorem box17503_8_gram403_right_eq : splitChild? row17503Orientation.signs box17503_8_gram403_run8 0 0 8 10 (-59235188271883) true = box17503_8_gram403_right := by decide +kernel

private def box17503_8_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram403_left.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285728582a0a285a97482a097a475a174a17481a25175a851a8a087918487a184a1a081))).map Grid.toRows)
private def box17503_8_gram404_run0 : Option (Grid 11) := box17503_8_gram404_run0Rows.map Grid.ofRows
private theorem box17503_8_gram404_run0_eq : (box17503_8_gram403_left.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285728582a0a285a97482a097a475a174a17481a25175a851a8a087918487a184a1a081)) = box17503_8_gram404_run0 := by decide +kernel

private def box17503_8_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram404_run0.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285728582a0a285a97482a097a475a174a17481))).map Grid.toRows)
private def box17503_8_gram404_run8 : Option (Grid 11) := box17503_8_gram404_run8Rows.map Grid.ofRows
private theorem box17503_8_gram404_run8_eq : (box17503_8_gram404_run0.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285728582a0a285a97482a097a475a174a17481)) = box17503_8_gram404_run8 := by decide +kernel

private def box17503_8_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram404_run8.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a2857285))).map Grid.toRows)
private def box17503_8_gram404_run16 : Option (Grid 11) := box17503_8_gram404_run16Rows.map Grid.ofRows
private theorem box17503_8_gram404_run16_eq : (box17503_8_gram404_run8.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a2857285)) = box17503_8_gram404_run16 := by decide +kernel

private theorem box17503_8_gram404_run : box17503_8_gram403_left.bind (run row17503Orientation.signs 24 0x729697a492a1a92121a09276a285728582a0a285a97482a097a475a174a17481a25175a851a8a087918487a184a1a081) = box17503_8_gram404_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x729697a492a1a92121a09276a285728582a0a285a97482a097a475a174a17481a25175a851a8a087918487a184a1a081 box17503_8_gram404_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x729697a492a1a92121a09276a285728582a0a285a97482a097a475a174a17481 box17503_8_gram404_run8_eq (box17503_8_gram404_run16_eq))

def box17503_8_gram404 : Tree 11 := .close 24 0x729697a492a1a92121a09276a285728582a0a285a97482a097a475a174a17481a25175a851a8a087918487a184a1a081
private theorem box17503_8_gram404_checked : box17503_8_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram403_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram404_run (by decide +kernel)

private def box17503_8_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram403_right.bind (run row17503Orientation.signs 8 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7a08791849183708387a184a19381a081))).map Grid.toRows)
private def box17503_8_gram405_run0 : Option (Grid 11) := box17503_8_gram405_run0Rows.map Grid.ofRows
private theorem box17503_8_gram405_run0_eq : (box17503_8_gram403_right.bind (run row17503Orientation.signs 8 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7a08791849183708387a184a19381a081)) = box17503_8_gram405_run0 := by decide +kernel

private def box17503_8_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram405_run0.bind (run row17503Orientation.signs 8 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7))).map Grid.toRows)
private def box17503_8_gram405_run8 : Option (Grid 11) := box17503_8_gram405_run8Rows.map Grid.ofRows
private theorem box17503_8_gram405_run8_eq : (box17503_8_gram405_run0.bind (run row17503Orientation.signs 8 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7)) = box17503_8_gram405_run8 := by decide +kernel

private def box17503_8_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram405_run8.bind (run row17503Orientation.signs 8 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a9749183a08375a174a1978174819381a371))).map Grid.toRows)
private def box17503_8_gram405_run16 : Option (Grid 11) := box17503_8_gram405_run16Rows.map Grid.ofRows
private theorem box17503_8_gram405_run16_eq : (box17503_8_gram405_run8.bind (run row17503Orientation.signs 8 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a9749183a08375a174a1978174819381a371)) = box17503_8_gram405_run16 := by decide +kernel

private def box17503_8_gram405_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram405_run16.bind (run row17503Orientation.signs 8 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a974))).map Grid.toRows)
private def box17503_8_gram405_run24 : Option (Grid 11) := box17503_8_gram405_run24Rows.map Grid.ofRows
private theorem box17503_8_gram405_run24_eq : (box17503_8_gram405_run16.bind (run row17503Orientation.signs 8 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a974)) = box17503_8_gram405_run24 := by decide +kernel

private def box17503_8_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram405_run24.bind (run row17503Orientation.signs 8 0x21a991a89276a2857285a974976297a175a192a1))).map Grid.toRows)
private def box17503_8_gram405_run32 : Option (Grid 11) := box17503_8_gram405_run32Rows.map Grid.ofRows
private theorem box17503_8_gram405_run32_eq : (box17503_8_gram405_run24.bind (run row17503Orientation.signs 8 0x21a991a89276a2857285a974976297a175a192a1)) = box17503_8_gram405_run32 := by decide +kernel

private def box17503_8_gram405_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram405_run32.bind (run row17503Orientation.signs 2 0x21a991a8))).map Grid.toRows)
private def box17503_8_gram405_run40 : Option (Grid 11) := box17503_8_gram405_run40Rows.map Grid.ofRows
private theorem box17503_8_gram405_run40_eq : (box17503_8_gram405_run32.bind (run row17503Orientation.signs 2 0x21a991a8)) = box17503_8_gram405_run40 := by decide +kernel

private theorem box17503_8_gram405_run : box17503_8_gram403_right.bind (run row17503Orientation.signs 42 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7a08791849183708387a184a19381a081) = box17503_8_gram405_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7a08791849183708387a184a19381a081 box17503_8_gram405_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7 box17503_8_gram405_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a9749183a08375a174a1978174819381a371 box17503_8_gram405_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a974 box17503_8_gram405_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x21a991a89276a2857285a974976297a175a192a1 box17503_8_gram405_run32_eq (box17503_8_gram405_run40_eq)))))

def box17503_8_gram405 : Tree 11 := .close 42 0x21a991a89276a2857285a974976297a175a192a1a251725182a021a0518792769184a9749183a08375a174a1978174819381a371a2517251215075a871a851a850a884a7a08791849183708387a184a19381a081
private theorem box17503_8_gram405_checked : box17503_8_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram403_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram405_run (by decide +kernel)

def box17503_8_gram403 : Tree 11 := .split 10 0x9183938191839381918487a3918384a1a381a371 8 10 (-59235188271883) box17503_8_gram404 box17503_8_gram405
private theorem box17503_8_gram403_checked : box17503_8_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram402_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram403_run box17503_8_gram403_left_eq box17503_8_gram403_right_eq box17503_8_gram404_checked box17503_8_gram405_checked

private def box17503_8_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram402_right.bind (run row17503Orientation.signs 4 0x54a151a851a4a371))).map Grid.toRows)
private def box17503_8_gram406_run0 : Option (Grid 11) := box17503_8_gram406_run0Rows.map Grid.ofRows
private theorem box17503_8_gram406_run0_eq : (box17503_8_gram402_right.bind (run row17503Orientation.signs 4 0x54a151a851a4a371)) = box17503_8_gram406_run0 := by decide +kernel

private theorem box17503_8_gram406_run : box17503_8_gram402_right.bind (run row17503Orientation.signs 4 0x54a151a851a4a371) = box17503_8_gram406_run0 :=
  box17503_8_gram406_run0_eq

private def box17503_8_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram406_run0 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram406_left : Option (Grid 11) := box17503_8_gram406_leftRows.map Grid.ofRows
private theorem box17503_8_gram406_left_eq : splitChild? row17503Orientation.signs box17503_8_gram406_run0 0 0 8 10 (-59235188271883) false = box17503_8_gram406_left := by decide +kernel

private def box17503_8_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram406_run0 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram406_right : Option (Grid 11) := box17503_8_gram406_rightRows.map Grid.ofRows
private theorem box17503_8_gram406_right_eq : splitChild? row17503Orientation.signs box17503_8_gram406_run0 0 0 8 10 (-59235188271883) true = box17503_8_gram406_right := by decide +kernel

private def box17503_8_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram406_left.bind (run row17503Orientation.signs 8 0x87a174a187a575a17451a25175a851a887a3a381))).map Grid.toRows)
private def box17503_8_gram407_run0 : Option (Grid 11) := box17503_8_gram407_run0Rows.map Grid.ofRows
private theorem box17503_8_gram407_run0_eq : (box17503_8_gram406_left.bind (run row17503Orientation.signs 8 0x87a174a187a575a17451a25175a851a887a3a381)) = box17503_8_gram407_run0 := by decide +kernel

private def box17503_8_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram407_run0.bind (run row17503Orientation.signs 2 0x87a174a1))).map Grid.toRows)
private def box17503_8_gram407_run8 : Option (Grid 11) := box17503_8_gram407_run8Rows.map Grid.ofRows
private theorem box17503_8_gram407_run8_eq : (box17503_8_gram407_run0.bind (run row17503Orientation.signs 2 0x87a174a1)) = box17503_8_gram407_run8 := by decide +kernel

private theorem box17503_8_gram407_run : box17503_8_gram406_left.bind (run row17503Orientation.signs 10 0x87a174a187a575a17451a25175a851a887a3a381) = box17503_8_gram407_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x87a174a187a575a17451a25175a851a887a3a381 box17503_8_gram407_run0_eq (box17503_8_gram407_run8_eq)

private def box17503_8_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram407_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram407_left : Option (Grid 11) := box17503_8_gram407_leftRows.map Grid.ofRows
private theorem box17503_8_gram407_left_eq : splitChild? row17503Orientation.signs box17503_8_gram407_run8 0 0 1 8 (185849149819938) false = box17503_8_gram407_left := by decide +kernel

private def box17503_8_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram407_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram407_right : Option (Grid 11) := box17503_8_gram407_rightRows.map Grid.ofRows
private theorem box17503_8_gram407_right_eq : splitChild? row17503Orientation.signs box17503_8_gram407_run8 0 0 1 8 (185849149819938) true = box17503_8_gram407_right := by decide +kernel

private def box17503_8_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram407_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a175a154a142a1a981978193814381a251425182a0215075a853a851a850a8a08791849183708387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram408_run0 : Option (Grid 11) := box17503_8_gram408_run0Rows.map Grid.ofRows
private theorem box17503_8_gram408_run0_eq : (box17503_8_gram407_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a175a154a142a1a981978193814381a251425182a0215075a853a851a850a8a08791849183708387a184a1a3819381a0818031)) = box17503_8_gram408_run0 := by decide +kernel

private def box17503_8_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram408_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a175a154a142a1a981978193814381a251425182a0215075a853a851a850a8a0879184))).map Grid.toRows)
private def box17503_8_gram408_run8 : Option (Grid 11) := box17503_8_gram408_run8Rows.map Grid.ofRows
private theorem box17503_8_gram408_run8_eq : (box17503_8_gram408_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a175a154a142a1a981978193814381a251425182a0215075a853a851a850a8a0879184)) = box17503_8_gram408_run8 := by decide +kernel

private def box17503_8_gram408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram408_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a175a154a142a1a981978193814381a2514251))).map Grid.toRows)
private def box17503_8_gram408_run16 : Option (Grid 11) := box17503_8_gram408_run16Rows.map Grid.ofRows
private theorem box17503_8_gram408_run16_eq : (box17503_8_gram408_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a175a154a142a1a981978193814381a2514251)) = box17503_8_gram408_run16 := by decide +kernel

private def box17503_8_gram408_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram408_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a175a1))).map Grid.toRows)
private def box17503_8_gram408_run24 : Option (Grid 11) := box17503_8_gram408_run24Rows.map Grid.ofRows
private theorem box17503_8_gram408_run24_eq : (box17503_8_gram408_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954397a175a1)) = box17503_8_gram408_run24 := by decide +kernel

private def box17503_8_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram408_run24.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_8_gram408_run32 : Option (Grid 11) := box17503_8_gram408_run32Rows.map Grid.ofRows
private theorem box17503_8_gram408_run32_eq : (box17503_8_gram408_run24.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_8_gram408_run32 := by decide +kernel

private theorem box17503_8_gram408_run : box17503_8_gram407_left.bind (run row17503Orientation.signs 35 0x429882a742a772969276a28592857285954397a175a154a142a1a981978193814381a251425182a0215075a853a851a850a8a08791849183708387a184a1a3819381a0818031) = box17503_8_gram408_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x429882a742a772969276a28592857285954397a175a154a142a1a981978193814381a251425182a0215075a853a851a850a8a08791849183708387a184a1a3819381a0818031 box17503_8_gram408_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x429882a742a772969276a28592857285954397a175a154a142a1a981978193814381a251425182a0215075a853a851a850a8a0879184 box17503_8_gram408_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x429882a742a772969276a28592857285954397a175a154a142a1a981978193814381a2514251 box17503_8_gram408_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a772969276a28592857285954397a175a1 box17503_8_gram408_run24_eq (box17503_8_gram408_run32_eq))))

def box17503_8_gram408 : Tree 11 := .close 35 0x429882a742a772969276a28592857285954397a175a154a142a1a981978193814381a251425182a0215075a853a851a850a8a08791849183708387a184a1a3819381a0818031
private theorem box17503_8_gram408_checked : box17503_8_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram407_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram408_run (by decide +kernel)

private def box17503_8_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram407_right.bind (run row17503Orientation.signs 8 0x21a7a2877296a2859285954397a19381a94182a09785a2859183954375a154a19381438182a053a891a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram409_run0 : Option (Grid 11) := box17503_8_gram409_run0Rows.map Grid.ofRows
private theorem box17503_8_gram409_run0_eq : (box17503_8_gram407_right.bind (run row17503Orientation.signs 8 0x21a7a2877296a2859285954397a19381a94182a09785a2859183954375a154a19381438182a053a891a851a8918484a1a381a0818031)) = box17503_8_gram409_run0 := by decide +kernel

private def box17503_8_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram409_run0.bind (run row17503Orientation.signs 8 0x21a7a2877296a2859285954397a19381a94182a09785a2859183954375a154a19381438182a0))).map Grid.toRows)
private def box17503_8_gram409_run8 : Option (Grid 11) := box17503_8_gram409_run8Rows.map Grid.ofRows
private theorem box17503_8_gram409_run8_eq : (box17503_8_gram409_run0.bind (run row17503Orientation.signs 8 0x21a7a2877296a2859285954397a19381a94182a09785a2859183954375a154a19381438182a0)) = box17503_8_gram409_run8 := by decide +kernel

private def box17503_8_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram409_run8.bind (run row17503Orientation.signs 8 0x21a7a2877296a2859285954397a19381a94182a09785))).map Grid.toRows)
private def box17503_8_gram409_run16 : Option (Grid 11) := box17503_8_gram409_run16Rows.map Grid.ofRows
private theorem box17503_8_gram409_run16_eq : (box17503_8_gram409_run8.bind (run row17503Orientation.signs 8 0x21a7a2877296a2859285954397a19381a94182a09785)) = box17503_8_gram409_run16 := by decide +kernel

private def box17503_8_gram409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram409_run16.bind (run row17503Orientation.signs 3 0x21a7a2877296))).map Grid.toRows)
private def box17503_8_gram409_run24 : Option (Grid 11) := box17503_8_gram409_run24Rows.map Grid.ofRows
private theorem box17503_8_gram409_run24_eq : (box17503_8_gram409_run16.bind (run row17503Orientation.signs 3 0x21a7a2877296)) = box17503_8_gram409_run24 := by decide +kernel

private theorem box17503_8_gram409_run : box17503_8_gram407_right.bind (run row17503Orientation.signs 27 0x21a7a2877296a2859285954397a19381a94182a09785a2859183954375a154a19381438182a053a891a851a8918484a1a381a0818031) = box17503_8_gram409_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a7a2877296a2859285954397a19381a94182a09785a2859183954375a154a19381438182a053a891a851a8918484a1a381a0818031 box17503_8_gram409_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7a2877296a2859285954397a19381a94182a09785a2859183954375a154a19381438182a0 box17503_8_gram409_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7a2877296a2859285954397a19381a94182a09785 box17503_8_gram409_run16_eq (box17503_8_gram409_run24_eq)))

def box17503_8_gram409 : Tree 11 := .close 27 0x21a7a2877296a2859285954397a19381a94182a09785a2859183954375a154a19381438182a053a891a851a8918484a1a381a0818031
private theorem box17503_8_gram409_checked : box17503_8_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram407_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram409_run (by decide +kernel)

def box17503_8_gram407 : Tree 11 := .split 10 0x87a174a187a575a17451a25175a851a887a3a381 1 8 (185849149819938) box17503_8_gram408 box17503_8_gram409
private theorem box17503_8_gram407_checked : box17503_8_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram406_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram407_run box17503_8_gram407_left_eq box17503_8_gram407_right_eq box17503_8_gram408_checked box17503_8_gram409_checked

private def box17503_8_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram406_right.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a2859183938182a0a28582a071a8a087918387a175a174a17451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram410_run0 : Option (Grid 11) := box17503_8_gram410_run0Rows.map Grid.ofRows
private theorem box17503_8_gram410_run0_eq : (box17503_8_gram406_right.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a2859183938182a0a28582a071a8a087918387a175a174a17451a25175a851a8918487a384a1a381a081)) = box17503_8_gram410_run0 := by decide +kernel

private def box17503_8_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram410_run0.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a2859183938182a0a28582a071a8a087918387a175a174a17451))).map Grid.toRows)
private def box17503_8_gram410_run8 : Option (Grid 11) := box17503_8_gram410_run8Rows.map Grid.ofRows
private theorem box17503_8_gram410_run8_eq : (box17503_8_gram410_run0.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a2859183938182a0a28582a071a8a087918387a175a174a17451)) = box17503_8_gram410_run8 := by decide +kernel

private def box17503_8_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram410_run8.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_8_gram410_run16 : Option (Grid 11) := box17503_8_gram410_run16Rows.map Grid.ofRows
private theorem box17503_8_gram410_run16_eq : (box17503_8_gram410_run8.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a2859183938182a0a285)) = box17503_8_gram410_run16 := by decide +kernel

private def box17503_8_gram410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram410_run16.bind (run row17503Orientation.signs 3 0xa28591839381))).map Grid.toRows)
private def box17503_8_gram410_run24 : Option (Grid 11) := box17503_8_gram410_run24Rows.map Grid.ofRows
private theorem box17503_8_gram410_run24_eq : (box17503_8_gram410_run16.bind (run row17503Orientation.signs 3 0xa28591839381)) = box17503_8_gram410_run24 := by decide +kernel

private theorem box17503_8_gram410_run : box17503_8_gram406_right.bind (run row17503Orientation.signs 27 0xa2859183938182a0a28582a0a2859183938182a0a28582a071a8a087918387a175a174a17451a25175a851a8918487a384a1a381a081) = box17503_8_gram410_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa2859183938182a0a28582a0a2859183938182a0a28582a071a8a087918387a175a174a17451a25175a851a8918487a384a1a381a081 box17503_8_gram410_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa2859183938182a0a28582a0a2859183938182a0a28582a071a8a087918387a175a174a17451 box17503_8_gram410_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa2859183938182a0a28582a0a2859183938182a0a285 box17503_8_gram410_run16_eq (box17503_8_gram410_run24_eq)))

private def box17503_8_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram410_run24 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram410_left : Option (Grid 11) := box17503_8_gram410_leftRows.map Grid.ofRows
private theorem box17503_8_gram410_left_eq : splitChild? row17503Orientation.signs box17503_8_gram410_run24 0 0 1 8 (185849149819938) false = box17503_8_gram410_left := by decide +kernel

private def box17503_8_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram410_run24 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram410_right : Option (Grid 11) := box17503_8_gram410_rightRows.map Grid.ofRows
private theorem box17503_8_gram410_right_eq : splitChild? row17503Orientation.signs box17503_8_gram410_run24 0 0 1 8 (185849149819938) true = box17503_8_gram410_right := by decide +kernel

private def box17503_8_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram410_left.bind (run row17503Orientation.signs 8 0x512021a950a8a0879276a28572859184a97487a184a19781a081803182a0))).map Grid.toRows)
private def box17503_8_gram411_run0 : Option (Grid 11) := box17503_8_gram411_run0Rows.map Grid.ofRows
private theorem box17503_8_gram411_run0_eq : (box17503_8_gram410_left.bind (run row17503Orientation.signs 8 0x512021a950a8a0879276a28572859184a97487a184a19781a081803182a0)) = box17503_8_gram411_run0 := by decide +kernel

private def box17503_8_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram411_run0.bind (run row17503Orientation.signs 7 0x512021a950a8a0879276a2857285))).map Grid.toRows)
private def box17503_8_gram411_run8 : Option (Grid 11) := box17503_8_gram411_run8Rows.map Grid.ofRows
private theorem box17503_8_gram411_run8_eq : (box17503_8_gram411_run0.bind (run row17503Orientation.signs 7 0x512021a950a8a0879276a2857285)) = box17503_8_gram411_run8 := by decide +kernel

private theorem box17503_8_gram411_run : box17503_8_gram410_left.bind (run row17503Orientation.signs 15 0x512021a950a8a0879276a28572859184a97487a184a19781a081803182a0) = box17503_8_gram411_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x512021a950a8a0879276a28572859184a97487a184a19781a081803182a0 box17503_8_gram411_run0_eq (box17503_8_gram411_run8_eq)

def box17503_8_gram411 : Tree 11 := .close 15 0x512021a950a8a0879276a28572859184a97487a184a19781a081803182a0
private theorem box17503_8_gram411_checked : box17503_8_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram410_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram411_run (by decide +kernel)

private def box17503_8_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram410_right.bind (run row17503Orientation.signs 8 0x927697a192a19781a94121a072859184918384a19381a0818031))).map Grid.toRows)
private def box17503_8_gram412_run0 : Option (Grid 11) := box17503_8_gram412_run0Rows.map Grid.ofRows
private theorem box17503_8_gram412_run0_eq : (box17503_8_gram410_right.bind (run row17503Orientation.signs 8 0x927697a192a19781a94121a072859184918384a19381a0818031)) = box17503_8_gram412_run0 := by decide +kernel

private def box17503_8_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram412_run0.bind (run row17503Orientation.signs 5 0x927697a192a19781a941))).map Grid.toRows)
private def box17503_8_gram412_run8 : Option (Grid 11) := box17503_8_gram412_run8Rows.map Grid.ofRows
private theorem box17503_8_gram412_run8_eq : (box17503_8_gram412_run0.bind (run row17503Orientation.signs 5 0x927697a192a19781a941)) = box17503_8_gram412_run8 := by decide +kernel

private theorem box17503_8_gram412_run : box17503_8_gram410_right.bind (run row17503Orientation.signs 13 0x927697a192a19781a94121a072859184918384a19381a0818031) = box17503_8_gram412_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a19781a94121a072859184918384a19381a0818031 box17503_8_gram412_run0_eq (box17503_8_gram412_run8_eq)

def box17503_8_gram412 : Tree 11 := .close 13 0x927697a192a19781a94121a072859184918384a19381a0818031
private theorem box17503_8_gram412_checked : box17503_8_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram410_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram412_run (by decide +kernel)

def box17503_8_gram410 : Tree 11 := .split 27 0xa2859183938182a0a28582a0a2859183938182a0a28582a071a8a087918387a175a174a17451a25175a851a8918487a384a1a381a081 1 8 (185849149819938) box17503_8_gram411 box17503_8_gram412
private theorem box17503_8_gram410_checked : box17503_8_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram406_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram410_run box17503_8_gram410_left_eq box17503_8_gram410_right_eq box17503_8_gram411_checked box17503_8_gram412_checked

def box17503_8_gram406 : Tree 11 := .split 4 0x54a151a851a4a371 8 10 (-59235188271883) box17503_8_gram407 box17503_8_gram410
private theorem box17503_8_gram406_checked : box17503_8_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram402_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram406_run box17503_8_gram406_left_eq box17503_8_gram406_right_eq box17503_8_gram407_checked box17503_8_gram410_checked

def box17503_8_gram402 : Tree 11 := .split 4 0xa083a38184318031 1 10 (84480884863232) box17503_8_gram403 box17503_8_gram406
private theorem box17503_8_gram402_checked : box17503_8_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram400_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram402_run box17503_8_gram402_left_eq box17503_8_gram402_right_eq box17503_8_gram403_checked box17503_8_gram406_checked

def box17503_8_gram400 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram401 box17503_8_gram402
private theorem box17503_8_gram400_checked : box17503_8_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram378_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram400_run box17503_8_gram400_left_eq box17503_8_gram400_right_eq box17503_8_gram401_checked box17503_8_gram402_checked

def box17503_8_gram378 : Tree 11 := .split 2 0x51a4a371 8 10 (-71858036567558) box17503_8_gram379 box17503_8_gram400
theorem box17503_8_gram378_checked : box17503_8_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram366_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram378_run box17503_8_gram378_left_eq box17503_8_gram378_right_eq box17503_8_gram379_checked box17503_8_gram400_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

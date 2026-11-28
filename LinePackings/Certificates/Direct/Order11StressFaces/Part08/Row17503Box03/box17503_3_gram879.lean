module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram879_run : box17503_3_gram878_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram878_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram878_left

private def box17503_3_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram878_left 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram879_left : Option (Grid 11) := box17503_3_gram879_leftRows.map Grid.ofRows
private theorem box17503_3_gram879_left_eq : splitChild? row17503Orientation.signs box17503_3_gram878_left 0 0 8 10 (-67299320061416) false = box17503_3_gram879_left := by decide +kernel

private def box17503_3_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram878_left 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram879_right : Option (Grid 11) := box17503_3_gram879_rightRows.map Grid.ofRows
private theorem box17503_3_gram879_right_eq : splitChild? row17503Orientation.signs box17503_3_gram878_left 0 0 8 10 (-67299320061416) true = box17503_3_gram879_right := by decide +kernel

private theorem box17503_3_gram880_run : box17503_3_gram879_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram879_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram879_left

private def box17503_3_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram879_left 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram880_left : Option (Grid 11) := box17503_3_gram880_leftRows.map Grid.ofRows
private theorem box17503_3_gram880_left_eq : splitChild? row17503Orientation.signs box17503_3_gram879_left 0 0 1 8 (121256414159129) false = box17503_3_gram880_left := by decide +kernel

private def box17503_3_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram879_left 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram880_right : Option (Grid 11) := box17503_3_gram880_rightRows.map Grid.ofRows
private theorem box17503_3_gram880_right_eq : splitChild? row17503Orientation.signs box17503_3_gram879_left 0 0 1 8 (121256414159129) true = box17503_3_gram880_right := by decide +kernel

private def box17503_3_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram880_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_3_gram881_run0 : Option (Grid 11) := box17503_3_gram881_run0Rows.map Grid.ofRows
private theorem box17503_3_gram881_run0_eq : (box17503_3_gram880_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_3_gram881_run0 := by decide +kernel

private theorem box17503_3_gram881_run : box17503_3_gram880_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_3_gram881_run0 :=
  box17503_3_gram881_run0_eq

private def box17503_3_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram881_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram881_left : Option (Grid 11) := box17503_3_gram881_leftRows.map Grid.ofRows
private theorem box17503_3_gram881_left_eq : splitChild? row17503Orientation.signs box17503_3_gram881_run0 0 0 1 10 (157345831954457) false = box17503_3_gram881_left := by decide +kernel

private def box17503_3_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram881_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram881_right : Option (Grid 11) := box17503_3_gram881_rightRows.map Grid.ofRows
private theorem box17503_3_gram881_right_eq : splitChild? row17503Orientation.signs box17503_3_gram881_run0 0 0 1 10 (157345831954457) true = box17503_3_gram881_right := by decide +kernel

private def box17503_3_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram881_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081))).map Grid.toRows)
private def box17503_3_gram882_run0 : Option (Grid 11) := box17503_3_gram882_run0Rows.map Grid.ofRows
private theorem box17503_3_gram882_run0_eq : (box17503_3_gram881_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081)) = box17503_3_gram882_run0 := by decide +kernel

private theorem box17503_3_gram882_run : box17503_3_gram881_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081) = box17503_3_gram882_run0 :=
  box17503_3_gram882_run0_eq

private def box17503_3_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram882_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram882_left : Option (Grid 11) := box17503_3_gram882_leftRows.map Grid.ofRows
private theorem box17503_3_gram882_left_eq : splitChild? row17503Orientation.signs box17503_3_gram882_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram882_left := by decide +kernel

private def box17503_3_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram882_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram882_right : Option (Grid 11) := box17503_3_gram882_rightRows.map Grid.ofRows
private theorem box17503_3_gram882_right_eq : splitChild? row17503Orientation.signs box17503_3_gram882_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram882_right := by decide +kernel

private def box17503_3_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram882_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9819081a92121a0a920a2859285918495439381438184a082a082a59062605254a14081a25184a0215053a851a850a89084a381408184a0))).map Grid.toRows)
private def box17503_3_gram883_run0 : Option (Grid 11) := box17503_3_gram883_run0Rows.map Grid.ofRows
private theorem box17503_3_gram883_run0_eq : (box17503_3_gram882_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9819081a92121a0a920a2859285918495439381438184a082a082a59062605254a14081a25184a0215053a851a850a89084a381408184a0)) = box17503_3_gram883_run0 := by decide +kernel

private def box17503_3_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram883_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9819081a92121a0a920a2859285918495439381438184a082a082a59062605254a14081a25184a0))).map Grid.toRows)
private def box17503_3_gram883_run8 : Option (Grid 11) := box17503_3_gram883_run8Rows.map Grid.ofRows
private theorem box17503_3_gram883_run8_eq : (box17503_3_gram883_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9819081a92121a0a920a2859285918495439381438184a082a082a59062605254a14081a25184a0)) = box17503_3_gram883_run8 := by decide +kernel

private def box17503_3_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram883_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9819081a92121a0a920a2859285918495439381438184a0))).map Grid.toRows)
private def box17503_3_gram883_run16 : Option (Grid 11) := box17503_3_gram883_run16Rows.map Grid.ofRows
private theorem box17503_3_gram883_run16_eq : (box17503_3_gram883_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9819081a92121a0a920a2859285918495439381438184a0)) = box17503_3_gram883_run16 := by decide +kernel

private def box17503_3_gram883_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram883_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9819081a92121a0))).map Grid.toRows)
private def box17503_3_gram883_run24 : Option (Grid 11) := box17503_3_gram883_run24Rows.map Grid.ofRows
private theorem box17503_3_gram883_run24_eq : (box17503_3_gram883_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9819081a92121a0)) = box17503_3_gram883_run24 := by decide +kernel

private theorem box17503_3_gram883_run : box17503_3_gram882_left.bind (run row17503Orientation.signs 32 0x90a2a092905292a1a9819081a92121a0a920a2859285918495439381438184a082a082a59062605254a14081a25184a0215053a851a850a89084a381408184a0) = box17503_3_gram883_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90a2a092905292a1a9819081a92121a0a920a2859285918495439381438184a082a082a59062605254a14081a25184a0215053a851a850a89084a381408184a0 box17503_3_gram883_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90a2a092905292a1a9819081a92121a0a920a2859285918495439381438184a082a082a59062605254a14081a25184a0 box17503_3_gram883_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2a092905292a1a9819081a92121a0a920a2859285918495439381438184a0 box17503_3_gram883_run16_eq (box17503_3_gram883_run24_eq)))

def box17503_3_gram883 : Tree 11 := .close 32 0x90a2a092905292a1a9819081a92121a0a920a2859285918495439381438184a082a082a59062605254a14081a25184a0215053a851a850a89084a381408184a0
private theorem box17503_3_gram883_checked : box17503_3_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram882_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram883_run (by decide +kernel)

private def box17503_3_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram882_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a285918484a082a09580a25050a89084a08184a0))).map Grid.toRows)
private def box17503_3_gram884_run0 : Option (Grid 11) := box17503_3_gram884_run0Rows.map Grid.ofRows
private theorem box17503_3_gram884_run0_eq : (box17503_3_gram882_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a285918484a082a09580a25050a89084a08184a0)) = box17503_3_gram884_run0 := by decide +kernel

private def box17503_3_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram884_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a98121a0a2859184))).map Grid.toRows)
private def box17503_3_gram884_run8 : Option (Grid 11) := box17503_3_gram884_run8Rows.map Grid.ofRows
private theorem box17503_3_gram884_run8_eq : (box17503_3_gram884_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a98121a0a2859184)) = box17503_3_gram884_run8 := by decide +kernel

private theorem box17503_3_gram884_run : box17503_3_gram882_right.bind (run row17503Orientation.signs 15 0x8094905292a1a98121a0a285918484a082a09580a25050a89084a08184a0) = box17503_3_gram884_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a98121a0a285918484a082a09580a25050a89084a08184a0 box17503_3_gram884_run0_eq (box17503_3_gram884_run8_eq)

def box17503_3_gram884 : Tree 11 := .close 15 0x8094905292a1a98121a0a285918484a082a09580a25050a89084a08184a0
private theorem box17503_3_gram884_checked : box17503_3_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram882_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram884_run (by decide +kernel)

def box17503_3_gram882 : Tree 11 := .split 6 0x904151a4918484a140a1a081 8 10 (-80163107474708) box17503_3_gram883 box17503_3_gram884
private theorem box17503_3_gram882_checked : box17503_3_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram881_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram882_run box17503_3_gram882_left_eq box17503_3_gram882_right_eq box17503_3_gram883_checked box17503_3_gram884_checked

private def box17503_3_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram881_right.bind (run row17503Orientation.signs 5 0xa25050a851a440a1a041))).map Grid.toRows)
private def box17503_3_gram885_run0 : Option (Grid 11) := box17503_3_gram885_run0Rows.map Grid.ofRows
private theorem box17503_3_gram885_run0_eq : (box17503_3_gram881_right.bind (run row17503Orientation.signs 5 0xa25050a851a440a1a041)) = box17503_3_gram885_run0 := by decide +kernel

private theorem box17503_3_gram885_run : box17503_3_gram881_right.bind (run row17503Orientation.signs 5 0xa25050a851a440a1a041) = box17503_3_gram885_run0 :=
  box17503_3_gram885_run0_eq

private def box17503_3_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram885_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram885_left : Option (Grid 11) := box17503_3_gram885_leftRows.map Grid.ofRows
private theorem box17503_3_gram885_left_eq : splitChild? row17503Orientation.signs box17503_3_gram885_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram885_left := by decide +kernel

private def box17503_3_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram885_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram885_right : Option (Grid 11) := box17503_3_gram885_rightRows.map Grid.ofRows
private theorem box17503_3_gram885_right_eq : splitChild? row17503Orientation.signs box17503_3_gram885_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram885_right := by decide +kernel

private def box17503_3_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram885_left.bind (run row17503Orientation.signs 8 0xa9419180a9209184908484909052a285928582a0a285954354a193814381904182a0a25053a851a850a882a5918484a1a381))).map Grid.toRows)
private def box17503_3_gram886_run0 : Option (Grid 11) := box17503_3_gram886_run0Rows.map Grid.ofRows
private theorem box17503_3_gram886_run0_eq : (box17503_3_gram885_left.bind (run row17503Orientation.signs 8 0xa9419180a9209184908484909052a285928582a0a285954354a193814381904182a0a25053a851a850a882a5918484a1a381)) = box17503_3_gram886_run0 := by decide +kernel

private def box17503_3_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram886_run0.bind (run row17503Orientation.signs 8 0xa9419180a9209184908484909052a285928582a0a285954354a193814381904182a0))).map Grid.toRows)
private def box17503_3_gram886_run8 : Option (Grid 11) := box17503_3_gram886_run8Rows.map Grid.ofRows
private theorem box17503_3_gram886_run8_eq : (box17503_3_gram886_run0.bind (run row17503Orientation.signs 8 0xa9419180a9209184908484909052a285928582a0a285954354a193814381904182a0)) = box17503_3_gram886_run8 := by decide +kernel

private def box17503_3_gram886_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram886_run8.bind (run row17503Orientation.signs 8 0xa9419180a9209184908484909052a2859285))).map Grid.toRows)
private def box17503_3_gram886_run16 : Option (Grid 11) := box17503_3_gram886_run16Rows.map Grid.ofRows
private theorem box17503_3_gram886_run16_eq : (box17503_3_gram886_run8.bind (run row17503Orientation.signs 8 0xa9419180a9209184908484909052a2859285)) = box17503_3_gram886_run16 := by decide +kernel

private def box17503_3_gram886_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram886_run16.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_3_gram886_run24 : Option (Grid 11) := box17503_3_gram886_run24Rows.map Grid.ofRows
private theorem box17503_3_gram886_run24_eq : (box17503_3_gram886_run16.bind (run row17503Orientation.signs 1 0xa941)) = box17503_3_gram886_run24 := by decide +kernel

private theorem box17503_3_gram886_run : box17503_3_gram885_left.bind (run row17503Orientation.signs 25 0xa9419180a9209184908484909052a285928582a0a285954354a193814381904182a0a25053a851a850a882a5918484a1a381) = box17503_3_gram886_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa9419180a9209184908484909052a285928582a0a285954354a193814381904182a0a25053a851a850a882a5918484a1a381 box17503_3_gram886_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa9419180a9209184908484909052a285928582a0a285954354a193814381904182a0 box17503_3_gram886_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa9419180a9209184908484909052a2859285 box17503_3_gram886_run16_eq (box17503_3_gram886_run24_eq)))

def box17503_3_gram886 : Tree 11 := .close 25 0xa9419180a9209184908484909052a285928582a0a285954354a193814381904182a0a25053a851a850a882a5918484a1a381
private theorem box17503_3_gram886_checked : box17503_3_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram885_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram886_run (by decide +kernel)

private def box17503_3_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram885_right.bind (run row17503Orientation.signs 8 0xa14242a021a04298a2859285954354a19381438184a082a053a851a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_3_gram887_run0 : Option (Grid 11) := box17503_3_gram887_run0Rows.map Grid.ofRows
private theorem box17503_3_gram887_run0_eq : (box17503_3_gram885_right.bind (run row17503Orientation.signs 8 0xa14242a021a04298a2859285954354a19381438184a082a053a851a8a285918484a140a1a381a08182a0)) = box17503_3_gram887_run0 := by decide +kernel

private def box17503_3_gram887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram887_run0.bind (run row17503Orientation.signs 8 0xa14242a021a04298a2859285954354a19381438184a082a053a8))).map Grid.toRows)
private def box17503_3_gram887_run8 : Option (Grid 11) := box17503_3_gram887_run8Rows.map Grid.ofRows
private theorem box17503_3_gram887_run8_eq : (box17503_3_gram887_run0.bind (run row17503Orientation.signs 8 0xa14242a021a04298a2859285954354a19381438184a082a053a8)) = box17503_3_gram887_run8 := by decide +kernel

private def box17503_3_gram887_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram887_run8.bind (run row17503Orientation.signs 5 0xa14242a021a04298a285))).map Grid.toRows)
private def box17503_3_gram887_run16 : Option (Grid 11) := box17503_3_gram887_run16Rows.map Grid.ofRows
private theorem box17503_3_gram887_run16_eq : (box17503_3_gram887_run8.bind (run row17503Orientation.signs 5 0xa14242a021a04298a285)) = box17503_3_gram887_run16 := by decide +kernel

private theorem box17503_3_gram887_run : box17503_3_gram885_right.bind (run row17503Orientation.signs 21 0xa14242a021a04298a2859285954354a19381438184a082a053a851a8a285918484a140a1a381a08182a0) = box17503_3_gram887_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa14242a021a04298a2859285954354a19381438184a082a053a851a8a285918484a140a1a381a08182a0 box17503_3_gram887_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa14242a021a04298a2859285954354a19381438184a082a053a8 box17503_3_gram887_run8_eq (box17503_3_gram887_run16_eq))

def box17503_3_gram887 : Tree 11 := .close 21 0xa14242a021a04298a2859285954354a19381438184a082a053a851a8a285918484a140a1a381a08182a0
private theorem box17503_3_gram887_checked : box17503_3_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram885_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram887_run (by decide +kernel)

def box17503_3_gram885 : Tree 11 := .split 5 0xa25050a851a440a1a041 8 10 (-80163107474708) box17503_3_gram886 box17503_3_gram887
private theorem box17503_3_gram885_checked : box17503_3_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram881_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram885_run box17503_3_gram885_left_eq box17503_3_gram885_right_eq box17503_3_gram886_checked box17503_3_gram887_checked

def box17503_3_gram881 : Tree 11 := .split 2 0xa0818031 1 10 (157345831954457) box17503_3_gram882 box17503_3_gram885
private theorem box17503_3_gram881_checked : box17503_3_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram880_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram881_run box17503_3_gram881_left_eq box17503_3_gram881_right_eq box17503_3_gram882_checked box17503_3_gram885_checked

private def box17503_3_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram880_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram888_run0 : Option (Grid 11) := box17503_3_gram888_run0Rows.map Grid.ofRows
private theorem box17503_3_gram888_run0_eq : (box17503_3_gram880_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram888_run0 := by decide +kernel

private theorem box17503_3_gram888_run : box17503_3_gram880_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram888_run0 :=
  box17503_3_gram888_run0_eq

private def box17503_3_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram888_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram888_left : Option (Grid 11) := box17503_3_gram888_leftRows.map Grid.ofRows
private theorem box17503_3_gram888_left_eq : splitChild? row17503Orientation.signs box17503_3_gram888_run0 0 0 1 10 (157345831954457) false = box17503_3_gram888_left := by decide +kernel

private def box17503_3_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram888_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram888_right : Option (Grid 11) := box17503_3_gram888_rightRows.map Grid.ofRows
private theorem box17503_3_gram888_right_eq : splitChild? row17503Orientation.signs box17503_3_gram888_run0 0 0 1 10 (157345831954457) true = box17503_3_gram888_right := by decide +kernel

private def box17503_3_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram888_left.bind (run row17503Orientation.signs 4 0x9031938191a451a4))).map Grid.toRows)
private def box17503_3_gram889_run0 : Option (Grid 11) := box17503_3_gram889_run0Rows.map Grid.ofRows
private theorem box17503_3_gram889_run0_eq : (box17503_3_gram888_left.bind (run row17503Orientation.signs 4 0x9031938191a451a4)) = box17503_3_gram889_run0 := by decide +kernel

private theorem box17503_3_gram889_run : box17503_3_gram888_left.bind (run row17503Orientation.signs 4 0x9031938191a451a4) = box17503_3_gram889_run0 :=
  box17503_3_gram889_run0_eq

private def box17503_3_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram889_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram889_left : Option (Grid 11) := box17503_3_gram889_leftRows.map Grid.ofRows
private theorem box17503_3_gram889_left_eq : splitChild? row17503Orientation.signs box17503_3_gram889_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram889_left := by decide +kernel

private def box17503_3_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram889_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram889_right : Option (Grid 11) := box17503_3_gram889_rightRows.map Grid.ofRows
private theorem box17503_3_gram889_right_eq : splitChild? row17503Orientation.signs box17503_3_gram889_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram889_right := by decide +kernel

private def box17503_3_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram889_left.bind (run row17503Orientation.signs 8 0xa28582a0a28591a482a054a1a981a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_3_gram890_run0 : Option (Grid 11) := box17503_3_gram890_run0Rows.map Grid.ofRows
private theorem box17503_3_gram890_run0_eq : (box17503_3_gram889_left.bind (run row17503Orientation.signs 8 0xa28582a0a28591a482a054a1a981a25153a851a884a1a381a081)) = box17503_3_gram890_run0 := by decide +kernel

private def box17503_3_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram890_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28591a482a0))).map Grid.toRows)
private def box17503_3_gram890_run8 : Option (Grid 11) := box17503_3_gram890_run8Rows.map Grid.ofRows
private theorem box17503_3_gram890_run8_eq : (box17503_3_gram890_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28591a482a0)) = box17503_3_gram890_run8 := by decide +kernel

private theorem box17503_3_gram890_run : box17503_3_gram889_left.bind (run row17503Orientation.signs 13 0xa28582a0a28591a482a054a1a981a25153a851a884a1a381a081) = box17503_3_gram890_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28591a482a054a1a981a25153a851a884a1a381a081 box17503_3_gram890_run0_eq (box17503_3_gram890_run8_eq)

private def box17503_3_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram890_run8 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram890_left : Option (Grid 11) := box17503_3_gram890_leftRows.map Grid.ofRows
private theorem box17503_3_gram890_left_eq : splitChild? row17503Orientation.signs box17503_3_gram890_run8 0 0 1 8 (133703210831663) false = box17503_3_gram890_left := by decide +kernel

private def box17503_3_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram890_run8 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram890_right : Option (Grid 11) := box17503_3_gram890_rightRows.map Grid.ofRows
private theorem box17503_3_gram890_right_eq : splitChild? row17503Orientation.signs box17503_3_gram890_run8 0 0 1 8 (133703210831663) true = box17503_3_gram890_right := by decide +kernel

private def box17503_3_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram890_left.bind (run row17503Orientation.signs 8 0x8094905292a1408121a050a89184a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram891_run0 : Option (Grid 11) := box17503_3_gram891_run0Rows.map Grid.ofRows
private theorem box17503_3_gram891_run0_eq : (box17503_3_gram890_left.bind (run row17503Orientation.signs 8 0x8094905292a1408121a050a89184a943954384a1a981a38193814381a0818031)) = box17503_3_gram891_run0 := by decide +kernel

private def box17503_3_gram891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram891_run0.bind (run row17503Orientation.signs 8 0x8094905292a1408121a050a89184a943))).map Grid.toRows)
private def box17503_3_gram891_run8 : Option (Grid 11) := box17503_3_gram891_run8Rows.map Grid.ofRows
private theorem box17503_3_gram891_run8_eq : (box17503_3_gram891_run0.bind (run row17503Orientation.signs 8 0x8094905292a1408121a050a89184a943)) = box17503_3_gram891_run8 := by decide +kernel

private theorem box17503_3_gram891_run : box17503_3_gram890_left.bind (run row17503Orientation.signs 16 0x8094905292a1408121a050a89184a943954384a1a981a38193814381a0818031) = box17503_3_gram891_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8094905292a1408121a050a89184a943954384a1a981a38193814381a0818031 box17503_3_gram891_run0_eq (box17503_3_gram891_run8_eq)

def box17503_3_gram891 : Tree 11 := .close 16 0x8094905292a1408121a050a89184a943954384a1a981a38193814381a0818031
private theorem box17503_3_gram891_checked : box17503_3_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram890_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram891_run (by decide +kernel)

private def box17503_3_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram890_right.bind (run row17503Orientation.signs 8 0x109891a48094a94391a2905292a193819081408121a091a850a8a98591a4a943954384a190a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram892_run0 : Option (Grid 11) := box17503_3_gram892_run0Rows.map Grid.ofRows
private theorem box17503_3_gram892_run0_eq : (box17503_3_gram890_right.bind (run row17503Orientation.signs 8 0x109891a48094a94391a2905292a193819081408121a091a850a8a98591a4a943954384a190a1a981a38193814381a0818031)) = box17503_3_gram892_run0 := by decide +kernel

private def box17503_3_gram892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram892_run0.bind (run row17503Orientation.signs 8 0x109891a48094a94391a2905292a193819081408121a091a850a8a98591a4a9439543))).map Grid.toRows)
private def box17503_3_gram892_run8 : Option (Grid 11) := box17503_3_gram892_run8Rows.map Grid.ofRows
private theorem box17503_3_gram892_run8_eq : (box17503_3_gram892_run0.bind (run row17503Orientation.signs 8 0x109891a48094a94391a2905292a193819081408121a091a850a8a98591a4a9439543)) = box17503_3_gram892_run8 := by decide +kernel

private def box17503_3_gram892_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram892_run8.bind (run row17503Orientation.signs 8 0x109891a48094a94391a2905292a193819081))).map Grid.toRows)
private def box17503_3_gram892_run16 : Option (Grid 11) := box17503_3_gram892_run16Rows.map Grid.ofRows
private theorem box17503_3_gram892_run16_eq : (box17503_3_gram892_run8.bind (run row17503Orientation.signs 8 0x109891a48094a94391a2905292a193819081)) = box17503_3_gram892_run16 := by decide +kernel

private def box17503_3_gram892_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram892_run16.bind (run row17503Orientation.signs 1 0x1098))).map Grid.toRows)
private def box17503_3_gram892_run24 : Option (Grid 11) := box17503_3_gram892_run24Rows.map Grid.ofRows
private theorem box17503_3_gram892_run24_eq : (box17503_3_gram892_run16.bind (run row17503Orientation.signs 1 0x1098)) = box17503_3_gram892_run24 := by decide +kernel

private theorem box17503_3_gram892_run : box17503_3_gram890_right.bind (run row17503Orientation.signs 25 0x109891a48094a94391a2905292a193819081408121a091a850a8a98591a4a943954384a190a1a981a38193814381a0818031) = box17503_3_gram892_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x109891a48094a94391a2905292a193819081408121a091a850a8a98591a4a943954384a190a1a981a38193814381a0818031 box17503_3_gram892_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x109891a48094a94391a2905292a193819081408121a091a850a8a98591a4a9439543 box17503_3_gram892_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x109891a48094a94391a2905292a193819081 box17503_3_gram892_run16_eq (box17503_3_gram892_run24_eq)))

def box17503_3_gram892 : Tree 11 := .close 25 0x109891a48094a94391a2905292a193819081408121a091a850a8a98591a4a943954384a190a1a981a38193814381a0818031
private theorem box17503_3_gram892_checked : box17503_3_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram890_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram892_run (by decide +kernel)

def box17503_3_gram890 : Tree 11 := .split 13 0xa28582a0a28591a482a054a1a981a25153a851a884a1a381a081 1 8 (133703210831663) box17503_3_gram891 box17503_3_gram892
private theorem box17503_3_gram890_checked : box17503_3_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram889_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram890_run box17503_3_gram890_left_eq box17503_3_gram890_right_eq box17503_3_gram891_checked box17503_3_gram892_checked

private def box17503_3_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram889_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_3_gram893_run0 : Option (Grid 11) := box17503_3_gram893_run0Rows.map Grid.ofRows
private theorem box17503_3_gram893_run0_eq : (box17503_3_gram889_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081)) = box17503_3_gram893_run0 := by decide +kernel

private def box17503_3_gram893_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram893_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_3_gram893_run8 : Option (Grid 11) := box17503_3_gram893_run8Rows.map Grid.ofRows
private theorem box17503_3_gram893_run8_eq : (box17503_3_gram893_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_3_gram893_run8 := by decide +kernel

private theorem box17503_3_gram893_run : box17503_3_gram889_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081) = box17503_3_gram893_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a054a1a25153a851a884a1a381a081 box17503_3_gram893_run0_eq (box17503_3_gram893_run8_eq)

private def box17503_3_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram893_run8 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram893_left : Option (Grid 11) := box17503_3_gram893_leftRows.map Grid.ofRows
private theorem box17503_3_gram893_left_eq : splitChild? row17503Orientation.signs box17503_3_gram893_run8 0 0 1 8 (133703210831663) false = box17503_3_gram893_left := by decide +kernel

private def box17503_3_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram893_run8 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram893_right : Option (Grid 11) := box17503_3_gram893_rightRows.map Grid.ofRows
private theorem box17503_3_gram893_right_eq : splitChild? row17503Orientation.signs box17503_3_gram893_run8 0 0 1 8 (133703210831663) true = box17503_3_gram893_right := by decide +kernel

private def box17503_3_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram893_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a050a891849084954384a140a14381a0818031))).map Grid.toRows)
private def box17503_3_gram894_run0 : Option (Grid 11) := box17503_3_gram894_run0Rows.map Grid.ofRows
private theorem box17503_3_gram894_run0_eq : (box17503_3_gram893_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a050a891849084954384a140a14381a0818031)) = box17503_3_gram894_run0 := by decide +kernel

private def box17503_3_gram894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram894_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a050a8))).map Grid.toRows)
private def box17503_3_gram894_run8 : Option (Grid 11) := box17503_3_gram894_run8Rows.map Grid.ofRows
private theorem box17503_3_gram894_run8_eq : (box17503_3_gram894_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908121a050a8)) = box17503_3_gram894_run8 := by decide +kernel

private theorem box17503_3_gram894_run : box17503_3_gram893_left.bind (run row17503Orientation.signs 16 0x90a2a092905292a1a981908121a050a891849084954384a140a14381a0818031) = box17503_3_gram894_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90a2a092905292a1a981908121a050a891849084954384a140a14381a0818031 box17503_3_gram894_run0_eq (box17503_3_gram894_run8_eq)

def box17503_3_gram894 : Tree 11 := .close 16 0x90a2a092905292a1a981908121a050a891849084954384a140a14381a0818031
private theorem box17503_3_gram894_checked : box17503_3_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram893_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram894_run (by decide +kernel)

private def box17503_3_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram893_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a091a850a8a9859184954384a193814381a0818031))).map Grid.toRows)
private def box17503_3_gram895_run0 : Option (Grid 11) := box17503_3_gram895_run0Rows.map Grid.ofRows
private theorem box17503_3_gram895_run0_eq : (box17503_3_gram893_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a091a850a8a9859184954384a193814381a0818031)) = box17503_3_gram895_run0 := by decide +kernel

private def box17503_3_gram895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram895_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a091a850a8))).map Grid.toRows)
private def box17503_3_gram895_run8 : Option (Grid 11) := box17503_3_gram895_run8Rows.map Grid.ofRows
private theorem box17503_3_gram895_run8_eq : (box17503_3_gram895_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a091a850a8)) = box17503_3_gram895_run8 := by decide +kernel

private theorem box17503_3_gram895_run : box17503_3_gram893_right.bind (run row17503Orientation.signs 16 0x8094905292a1a981408121a091a850a8a9859184954384a193814381a0818031) = box17503_3_gram895_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8094905292a1a981408121a091a850a8a9859184954384a193814381a0818031 box17503_3_gram895_run0_eq (box17503_3_gram895_run8_eq)

def box17503_3_gram895 : Tree 11 := .close 16 0x8094905292a1a981408121a091a850a8a9859184954384a193814381a0818031
private theorem box17503_3_gram895_checked : box17503_3_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram893_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram895_run (by decide +kernel)

def box17503_3_gram893 : Tree 11 := .split 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081 1 8 (133703210831663) box17503_3_gram894 box17503_3_gram895
private theorem box17503_3_gram893_checked : box17503_3_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram889_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram893_run box17503_3_gram893_left_eq box17503_3_gram893_right_eq box17503_3_gram894_checked box17503_3_gram895_checked

def box17503_3_gram889 : Tree 11 := .split 4 0x9031938191a451a4 8 10 (-80163107474708) box17503_3_gram890 box17503_3_gram893
private theorem box17503_3_gram889_checked : box17503_3_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram888_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram889_run box17503_3_gram889_left_eq box17503_3_gram889_right_eq box17503_3_gram890_checked box17503_3_gram893_checked

private def box17503_3_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram888_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a4a98191a4))).map Grid.toRows)
private def box17503_3_gram896_run0 : Option (Grid 11) := box17503_3_gram896_run0Rows.map Grid.ofRows
private theorem box17503_3_gram896_run0_eq : (box17503_3_gram888_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a4a98191a4)) = box17503_3_gram896_run0 := by decide +kernel

private theorem box17503_3_gram896_run : box17503_3_gram888_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a4a98191a4) = box17503_3_gram896_run0 :=
  box17503_3_gram896_run0_eq

private def box17503_3_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram896_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram896_left : Option (Grid 11) := box17503_3_gram896_leftRows.map Grid.ofRows
private theorem box17503_3_gram896_left_eq : splitChild? row17503Orientation.signs box17503_3_gram896_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram896_left := by decide +kernel

private def box17503_3_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram896_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram896_right : Option (Grid 11) := box17503_3_gram896_rightRows.map Grid.ofRows
private theorem box17503_3_gram896_right_eq : splitChild? row17503Orientation.signs box17503_3_gram896_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram896_right := by decide +kernel

private def box17503_3_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram896_left.bind (run row17503Orientation.signs 8 0x54a150a153a891a851a884a1a381a081))).map Grid.toRows)
private def box17503_3_gram897_run0 : Option (Grid 11) := box17503_3_gram897_run0Rows.map Grid.ofRows
private theorem box17503_3_gram897_run0_eq : (box17503_3_gram896_left.bind (run row17503Orientation.signs 8 0x54a150a153a891a851a884a1a381a081)) = box17503_3_gram897_run0 := by decide +kernel

private theorem box17503_3_gram897_run : box17503_3_gram896_left.bind (run row17503Orientation.signs 8 0x54a150a153a891a851a884a1a381a081) = box17503_3_gram897_run0 :=
  box17503_3_gram897_run0_eq

private def box17503_3_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram897_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram897_left : Option (Grid 11) := box17503_3_gram897_leftRows.map Grid.ofRows
private theorem box17503_3_gram897_left_eq : splitChild? row17503Orientation.signs box17503_3_gram897_run0 0 0 1 8 (133703210831663) false = box17503_3_gram897_left := by decide +kernel

private def box17503_3_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram897_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram897_right : Option (Grid 11) := box17503_3_gram897_rightRows.map Grid.ofRows
private theorem box17503_3_gram897_right_eq : splitChild? row17503Orientation.signs box17503_3_gram897_run0 0 0 1 8 (133703210831663) true = box17503_3_gram897_right := by decide +kernel

private def box17503_3_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram897_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram898_run0 : Option (Grid 11) := box17503_3_gram898_run0Rows.map Grid.ofRows
private theorem box17503_3_gram898_run0_eq : (box17503_3_gram897_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031)) = box17503_3_gram898_run0 := by decide +kernel

private def box17503_3_gram898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram898_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a943438182a0a25050a8))).map Grid.toRows)
private def box17503_3_gram898_run8 : Option (Grid 11) := box17503_3_gram898_run8Rows.map Grid.ofRows
private theorem box17503_3_gram898_run8_eq : (box17503_3_gram898_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a943438182a0a25050a8)) = box17503_3_gram898_run8 := by decide +kernel

private def box17503_3_gram898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram898_run8.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_3_gram898_run16 : Option (Grid 11) := box17503_3_gram898_run16Rows.map Grid.ofRows
private theorem box17503_3_gram898_run16_eq : (box17503_3_gram898_run8.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_3_gram898_run16 := by decide +kernel

private theorem box17503_3_gram898_run : box17503_3_gram897_left.bind (run row17503Orientation.signs 19 0x321032a921a993a8a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031) = box17503_3_gram898_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031 box17503_3_gram898_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8a28591a4a943438182a0a25050a8 box17503_3_gram898_run8_eq (box17503_3_gram898_run16_eq))

def box17503_3_gram898 : Tree 11 := .close 19 0x321032a921a993a8a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031
private theorem box17503_3_gram898_checked : box17503_3_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram897_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram898_run (by decide +kernel)

private def box17503_3_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram897_right.bind (run row17503Orientation.signs 8 0x905292a19081a9419031215091a8a985a28591a482a0a25095a851a850a8a985a9439543a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram899_run0 : Option (Grid 11) := box17503_3_gram899_run0Rows.map Grid.ofRows
private theorem box17503_3_gram899_run0_eq : (box17503_3_gram897_right.bind (run row17503Orientation.signs 8 0x905292a19081a9419031215091a8a985a28591a482a0a25095a851a850a8a985a9439543a38193814381a0818031)) = box17503_3_gram899_run0 := by decide +kernel

private def box17503_3_gram899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram899_run0.bind (run row17503Orientation.signs 8 0x905292a19081a9419031215091a8a985a28591a482a0a25095a851a850a8))).map Grid.toRows)
private def box17503_3_gram899_run8 : Option (Grid 11) := box17503_3_gram899_run8Rows.map Grid.ofRows
private theorem box17503_3_gram899_run8_eq : (box17503_3_gram899_run0.bind (run row17503Orientation.signs 8 0x905292a19081a9419031215091a8a985a28591a482a0a25095a851a850a8)) = box17503_3_gram899_run8 := by decide +kernel

private def box17503_3_gram899_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram899_run8.bind (run row17503Orientation.signs 7 0x905292a19081a9419031215091a8))).map Grid.toRows)
private def box17503_3_gram899_run16 : Option (Grid 11) := box17503_3_gram899_run16Rows.map Grid.ofRows
private theorem box17503_3_gram899_run16_eq : (box17503_3_gram899_run8.bind (run row17503Orientation.signs 7 0x905292a19081a9419031215091a8)) = box17503_3_gram899_run16 := by decide +kernel

private theorem box17503_3_gram899_run : box17503_3_gram897_right.bind (run row17503Orientation.signs 23 0x905292a19081a9419031215091a8a985a28591a482a0a25095a851a850a8a985a9439543a38193814381a0818031) = box17503_3_gram899_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905292a19081a9419031215091a8a985a28591a482a0a25095a851a850a8a985a9439543a38193814381a0818031 box17503_3_gram899_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a19081a9419031215091a8a985a28591a482a0a25095a851a850a8 box17503_3_gram899_run8_eq (box17503_3_gram899_run16_eq))

def box17503_3_gram899 : Tree 11 := .close 23 0x905292a19081a9419031215091a8a985a28591a482a0a25095a851a850a8a985a9439543a38193814381a0818031
private theorem box17503_3_gram899_checked : box17503_3_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram897_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram899_run (by decide +kernel)

def box17503_3_gram897 : Tree 11 := .split 8 0x54a150a153a891a851a884a1a381a081 1 8 (133703210831663) box17503_3_gram898 box17503_3_gram899
private theorem box17503_3_gram897_checked : box17503_3_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram896_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram897_run box17503_3_gram897_left_eq box17503_3_gram897_right_eq box17503_3_gram898_checked box17503_3_gram899_checked

private def box17503_3_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram896_right.bind (run row17503Orientation.signs 6 0x54a1a25153a851a884a1a381))).map Grid.toRows)
private def box17503_3_gram900_run0 : Option (Grid 11) := box17503_3_gram900_run0Rows.map Grid.ofRows
private theorem box17503_3_gram900_run0_eq : (box17503_3_gram896_right.bind (run row17503Orientation.signs 6 0x54a1a25153a851a884a1a381)) = box17503_3_gram900_run0 := by decide +kernel

private theorem box17503_3_gram900_run : box17503_3_gram896_right.bind (run row17503Orientation.signs 6 0x54a1a25153a851a884a1a381) = box17503_3_gram900_run0 :=
  box17503_3_gram900_run0_eq

private def box17503_3_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram900_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram900_left : Option (Grid 11) := box17503_3_gram900_leftRows.map Grid.ofRows
private theorem box17503_3_gram900_left_eq : splitChild? row17503Orientation.signs box17503_3_gram900_run0 0 0 1 8 (133703210831663) false = box17503_3_gram900_left := by decide +kernel

private def box17503_3_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram900_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram900_right : Option (Grid 11) := box17503_3_gram900_rightRows.map Grid.ofRows
private theorem box17503_3_gram900_right_eq : splitChild? row17503Orientation.signs box17503_3_gram900_run0 0 0 1 8 (133703210831663) true = box17503_3_gram900_right := by decide +kernel

private def box17503_3_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram900_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a9439543438182a0215093a851a850a8a985a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram901_run0 : Option (Grid 11) := box17503_3_gram901_run0Rows.map Grid.ofRows
private theorem box17503_3_gram901_run0_eq : (box17503_3_gram900_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a9439543438182a0215093a851a850a8a985a943954384a1a981a38193814381a0818031)) = box17503_3_gram901_run0 := by decide +kernel

private def box17503_3_gram901_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram901_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a9439543438182a0215093a851a850a8a985a943))).map Grid.toRows)
private def box17503_3_gram901_run8 : Option (Grid 11) := box17503_3_gram901_run8Rows.map Grid.ofRows
private theorem box17503_3_gram901_run8_eq : (box17503_3_gram901_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a9439543438182a0215093a851a850a8a985a943)) = box17503_3_gram901_run8 := by decide +kernel

private def box17503_3_gram901_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram901_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a9439543))).map Grid.toRows)
private def box17503_3_gram901_run16 : Option (Grid 11) := box17503_3_gram901_run16Rows.map Grid.ofRows
private theorem box17503_3_gram901_run16_eq : (box17503_3_gram901_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a9439543)) = box17503_3_gram901_run16 := by decide +kernel

private def box17503_3_gram901_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram901_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_3_gram901_run24 : Option (Grid 11) := box17503_3_gram901_run24Rows.map Grid.ofRows
private theorem box17503_3_gram901_run24_eq : (box17503_3_gram901_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_3_gram901_run24 := by decide +kernel

private theorem box17503_3_gram901_run : box17503_3_gram900_left.bind (run row17503Orientation.signs 26 0x321032a921a993a8a985a285928591a4a9439543438182a0215093a851a850a8a985a943954384a1a981a38193814381a0818031) = box17503_3_gram901_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a8a985a285928591a4a9439543438182a0215093a851a850a8a985a943954384a1a981a38193814381a0818031 box17503_3_gram901_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a8a985a285928591a4a9439543438182a0215093a851a850a8a985a943 box17503_3_gram901_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a8a985a285928591a4a9439543 box17503_3_gram901_run16_eq (box17503_3_gram901_run24_eq)))

def box17503_3_gram901 : Tree 11 := .close 26 0x321032a921a993a8a985a285928591a4a9439543438182a0215093a851a850a8a985a943954384a1a981a38193814381a0818031
private theorem box17503_3_gram901_checked : box17503_3_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram900_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram901_run (by decide +kernel)

private def box17503_3_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram900_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a943438182a093a8a985a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram902_run0 : Option (Grid 11) := box17503_3_gram902_run0Rows.map Grid.ofRows
private theorem box17503_3_gram902_run0_eq : (box17503_3_gram900_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a943438182a093a8a985a943954384a1a38193814381a0818031)) = box17503_3_gram902_run0 := by decide +kernel

private def box17503_3_gram902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram902_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a943438182a093a8a985))).map Grid.toRows)
private def box17503_3_gram902_run8 : Option (Grid 11) := box17503_3_gram902_run8Rows.map Grid.ofRows
private theorem box17503_3_gram902_run8_eq : (box17503_3_gram902_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a943438182a093a8a985)) = box17503_3_gram902_run8 := by decide +kernel

private def box17503_3_gram902_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram902_run8.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_3_gram902_run16 : Option (Grid 11) := box17503_3_gram902_run16Rows.map Grid.ofRows
private theorem box17503_3_gram902_run16_eq : (box17503_3_gram902_run8.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_3_gram902_run16 := by decide +kernel

private theorem box17503_3_gram902_run : box17503_3_gram900_right.bind (run row17503Orientation.signs 19 0x321032a921a993a8a28591a4a943438182a093a8a985a943954384a1a38193814381a0818031) = box17503_3_gram902_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8a28591a4a943438182a093a8a985a943954384a1a38193814381a0818031 box17503_3_gram902_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8a28591a4a943438182a093a8a985 box17503_3_gram902_run8_eq (box17503_3_gram902_run16_eq))

def box17503_3_gram902 : Tree 11 := .close 19 0x321032a921a993a8a28591a4a943438182a093a8a985a943954384a1a38193814381a0818031
private theorem box17503_3_gram902_checked : box17503_3_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram900_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram902_run (by decide +kernel)

def box17503_3_gram900 : Tree 11 := .split 6 0x54a1a25153a851a884a1a381 1 8 (133703210831663) box17503_3_gram901 box17503_3_gram902
private theorem box17503_3_gram900_checked : box17503_3_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram896_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram900_run box17503_3_gram900_left_eq box17503_3_gram900_right_eq box17503_3_gram901_checked box17503_3_gram902_checked

def box17503_3_gram896 : Tree 11 := .split 8 0x91a451a454a1a98191a451a4a98191a4 8 10 (-80163107474708) box17503_3_gram897 box17503_3_gram900
private theorem box17503_3_gram896_checked : box17503_3_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram888_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram896_run box17503_3_gram896_left_eq box17503_3_gram896_right_eq box17503_3_gram897_checked box17503_3_gram900_checked

def box17503_3_gram888 : Tree 11 := .split 1 0x8031 1 10 (157345831954457) box17503_3_gram889 box17503_3_gram896
private theorem box17503_3_gram888_checked : box17503_3_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram880_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram888_run box17503_3_gram888_left_eq box17503_3_gram888_right_eq box17503_3_gram889_checked box17503_3_gram896_checked

def box17503_3_gram880 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram881 box17503_3_gram888
private theorem box17503_3_gram880_checked : box17503_3_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram879_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram880_run box17503_3_gram880_left_eq box17503_3_gram880_right_eq box17503_3_gram881_checked box17503_3_gram888_checked

private theorem box17503_3_gram903_run : box17503_3_gram879_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram879_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram879_right

private def box17503_3_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram879_right 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram903_left : Option (Grid 11) := box17503_3_gram903_leftRows.map Grid.ofRows
private theorem box17503_3_gram903_left_eq : splitChild? row17503Orientation.signs box17503_3_gram879_right 0 0 1 8 (121256414159129) false = box17503_3_gram903_left := by decide +kernel

private def box17503_3_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram879_right 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram903_right : Option (Grid 11) := box17503_3_gram903_rightRows.map Grid.ofRows
private theorem box17503_3_gram903_right_eq : splitChild? row17503Orientation.signs box17503_3_gram879_right 0 0 1 8 (121256414159129) true = box17503_3_gram903_right := by decide +kernel

private def box17503_3_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram903_left.bind (run row17503Orientation.signs 6 0x4081908384a19381a0818031))).map Grid.toRows)
private def box17503_3_gram904_run0 : Option (Grid 11) := box17503_3_gram904_run0Rows.map Grid.ofRows
private theorem box17503_3_gram904_run0_eq : (box17503_3_gram903_left.bind (run row17503Orientation.signs 6 0x4081908384a19381a0818031)) = box17503_3_gram904_run0 := by decide +kernel

private theorem box17503_3_gram904_run : box17503_3_gram903_left.bind (run row17503Orientation.signs 6 0x4081908384a19381a0818031) = box17503_3_gram904_run0 :=
  box17503_3_gram904_run0_eq

private def box17503_3_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram904_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram904_left : Option (Grid 11) := box17503_3_gram904_leftRows.map Grid.ofRows
private theorem box17503_3_gram904_left_eq : splitChild? row17503Orientation.signs box17503_3_gram904_run0 0 0 1 10 (157345831954457) false = box17503_3_gram904_left := by decide +kernel

private def box17503_3_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram904_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram904_right : Option (Grid 11) := box17503_3_gram904_rightRows.map Grid.ofRows
private theorem box17503_3_gram904_right_eq : splitChild? row17503Orientation.signs box17503_3_gram904_run0 0 0 1 10 (157345831954457) true = box17503_3_gram904_right := by decide +kernel

private def box17503_3_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram904_left.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a285954354a1938184a082a0a250a310431053a851a850a851a4918440a1a381a08184a0))).map Grid.toRows)
private def box17503_3_gram905_run0 : Option (Grid 11) := box17503_3_gram905_run0Rows.map Grid.ofRows
private theorem box17503_3_gram905_run0_eq : (box17503_3_gram904_left.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a285954354a1938184a082a0a250a310431053a851a850a851a4918440a1a381a08184a0)) = box17503_3_gram905_run0 := by decide +kernel

private def box17503_3_gram905_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram905_run0.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a285954354a1938184a082a0a250a310431053a8))).map Grid.toRows)
private def box17503_3_gram905_run8 : Option (Grid 11) := box17503_3_gram905_run8Rows.map Grid.ofRows
private theorem box17503_3_gram905_run8_eq : (box17503_3_gram905_run0.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a285954354a1938184a082a0a250a310431053a8)) = box17503_3_gram905_run8 := by decide +kernel

private def box17503_3_gram905_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram905_run8.bind (run row17503Orientation.signs 7 0x80949052923132a021a0a2859543))).map Grid.toRows)
private def box17503_3_gram905_run16 : Option (Grid 11) := box17503_3_gram905_run16Rows.map Grid.ofRows
private theorem box17503_3_gram905_run16_eq : (box17503_3_gram905_run8.bind (run row17503Orientation.signs 7 0x80949052923132a021a0a2859543)) = box17503_3_gram905_run16 := by decide +kernel

private theorem box17503_3_gram905_run : box17503_3_gram904_left.bind (run row17503Orientation.signs 23 0x80949052923132a021a0a285954354a1938184a082a0a250a310431053a851a850a851a4918440a1a381a08184a0) = box17503_3_gram905_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x80949052923132a021a0a285954354a1938184a082a0a250a310431053a851a850a851a4918440a1a381a08184a0 box17503_3_gram905_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x80949052923132a021a0a285954354a1938184a082a0a250a310431053a8 box17503_3_gram905_run8_eq (box17503_3_gram905_run16_eq))

def box17503_3_gram905 : Tree 11 := .close 23 0x80949052923132a021a0a285954354a1938184a082a0a250a310431053a851a850a851a4918440a1a381a08184a0
private theorem box17503_3_gram905_checked : box17503_3_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram904_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram905_run (by decide +kernel)

private def box17503_3_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram904_right.bind (run row17503Orientation.signs 8 0xa24121a0a24042982198a28592859543938182a053a8a285918454a184a082a0a250a310431051a850a851a440a1a0415480))).map Grid.toRows)
private def box17503_3_gram906_run0 : Option (Grid 11) := box17503_3_gram906_run0Rows.map Grid.ofRows
private theorem box17503_3_gram906_run0_eq : (box17503_3_gram904_right.bind (run row17503Orientation.signs 8 0xa24121a0a24042982198a28592859543938182a053a8a285918454a184a082a0a250a310431051a850a851a440a1a0415480)) = box17503_3_gram906_run0 := by decide +kernel

private def box17503_3_gram906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram906_run0.bind (run row17503Orientation.signs 8 0xa24121a0a24042982198a28592859543938182a053a8a285918454a184a082a0a250))).map Grid.toRows)
private def box17503_3_gram906_run8 : Option (Grid 11) := box17503_3_gram906_run8Rows.map Grid.ofRows
private theorem box17503_3_gram906_run8_eq : (box17503_3_gram906_run0.bind (run row17503Orientation.signs 8 0xa24121a0a24042982198a28592859543938182a053a8a285918454a184a082a0a250)) = box17503_3_gram906_run8 := by decide +kernel

private def box17503_3_gram906_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram906_run8.bind (run row17503Orientation.signs 8 0xa24121a0a24042982198a285928595439381))).map Grid.toRows)
private def box17503_3_gram906_run16 : Option (Grid 11) := box17503_3_gram906_run16Rows.map Grid.ofRows
private theorem box17503_3_gram906_run16_eq : (box17503_3_gram906_run8.bind (run row17503Orientation.signs 8 0xa24121a0a24042982198a285928595439381)) = box17503_3_gram906_run16 := by decide +kernel

private def box17503_3_gram906_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram906_run16.bind (run row17503Orientation.signs 1 0xa241))).map Grid.toRows)
private def box17503_3_gram906_run24 : Option (Grid 11) := box17503_3_gram906_run24Rows.map Grid.ofRows
private theorem box17503_3_gram906_run24_eq : (box17503_3_gram906_run16.bind (run row17503Orientation.signs 1 0xa241)) = box17503_3_gram906_run24 := by decide +kernel

private theorem box17503_3_gram906_run : box17503_3_gram904_right.bind (run row17503Orientation.signs 25 0xa24121a0a24042982198a28592859543938182a053a8a285918454a184a082a0a250a310431051a850a851a440a1a0415480) = box17503_3_gram906_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa24121a0a24042982198a28592859543938182a053a8a285918454a184a082a0a250a310431051a850a851a440a1a0415480 box17503_3_gram906_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa24121a0a24042982198a28592859543938182a053a8a285918454a184a082a0a250 box17503_3_gram906_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa24121a0a24042982198a285928595439381 box17503_3_gram906_run16_eq (box17503_3_gram906_run24_eq)))

def box17503_3_gram906 : Tree 11 := .close 25 0xa24121a0a24042982198a28592859543938182a053a8a285918454a184a082a0a250a310431051a850a851a440a1a0415480
private theorem box17503_3_gram906_checked : box17503_3_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram904_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram906_run (by decide +kernel)

def box17503_3_gram904 : Tree 11 := .split 6 0x4081908384a19381a0818031 1 10 (157345831954457) box17503_3_gram905 box17503_3_gram906
private theorem box17503_3_gram904_checked : box17503_3_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram903_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram904_run box17503_3_gram904_left_eq box17503_3_gram904_right_eq box17503_3_gram905_checked box17503_3_gram906_checked

private def box17503_3_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram903_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram907_run0 : Option (Grid 11) := box17503_3_gram907_run0Rows.map Grid.ofRows
private theorem box17503_3_gram907_run0_eq : (box17503_3_gram903_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram907_run0 := by decide +kernel

private theorem box17503_3_gram907_run : box17503_3_gram903_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram907_run0 :=
  box17503_3_gram907_run0_eq

private def box17503_3_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram907_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram907_left : Option (Grid 11) := box17503_3_gram907_leftRows.map Grid.ofRows
private theorem box17503_3_gram907_left_eq : splitChild? row17503Orientation.signs box17503_3_gram907_run0 0 0 1 10 (157345831954457) false = box17503_3_gram907_left := by decide +kernel

private def box17503_3_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram907_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram907_right : Option (Grid 11) := box17503_3_gram907_rightRows.map Grid.ofRows
private theorem box17503_3_gram907_right_eq : splitChild? row17503Orientation.signs box17503_3_gram907_run0 0 0 1 10 (157345831954457) true = box17503_3_gram907_right := by decide +kernel

private def box17503_3_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram907_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a09381a25151a851a4918484a1a081))).map Grid.toRows)
private def box17503_3_gram908_run0 : Option (Grid 11) := box17503_3_gram908_run0Rows.map Grid.ofRows
private theorem box17503_3_gram908_run0_eq : (box17503_3_gram907_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a09381a25151a851a4918484a1a081)) = box17503_3_gram908_run0 := by decide +kernel

private def box17503_3_gram908_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram908_run0.bind (run row17503Orientation.signs 4 0x82a0a28582a0a285))).map Grid.toRows)
private def box17503_3_gram908_run8 : Option (Grid 11) := box17503_3_gram908_run8Rows.map Grid.ofRows
private theorem box17503_3_gram908_run8_eq : (box17503_3_gram908_run0.bind (run row17503Orientation.signs 4 0x82a0a28582a0a285)) = box17503_3_gram908_run8 := by decide +kernel

private theorem box17503_3_gram908_run : box17503_3_gram907_left.bind (run row17503Orientation.signs 12 0x82a0a28582a0a28582a09381a25151a851a4918484a1a081) = box17503_3_gram908_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x82a0a28582a0a28582a09381a25151a851a4918484a1a081 box17503_3_gram908_run0_eq (box17503_3_gram908_run8_eq)

private def box17503_3_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram908_run8 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram908_left : Option (Grid 11) := box17503_3_gram908_leftRows.map Grid.ofRows
private theorem box17503_3_gram908_left_eq : splitChild? row17503Orientation.signs box17503_3_gram908_run8 0 0 8 10 (-54435532648124) false = box17503_3_gram908_left := by decide +kernel

private def box17503_3_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram908_run8 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram908_right : Option (Grid 11) := box17503_3_gram908_rightRows.map Grid.ofRows
private theorem box17503_3_gram908_right_eq : splitChild? row17503Orientation.signs box17503_3_gram908_run8 0 0 8 10 (-54435532648124) true = box17503_3_gram908_right := by decide +kernel

private def box17503_3_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram908_left.bind (run row17503Orientation.signs 8 0x90529285954354a14381903153a851a850a8a285918484a1a381))).map Grid.toRows)
private def box17503_3_gram909_run0 : Option (Grid 11) := box17503_3_gram909_run0Rows.map Grid.ofRows
private theorem box17503_3_gram909_run0_eq : (box17503_3_gram908_left.bind (run row17503Orientation.signs 8 0x90529285954354a14381903153a851a850a8a285918484a1a381)) = box17503_3_gram909_run0 := by decide +kernel

private def box17503_3_gram909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram909_run0.bind (run row17503Orientation.signs 5 0x90529285954354a14381))).map Grid.toRows)
private def box17503_3_gram909_run8 : Option (Grid 11) := box17503_3_gram909_run8Rows.map Grid.ofRows
private theorem box17503_3_gram909_run8_eq : (box17503_3_gram909_run0.bind (run row17503Orientation.signs 5 0x90529285954354a14381)) = box17503_3_gram909_run8 := by decide +kernel

private theorem box17503_3_gram909_run : box17503_3_gram908_left.bind (run row17503Orientation.signs 13 0x90529285954354a14381903153a851a850a8a285918484a1a381) = box17503_3_gram909_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90529285954354a14381903153a851a850a8a285918484a1a381 box17503_3_gram909_run0_eq (box17503_3_gram909_run8_eq)

private def box17503_3_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram909_run8 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram909_left : Option (Grid 11) := box17503_3_gram909_leftRows.map Grid.ofRows
private theorem box17503_3_gram909_left_eq : splitChild? row17503Orientation.signs box17503_3_gram909_run8 0 0 1 8 (133703210831663) false = box17503_3_gram909_left := by decide +kernel

private def box17503_3_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram909_run8 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram909_right : Option (Grid 11) := box17503_3_gram909_rightRows.map Grid.ofRows
private theorem box17503_3_gram909_right_eq : splitChild? row17503Orientation.signs box17503_3_gram909_run8 0 0 1 8 (133703210831663) true = box17503_3_gram909_right := by decide +kernel

private def box17503_3_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram909_left.bind (run row17503Orientation.signs 8 0x9052504254a192a1a9819081408184a042a021a0a92051a8429891849084954384a140a19381a081))).map Grid.toRows)
private def box17503_3_gram910_run0 : Option (Grid 11) := box17503_3_gram910_run0Rows.map Grid.ofRows
private theorem box17503_3_gram910_run0_eq : (box17503_3_gram909_left.bind (run row17503Orientation.signs 8 0x9052504254a192a1a9819081408184a042a021a0a92051a8429891849084954384a140a19381a081)) = box17503_3_gram910_run0 := by decide +kernel

private def box17503_3_gram910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram910_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a1a9819081408184a042a021a0a92051a8))).map Grid.toRows)
private def box17503_3_gram910_run8 : Option (Grid 11) := box17503_3_gram910_run8Rows.map Grid.ofRows
private theorem box17503_3_gram910_run8_eq : (box17503_3_gram910_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a1a9819081408184a042a021a0a92051a8)) = box17503_3_gram910_run8 := by decide +kernel

private def box17503_3_gram910_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram910_run8.bind (run row17503Orientation.signs 4 0x9052504254a192a1))).map Grid.toRows)
private def box17503_3_gram910_run16 : Option (Grid 11) := box17503_3_gram910_run16Rows.map Grid.ofRows
private theorem box17503_3_gram910_run16_eq : (box17503_3_gram910_run8.bind (run row17503Orientation.signs 4 0x9052504254a192a1)) = box17503_3_gram910_run16 := by decide +kernel

private theorem box17503_3_gram910_run : box17503_3_gram909_left.bind (run row17503Orientation.signs 20 0x9052504254a192a1a9819081408184a042a021a0a92051a8429891849084954384a140a19381a081) = box17503_3_gram910_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9052504254a192a1a9819081408184a042a021a0a92051a8429891849084954384a140a19381a081 box17503_3_gram910_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9052504254a192a1a9819081408184a042a021a0a92051a8 box17503_3_gram910_run8_eq (box17503_3_gram910_run16_eq))

def box17503_3_gram910 : Tree 11 := .close 20 0x9052504254a192a1a9819081408184a042a021a0a92051a8429891849084954384a140a19381a081
private theorem box17503_3_gram910_checked : box17503_3_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram909_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram910_run (by decide +kernel)

private def box17503_3_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram909_right.bind (run row17503Orientation.signs 8 0x9052504254a192a1a9819081408142a021a0a92051a850a84298928591849084954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_3_gram911_run0 : Option (Grid 11) := box17503_3_gram911_run0Rows.map Grid.ofRows
private theorem box17503_3_gram911_run0_eq : (box17503_3_gram909_right.bind (run row17503Orientation.signs 8 0x9052504254a192a1a9819081408142a021a0a92051a850a84298928591849084954384a140a193814381a0818031)) = box17503_3_gram911_run0 := by decide +kernel

private def box17503_3_gram911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram911_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a1a9819081408142a021a0a92051a850a8429892859184))).map Grid.toRows)
private def box17503_3_gram911_run8 : Option (Grid 11) := box17503_3_gram911_run8Rows.map Grid.ofRows
private theorem box17503_3_gram911_run8_eq : (box17503_3_gram911_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a1a9819081408142a021a0a92051a850a8429892859184)) = box17503_3_gram911_run8 := by decide +kernel

private def box17503_3_gram911_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram911_run8.bind (run row17503Orientation.signs 7 0x9052504254a192a1a98190814081))).map Grid.toRows)
private def box17503_3_gram911_run16 : Option (Grid 11) := box17503_3_gram911_run16Rows.map Grid.ofRows
private theorem box17503_3_gram911_run16_eq : (box17503_3_gram911_run8.bind (run row17503Orientation.signs 7 0x9052504254a192a1a98190814081)) = box17503_3_gram911_run16 := by decide +kernel

private theorem box17503_3_gram911_run : box17503_3_gram909_right.bind (run row17503Orientation.signs 23 0x9052504254a192a1a9819081408142a021a0a92051a850a84298928591849084954384a140a193814381a0818031) = box17503_3_gram911_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9052504254a192a1a9819081408142a021a0a92051a850a84298928591849084954384a140a193814381a0818031 box17503_3_gram911_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9052504254a192a1a9819081408142a021a0a92051a850a8429892859184 box17503_3_gram911_run8_eq (box17503_3_gram911_run16_eq))

def box17503_3_gram911 : Tree 11 := .close 23 0x9052504254a192a1a9819081408142a021a0a92051a850a84298928591849084954384a140a193814381a0818031
private theorem box17503_3_gram911_checked : box17503_3_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram909_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram911_run (by decide +kernel)

def box17503_3_gram909 : Tree 11 := .split 13 0x90529285954354a14381903153a851a850a8a285918484a1a381 1 8 (133703210831663) box17503_3_gram910 box17503_3_gram911
private theorem box17503_3_gram909_checked : box17503_3_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram908_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram909_run box17503_3_gram909_left_eq box17503_3_gram909_right_eq box17503_3_gram910_checked box17503_3_gram911_checked

private def box17503_3_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram908_right.bind (run row17503Orientation.signs 8 0xa0929052a04292a1a98190819031a92121a04298a28591a49543a98254a192a1a981438182a042a021a053a851a850a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_3_gram912_run0 : Option (Grid 11) := box17503_3_gram912_run0Rows.map Grid.ofRows
private theorem box17503_3_gram912_run0_eq : (box17503_3_gram908_right.bind (run row17503Orientation.signs 8 0xa0929052a04292a1a98190819031a92121a04298a28591a49543a98254a192a1a981438182a042a021a053a851a850a8a285918484a140a1a381a08182a0)) = box17503_3_gram912_run0 := by decide +kernel

private def box17503_3_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram912_run0.bind (run row17503Orientation.signs 8 0xa0929052a04292a1a98190819031a92121a04298a28591a49543a98254a192a1a981438182a042a021a053a851a8))).map Grid.toRows)
private def box17503_3_gram912_run8 : Option (Grid 11) := box17503_3_gram912_run8Rows.map Grid.ofRows
private theorem box17503_3_gram912_run8_eq : (box17503_3_gram912_run0.bind (run row17503Orientation.signs 8 0xa0929052a04292a1a98190819031a92121a04298a28591a49543a98254a192a1a981438182a042a021a053a851a8)) = box17503_3_gram912_run8 := by decide +kernel

private def box17503_3_gram912_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram912_run8.bind (run row17503Orientation.signs 8 0xa0929052a04292a1a98190819031a92121a04298a28591a49543a98254a1))).map Grid.toRows)
private def box17503_3_gram912_run16 : Option (Grid 11) := box17503_3_gram912_run16Rows.map Grid.ofRows
private theorem box17503_3_gram912_run16_eq : (box17503_3_gram912_run8.bind (run row17503Orientation.signs 8 0xa0929052a04292a1a98190819031a92121a04298a28591a49543a98254a1)) = box17503_3_gram912_run16 := by decide +kernel

private def box17503_3_gram912_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram912_run16.bind (run row17503Orientation.signs 7 0xa0929052a04292a1a98190819031))).map Grid.toRows)
private def box17503_3_gram912_run24 : Option (Grid 11) := box17503_3_gram912_run24Rows.map Grid.ofRows
private theorem box17503_3_gram912_run24_eq : (box17503_3_gram912_run16.bind (run row17503Orientation.signs 7 0xa0929052a04292a1a98190819031)) = box17503_3_gram912_run24 := by decide +kernel

private theorem box17503_3_gram912_run : box17503_3_gram908_right.bind (run row17503Orientation.signs 31 0xa0929052a04292a1a98190819031a92121a04298a28591a49543a98254a192a1a981438182a042a021a053a851a850a8a285918484a140a1a381a08182a0) = box17503_3_gram912_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa0929052a04292a1a98190819031a92121a04298a28591a49543a98254a192a1a981438182a042a021a053a851a850a8a285918484a140a1a381a08182a0 box17503_3_gram912_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa0929052a04292a1a98190819031a92121a04298a28591a49543a98254a192a1a981438182a042a021a053a851a8 box17503_3_gram912_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa0929052a04292a1a98190819031a92121a04298a28591a49543a98254a1 box17503_3_gram912_run16_eq (box17503_3_gram912_run24_eq)))

def box17503_3_gram912 : Tree 11 := .close 31 0xa0929052a04292a1a98190819031a92121a04298a28591a49543a98254a192a1a981438182a042a021a053a851a850a8a285918484a140a1a381a08182a0
private theorem box17503_3_gram912_checked : box17503_3_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram908_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram912_run (by decide +kernel)

def box17503_3_gram908 : Tree 11 := .split 12 0x82a0a28582a0a28582a09381a25151a851a4918484a1a081 8 10 (-54435532648124) box17503_3_gram909 box17503_3_gram912
private theorem box17503_3_gram908_checked : box17503_3_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram907_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram908_run box17503_3_gram908_left_eq box17503_3_gram908_right_eq box17503_3_gram909_checked box17503_3_gram912_checked

private def box17503_3_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram907_right.bind (run row17503Orientation.signs 3 0x51a4a081a041))).map Grid.toRows)
private def box17503_3_gram913_run0 : Option (Grid 11) := box17503_3_gram913_run0Rows.map Grid.ofRows
private theorem box17503_3_gram913_run0_eq : (box17503_3_gram907_right.bind (run row17503Orientation.signs 3 0x51a4a081a041)) = box17503_3_gram913_run0 := by decide +kernel

private theorem box17503_3_gram913_run : box17503_3_gram907_right.bind (run row17503Orientation.signs 3 0x51a4a081a041) = box17503_3_gram913_run0 :=
  box17503_3_gram913_run0_eq

private def box17503_3_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram913_run0 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram913_left : Option (Grid 11) := box17503_3_gram913_leftRows.map Grid.ofRows
private theorem box17503_3_gram913_left_eq : splitChild? row17503Orientation.signs box17503_3_gram913_run0 0 0 8 10 (-54435532648124) false = box17503_3_gram913_left := by decide +kernel

private def box17503_3_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram913_run0 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram913_right : Option (Grid 11) := box17503_3_gram913_rightRows.map Grid.ofRows
private theorem box17503_3_gram913_right_eq : splitChild? row17503Orientation.signs box17503_3_gram913_run0 0 0 8 10 (-54435532648124) true = box17503_3_gram913_right := by decide +kernel

private def box17503_3_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram913_left.bind (run row17503Orientation.signs 6 0xa28582a0a251215051a850a8))).map Grid.toRows)
private def box17503_3_gram914_run0 : Option (Grid 11) := box17503_3_gram914_run0Rows.map Grid.ofRows
private theorem box17503_3_gram914_run0_eq : (box17503_3_gram913_left.bind (run row17503Orientation.signs 6 0xa28582a0a251215051a850a8)) = box17503_3_gram914_run0 := by decide +kernel

private theorem box17503_3_gram914_run : box17503_3_gram913_left.bind (run row17503Orientation.signs 6 0xa28582a0a251215051a850a8) = box17503_3_gram914_run0 :=
  box17503_3_gram914_run0_eq

private def box17503_3_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram914_run0 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram914_left : Option (Grid 11) := box17503_3_gram914_leftRows.map Grid.ofRows
private theorem box17503_3_gram914_left_eq : splitChild? row17503Orientation.signs box17503_3_gram914_run0 0 0 1 8 (133703210831663) false = box17503_3_gram914_left := by decide +kernel

private def box17503_3_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram914_run0 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram914_right : Option (Grid 11) := box17503_3_gram914_rightRows.map Grid.ofRows
private theorem box17503_3_gram914_right_eq : splitChild? row17503Orientation.signs box17503_3_gram914_run0 0 0 1 8 (133703210831663) true = box17503_3_gram914_right := by decide +kernel

private def box17503_3_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram914_left.bind (run row17503Orientation.signs 8 0x82a9a298a985a2859285a9439543958254a192a1a9819381438182a0215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram915_run0 : Option (Grid 11) := box17503_3_gram915_run0Rows.map Grid.ofRows
private theorem box17503_3_gram915_run0_eq : (box17503_3_gram914_left.bind (run row17503Orientation.signs 8 0x82a9a298a985a2859285a9439543958254a192a1a9819381438182a0215053a851a850a8918484a1a381a0818031)) = box17503_3_gram915_run0 := by decide +kernel

private def box17503_3_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram915_run0.bind (run row17503Orientation.signs 8 0x82a9a298a985a2859285a9439543958254a192a1a9819381438182a02150))).map Grid.toRows)
private def box17503_3_gram915_run8 : Option (Grid 11) := box17503_3_gram915_run8Rows.map Grid.ofRows
private theorem box17503_3_gram915_run8_eq : (box17503_3_gram915_run0.bind (run row17503Orientation.signs 8 0x82a9a298a985a2859285a9439543958254a192a1a9819381438182a02150)) = box17503_3_gram915_run8 := by decide +kernel

private def box17503_3_gram915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram915_run8.bind (run row17503Orientation.signs 7 0x82a9a298a985a2859285a9439543))).map Grid.toRows)
private def box17503_3_gram915_run16 : Option (Grid 11) := box17503_3_gram915_run16Rows.map Grid.ofRows
private theorem box17503_3_gram915_run16_eq : (box17503_3_gram915_run8.bind (run row17503Orientation.signs 7 0x82a9a298a985a2859285a9439543)) = box17503_3_gram915_run16 := by decide +kernel

private theorem box17503_3_gram915_run : box17503_3_gram914_left.bind (run row17503Orientation.signs 23 0x82a9a298a985a2859285a9439543958254a192a1a9819381438182a0215053a851a850a8918484a1a381a0818031) = box17503_3_gram915_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x82a9a298a985a2859285a9439543958254a192a1a9819381438182a0215053a851a850a8918484a1a381a0818031 box17503_3_gram915_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x82a9a298a985a2859285a9439543958254a192a1a9819381438182a02150 box17503_3_gram915_run8_eq (box17503_3_gram915_run16_eq))

def box17503_3_gram915 : Tree 11 := .close 23 0x82a9a298a985a2859285a9439543958254a192a1a9819381438182a0215053a851a850a8918484a1a381a0818031
private theorem box17503_3_gram915_checked : box17503_3_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram914_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram915_run (by decide +kernel)

private def box17503_3_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram914_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a2859285a943954354a1a9819381438182a021a053a891a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram916_run0 : Option (Grid 11) := box17503_3_gram916_run0Rows.map Grid.ofRows
private theorem box17503_3_gram916_run0_eq : (box17503_3_gram914_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a2859285a943954354a1a9819381438182a021a053a891a8918484a1a381a0818031)) = box17503_3_gram916_run0 := by decide +kernel

private def box17503_3_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram916_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a2859285a943954354a1a9819381438182a0))).map Grid.toRows)
private def box17503_3_gram916_run8 : Option (Grid 11) := box17503_3_gram916_run8Rows.map Grid.ofRows
private theorem box17503_3_gram916_run8_eq : (box17503_3_gram916_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a985a2859285a943954354a1a9819381438182a0)) = box17503_3_gram916_run8 := by decide +kernel

private def box17503_3_gram916_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram916_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a8a298a985a285))).map Grid.toRows)
private def box17503_3_gram916_run16 : Option (Grid 11) := box17503_3_gram916_run16Rows.map Grid.ofRows
private theorem box17503_3_gram916_run16_eq : (box17503_3_gram916_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a8a298a985a285)) = box17503_3_gram916_run16 := by decide +kernel

private theorem box17503_3_gram916_run : box17503_3_gram914_right.bind (run row17503Orientation.signs 23 0x321032a921a993a8a298a985a2859285a943954354a1a9819381438182a021a053a891a8918484a1a381a0818031) = box17503_3_gram916_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a8a298a985a2859285a943954354a1a9819381438182a021a053a891a8918484a1a381a0818031 box17503_3_gram916_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a8a298a985a2859285a943954354a1a9819381438182a0 box17503_3_gram916_run8_eq (box17503_3_gram916_run16_eq))

def box17503_3_gram916 : Tree 11 := .close 23 0x321032a921a993a8a298a985a2859285a943954354a1a9819381438182a021a053a891a8918484a1a381a0818031
private theorem box17503_3_gram916_checked : box17503_3_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram914_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram916_run (by decide +kernel)

def box17503_3_gram914 : Tree 11 := .split 6 0xa28582a0a251215051a850a8 1 8 (133703210831663) box17503_3_gram915 box17503_3_gram916
private theorem box17503_3_gram914_checked : box17503_3_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram913_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram914_run box17503_3_gram914_left_eq box17503_3_gram914_right_eq box17503_3_gram915_checked box17503_3_gram916_checked

private def box17503_3_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram913_right.bind (run row17503Orientation.signs 8 0xa08480a1a0418490843043104098905292859543938191a4a9809052928582a0a28582a0954354a1a98193814381a251904153a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_3_gram917_run0 : Option (Grid 11) := box17503_3_gram917_run0Rows.map Grid.ofRows
private theorem box17503_3_gram917_run0_eq : (box17503_3_gram913_right.bind (run row17503Orientation.signs 8 0xa08480a1a0418490843043104098905292859543938191a4a9809052928582a0a28582a0954354a1a98193814381a251904153a851a850a8918484a140a1a381a081)) = box17503_3_gram917_run0 := by decide +kernel

private def box17503_3_gram917_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram917_run0.bind (run row17503Orientation.signs 8 0xa08480a1a0418490843043104098905292859543938191a4a9809052928582a0a28582a0954354a1a98193814381a2519041))).map Grid.toRows)
private def box17503_3_gram917_run8 : Option (Grid 11) := box17503_3_gram917_run8Rows.map Grid.ofRows
private theorem box17503_3_gram917_run8_eq : (box17503_3_gram917_run0.bind (run row17503Orientation.signs 8 0xa08480a1a0418490843043104098905292859543938191a4a9809052928582a0a28582a0954354a1a98193814381a2519041)) = box17503_3_gram917_run8 := by decide +kernel

private def box17503_3_gram917_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram917_run8.bind (run row17503Orientation.signs 8 0xa08480a1a0418490843043104098905292859543938191a4a9809052928582a0a285))).map Grid.toRows)
private def box17503_3_gram917_run16 : Option (Grid 11) := box17503_3_gram917_run16Rows.map Grid.ofRows
private theorem box17503_3_gram917_run16_eq : (box17503_3_gram917_run8.bind (run row17503Orientation.signs 8 0xa08480a1a0418490843043104098905292859543938191a4a9809052928582a0a285)) = box17503_3_gram917_run16 := by decide +kernel

private def box17503_3_gram917_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram917_run16.bind (run row17503Orientation.signs 8 0xa08480a1a041849084304310409890529285))).map Grid.toRows)
private def box17503_3_gram917_run24 : Option (Grid 11) := box17503_3_gram917_run24Rows.map Grid.ofRows
private theorem box17503_3_gram917_run24_eq : (box17503_3_gram917_run16.bind (run row17503Orientation.signs 8 0xa08480a1a041849084304310409890529285)) = box17503_3_gram917_run24 := by decide +kernel

private def box17503_3_gram917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram917_run24.bind (run row17503Orientation.signs 1 0xa084))).map Grid.toRows)
private def box17503_3_gram917_run32 : Option (Grid 11) := box17503_3_gram917_run32Rows.map Grid.ofRows
private theorem box17503_3_gram917_run32_eq : (box17503_3_gram917_run24.bind (run row17503Orientation.signs 1 0xa084)) = box17503_3_gram917_run32 := by decide +kernel

private theorem box17503_3_gram917_run : box17503_3_gram913_right.bind (run row17503Orientation.signs 33 0xa08480a1a0418490843043104098905292859543938191a4a9809052928582a0a28582a0954354a1a98193814381a251904153a851a850a8918484a140a1a381a081) = box17503_3_gram917_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa08480a1a0418490843043104098905292859543938191a4a9809052928582a0a28582a0954354a1a98193814381a251904153a851a850a8918484a140a1a381a081 box17503_3_gram917_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa08480a1a0418490843043104098905292859543938191a4a9809052928582a0a28582a0954354a1a98193814381a2519041 box17503_3_gram917_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa08480a1a0418490843043104098905292859543938191a4a9809052928582a0a285 box17503_3_gram917_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa08480a1a041849084304310409890529285 box17503_3_gram917_run24_eq (box17503_3_gram917_run32_eq))))

def box17503_3_gram917 : Tree 11 := .close 33 0xa08480a1a0418490843043104098905292859543938191a4a9809052928582a0a28582a0954354a1a98193814381a251904153a851a850a8918484a140a1a381a081
private theorem box17503_3_gram917_checked : box17503_3_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram913_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram917_run (by decide +kernel)

def box17503_3_gram913 : Tree 11 := .split 3 0x51a4a081a041 8 10 (-54435532648124) box17503_3_gram914 box17503_3_gram917
private theorem box17503_3_gram913_checked : box17503_3_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram907_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram913_run box17503_3_gram913_left_eq box17503_3_gram913_right_eq box17503_3_gram914_checked box17503_3_gram917_checked

def box17503_3_gram907 : Tree 11 := .split 1 0x8031 1 10 (157345831954457) box17503_3_gram908 box17503_3_gram913
private theorem box17503_3_gram907_checked : box17503_3_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram903_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram907_run box17503_3_gram907_left_eq box17503_3_gram907_right_eq box17503_3_gram908_checked box17503_3_gram913_checked

def box17503_3_gram903 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram904 box17503_3_gram907
private theorem box17503_3_gram903_checked : box17503_3_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram879_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram903_run box17503_3_gram903_left_eq box17503_3_gram903_right_eq box17503_3_gram904_checked box17503_3_gram907_checked

def box17503_3_gram879 : Tree 11 := .split 0 0x0 8 10 (-67299320061416) box17503_3_gram880 box17503_3_gram903
theorem box17503_3_gram879_checked : box17503_3_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram878_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram879_run box17503_3_gram879_left_eq box17503_3_gram879_right_eq box17503_3_gram880_checked box17503_3_gram903_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

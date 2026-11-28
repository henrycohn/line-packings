module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram593_run : box17503_6_gram567_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram567_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram567_right

private def box17503_6_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram567_right 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram593_left : Option (Grid 11) := box17503_6_gram593_leftRows.map Grid.ofRows
private theorem box17503_6_gram593_left_eq : splitChild? row17503Orientation.signs box17503_6_gram567_right 0 0 1 8 (123295766157314) false = box17503_6_gram593_left := by decide +kernel

private def box17503_6_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram567_right 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram593_right : Option (Grid 11) := box17503_6_gram593_rightRows.map Grid.ofRows
private theorem box17503_6_gram593_right_eq : splitChild? row17503Orientation.signs box17503_6_gram567_right 0 0 1 8 (123295766157314) true = box17503_6_gram593_right := by decide +kernel

private def box17503_6_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram593_left.bind (run row17503Orientation.signs 2 0xa0418031))).map Grid.toRows)
private def box17503_6_gram594_run0 : Option (Grid 11) := box17503_6_gram594_run0Rows.map Grid.ofRows
private theorem box17503_6_gram594_run0_eq : (box17503_6_gram593_left.bind (run row17503Orientation.signs 2 0xa0418031)) = box17503_6_gram594_run0 := by decide +kernel

private theorem box17503_6_gram594_run : box17503_6_gram593_left.bind (run row17503Orientation.signs 2 0xa0418031) = box17503_6_gram594_run0 :=
  box17503_6_gram594_run0_eq

private def box17503_6_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram594_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram594_left : Option (Grid 11) := box17503_6_gram594_leftRows.map Grid.ofRows
private theorem box17503_6_gram594_left_eq : splitChild? row17503Orientation.signs box17503_6_gram594_run0 0 0 1 10 (133628207861626) false = box17503_6_gram594_left := by decide +kernel

private def box17503_6_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram594_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram594_right : Option (Grid 11) := box17503_6_gram594_rightRows.map Grid.ofRows
private theorem box17503_6_gram594_right_eq : splitChild? row17503Orientation.signs box17503_6_gram594_run0 0 0 1 10 (133628207861626) true = box17503_6_gram594_right := by decide +kernel

private def box17503_6_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram594_left.bind (run row17503Orientation.signs 3 0x9041408184a1))).map Grid.toRows)
private def box17503_6_gram595_run0 : Option (Grid 11) := box17503_6_gram595_run0Rows.map Grid.ofRows
private theorem box17503_6_gram595_run0_eq : (box17503_6_gram594_left.bind (run row17503Orientation.signs 3 0x9041408184a1)) = box17503_6_gram595_run0 := by decide +kernel

private theorem box17503_6_gram595_run : box17503_6_gram594_left.bind (run row17503Orientation.signs 3 0x9041408184a1) = box17503_6_gram595_run0 :=
  box17503_6_gram595_run0_eq

private def box17503_6_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram595_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram595_left : Option (Grid 11) := box17503_6_gram595_leftRows.map Grid.ofRows
private theorem box17503_6_gram595_left_eq : splitChild? row17503Orientation.signs box17503_6_gram595_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram595_left := by decide +kernel

private def box17503_6_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram595_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram595_right : Option (Grid 11) := box17503_6_gram595_rightRows.map Grid.ofRows
private theorem box17503_6_gram595_right_eq : splitChild? row17503Orientation.signs box17503_6_gram595_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram595_right := by decide +kernel

private def box17503_6_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram595_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1a9812180213032a8a28582a09184954354a19381a25184a053a851a850a882a5a3814381a081))).map Grid.toRows)
private def box17503_6_gram596_run0 : Option (Grid 11) := box17503_6_gram596_run0Rows.map Grid.ofRows
private theorem box17503_6_gram596_run0_eq : (box17503_6_gram595_left.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1a9812180213032a8a28582a09184954354a19381a25184a053a851a850a882a5a3814381a081)) = box17503_6_gram596_run0 := by decide +kernel

private def box17503_6_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram596_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1a9812180213032a8a28582a09184954354a19381a251))).map Grid.toRows)
private def box17503_6_gram596_run8 : Option (Grid 11) := box17503_6_gram596_run8Rows.map Grid.ofRows
private theorem box17503_6_gram596_run8_eq : (box17503_6_gram596_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1a9812180213032a8a28582a09184954354a19381a251)) = box17503_6_gram596_run8 := by decide +kernel

private def box17503_6_gram596_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram596_run8.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1a98121802130))).map Grid.toRows)
private def box17503_6_gram596_run16 : Option (Grid 11) := box17503_6_gram596_run16Rows.map Grid.ofRows
private theorem box17503_6_gram596_run16_eq : (box17503_6_gram596_run8.bind (run row17503Orientation.signs 8 0x809490a2a082905292a1a98121802130)) = box17503_6_gram596_run16 := by decide +kernel

private theorem box17503_6_gram596_run : box17503_6_gram595_left.bind (run row17503Orientation.signs 24 0x809490a2a082905292a1a9812180213032a8a28582a09184954354a19381a25184a053a851a850a882a5a3814381a081) = box17503_6_gram596_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2a082905292a1a9812180213032a8a28582a09184954354a19381a25184a053a851a850a882a5a3814381a081 box17503_6_gram596_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2a082905292a1a9812180213032a8a28582a09184954354a19381a251 box17503_6_gram596_run8_eq (box17503_6_gram596_run16_eq))

def box17503_6_gram596 : Tree 11 := .close 24 0x809490a2a082905292a1a9812180213032a8a28582a09184954354a19381a25184a053a851a850a882a5a3814381a081
private theorem box17503_6_gram596_checked : box17503_6_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram595_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram596_run (by decide +kernel)

private def box17503_6_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram595_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a197819381438184a082a075a89184718387a154a14081a25184a053a851a887a3a381a081))).map Grid.toRows)
private def box17503_6_gram597_run0 : Option (Grid 11) := box17503_6_gram597_run0Rows.map Grid.ofRows
private theorem box17503_6_gram597_run0_eq : (box17503_6_gram595_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a197819381438184a082a075a89184718387a154a14081a25184a053a851a887a3a381a081)) = box17503_6_gram597_run0 := by decide +kernel

private def box17503_6_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram597_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a197819381438184a082a075a89184718387a154a1))).map Grid.toRows)
private def box17503_6_gram597_run8 : Option (Grid 11) := box17503_6_gram597_run8Rows.map Grid.ofRows
private theorem box17503_6_gram597_run8_eq : (box17503_6_gram597_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a197819381438184a082a075a89184718387a154a1)) = box17503_6_gram597_run8 := by decide +kernel

private def box17503_6_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram597_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a197819381))).map Grid.toRows)
private def box17503_6_gram597_run16 : Option (Grid 11) := box17503_6_gram597_run16Rows.map Grid.ofRows
private theorem box17503_6_gram597_run16_eq : (box17503_6_gram597_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a197819381)) = box17503_6_gram597_run16 := by decide +kernel

private def box17503_6_gram597_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram597_run16.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_6_gram597_run24 : Option (Grid 11) := box17503_6_gram597_run24Rows.map Grid.ofRows
private theorem box17503_6_gram597_run24_eq : (box17503_6_gram597_run16.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_6_gram597_run24 := by decide +kernel

private theorem box17503_6_gram597_run : box17503_6_gram595_right.bind (run row17503Orientation.signs 27 0x21a7219772969276a28592857285954375a197819381438184a082a075a89184718387a154a14081a25184a053a851a887a3a381a081) = box17503_6_gram597_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a28592857285954375a197819381438184a082a075a89184718387a154a14081a25184a053a851a887a3a381a081 box17503_6_gram597_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a28592857285954375a197819381438184a082a075a89184718387a154a1 box17503_6_gram597_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a28592857285954375a197819381 box17503_6_gram597_run16_eq (box17503_6_gram597_run24_eq)))

def box17503_6_gram597 : Tree 11 := .close 27 0x21a7219772969276a28592857285954375a197819381438184a082a075a89184718387a154a14081a25184a053a851a887a3a381a081
private theorem box17503_6_gram597_checked : box17503_6_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram595_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram597_run (by decide +kernel)

def box17503_6_gram595 : Tree 11 := .split 3 0x9041408184a1 8 10 (-108188775249351) box17503_6_gram596 box17503_6_gram597
private theorem box17503_6_gram595_checked : box17503_6_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram594_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram595_run box17503_6_gram595_left_eq box17503_6_gram595_right_eq box17503_6_gram596_checked box17503_6_gram597_checked

private def box17503_6_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram594_right.bind (run row17503Orientation.signs 6 0x90419381408191a484a1a041))).map Grid.toRows)
private def box17503_6_gram598_run0 : Option (Grid 11) := box17503_6_gram598_run0Rows.map Grid.ofRows
private theorem box17503_6_gram598_run0_eq : (box17503_6_gram594_right.bind (run row17503Orientation.signs 6 0x90419381408191a484a1a041)) = box17503_6_gram598_run0 := by decide +kernel

private theorem box17503_6_gram598_run : box17503_6_gram594_right.bind (run row17503Orientation.signs 6 0x90419381408191a484a1a041) = box17503_6_gram598_run0 :=
  box17503_6_gram598_run0_eq

private def box17503_6_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram598_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram598_left : Option (Grid 11) := box17503_6_gram598_leftRows.map Grid.ofRows
private theorem box17503_6_gram598_left_eq : splitChild? row17503Orientation.signs box17503_6_gram598_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram598_left := by decide +kernel

private def box17503_6_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram598_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram598_right : Option (Grid 11) := box17503_6_gram598_rightRows.map Grid.ofRows
private theorem box17503_6_gram598_right_eq : splitChild? row17503Orientation.signs box17503_6_gram598_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram598_right := by decide +kernel

private def box17503_6_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram598_left.bind (run row17503Orientation.signs 8 0x809490a2905292a12180a285954382a021a0a28582a054a14381a25184a0215053a851a850a882a5a981a081))).map Grid.toRows)
private def box17503_6_gram599_run0 : Option (Grid 11) := box17503_6_gram599_run0Rows.map Grid.ofRows
private theorem box17503_6_gram599_run0_eq : (box17503_6_gram598_left.bind (run row17503Orientation.signs 8 0x809490a2905292a12180a285954382a021a0a28582a054a14381a25184a0215053a851a850a882a5a981a081)) = box17503_6_gram599_run0 := by decide +kernel

private def box17503_6_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram599_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a12180a285954382a021a0a28582a054a14381a251))).map Grid.toRows)
private def box17503_6_gram599_run8 : Option (Grid 11) := box17503_6_gram599_run8Rows.map Grid.ofRows
private theorem box17503_6_gram599_run8_eq : (box17503_6_gram599_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a12180a285954382a021a0a28582a054a14381a251)) = box17503_6_gram599_run8 := by decide +kernel

private def box17503_6_gram599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram599_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a12180a285))).map Grid.toRows)
private def box17503_6_gram599_run16 : Option (Grid 11) := box17503_6_gram599_run16Rows.map Grid.ofRows
private theorem box17503_6_gram599_run16_eq : (box17503_6_gram599_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a12180a285)) = box17503_6_gram599_run16 := by decide +kernel

private theorem box17503_6_gram599_run : box17503_6_gram598_left.bind (run row17503Orientation.signs 22 0x809490a2905292a12180a285954382a021a0a28582a054a14381a25184a0215053a851a850a882a5a981a081) = box17503_6_gram599_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a12180a285954382a021a0a28582a054a14381a25184a0215053a851a850a882a5a981a081 box17503_6_gram599_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a12180a285954382a021a0a28582a054a14381a251 box17503_6_gram599_run8_eq (box17503_6_gram599_run16_eq))

def box17503_6_gram599 : Tree 11 := .close 22 0x809490a2905292a12180a285954382a021a0a28582a054a14381a25184a0215053a851a850a882a5a981a081
private theorem box17503_6_gram599_checked : box17503_6_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram598_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram599_run (by decide +kernel)

private def box17503_6_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram598_right.bind (run row17503Orientation.signs 8 0xa940a920a2859084905292a1a98182a021a0a285918495439381438184a082a0918454a14081a25184a0215053a851a850a8a081))).map Grid.toRows)
private def box17503_6_gram600_run0 : Option (Grid 11) := box17503_6_gram600_run0Rows.map Grid.ofRows
private theorem box17503_6_gram600_run0_eq : (box17503_6_gram598_right.bind (run row17503Orientation.signs 8 0xa940a920a2859084905292a1a98182a021a0a285918495439381438184a082a0918454a14081a25184a0215053a851a850a8a081)) = box17503_6_gram600_run0 := by decide +kernel

private def box17503_6_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram600_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859084905292a1a98182a021a0a285918495439381438184a082a0918454a1))).map Grid.toRows)
private def box17503_6_gram600_run8 : Option (Grid 11) := box17503_6_gram600_run8Rows.map Grid.ofRows
private theorem box17503_6_gram600_run8_eq : (box17503_6_gram600_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859084905292a1a98182a021a0a285918495439381438184a082a0918454a1)) = box17503_6_gram600_run8 := by decide +kernel

private def box17503_6_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram600_run8.bind (run row17503Orientation.signs 8 0xa940a920a2859084905292a1a98182a021a0a285))).map Grid.toRows)
private def box17503_6_gram600_run16 : Option (Grid 11) := box17503_6_gram600_run16Rows.map Grid.ofRows
private theorem box17503_6_gram600_run16_eq : (box17503_6_gram600_run8.bind (run row17503Orientation.signs 8 0xa940a920a2859084905292a1a98182a021a0a285)) = box17503_6_gram600_run16 := by decide +kernel

private def box17503_6_gram600_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram600_run16.bind (run row17503Orientation.signs 2 0xa940a920))).map Grid.toRows)
private def box17503_6_gram600_run24 : Option (Grid 11) := box17503_6_gram600_run24Rows.map Grid.ofRows
private theorem box17503_6_gram600_run24_eq : (box17503_6_gram600_run16.bind (run row17503Orientation.signs 2 0xa940a920)) = box17503_6_gram600_run24 := by decide +kernel

private theorem box17503_6_gram600_run : box17503_6_gram598_right.bind (run row17503Orientation.signs 26 0xa940a920a2859084905292a1a98182a021a0a285918495439381438184a082a0918454a14081a25184a0215053a851a850a8a081) = box17503_6_gram600_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa940a920a2859084905292a1a98182a021a0a285918495439381438184a082a0918454a14081a25184a0215053a851a850a8a081 box17503_6_gram600_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa940a920a2859084905292a1a98182a021a0a285918495439381438184a082a0918454a1 box17503_6_gram600_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa940a920a2859084905292a1a98182a021a0a285 box17503_6_gram600_run16_eq (box17503_6_gram600_run24_eq)))

def box17503_6_gram600 : Tree 11 := .close 26 0xa940a920a2859084905292a1a98182a021a0a285918495439381438184a082a0918454a14081a25184a0215053a851a850a8a081
private theorem box17503_6_gram600_checked : box17503_6_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram598_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram600_run (by decide +kernel)

def box17503_6_gram598 : Tree 11 := .split 6 0x90419381408191a484a1a041 8 10 (-108188775249351) box17503_6_gram599 box17503_6_gram600
private theorem box17503_6_gram598_checked : box17503_6_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram594_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram598_run box17503_6_gram598_left_eq box17503_6_gram598_right_eq box17503_6_gram599_checked box17503_6_gram600_checked

def box17503_6_gram594 : Tree 11 := .split 2 0xa0418031 1 10 (133628207861626) box17503_6_gram595 box17503_6_gram598
private theorem box17503_6_gram594_checked : box17503_6_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram593_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram594_run box17503_6_gram594_left_eq box17503_6_gram594_right_eq box17503_6_gram595_checked box17503_6_gram598_checked

private def box17503_6_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram593_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram601_run0 : Option (Grid 11) := box17503_6_gram601_run0Rows.map Grid.ofRows
private theorem box17503_6_gram601_run0_eq : (box17503_6_gram593_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram601_run0 := by decide +kernel

private theorem box17503_6_gram601_run : box17503_6_gram593_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram601_run0 :=
  box17503_6_gram601_run0_eq

private def box17503_6_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram601_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram601_left : Option (Grid 11) := box17503_6_gram601_leftRows.map Grid.ofRows
private theorem box17503_6_gram601_left_eq : splitChild? row17503Orientation.signs box17503_6_gram601_run0 0 0 1 10 (133628207861626) false = box17503_6_gram601_left := by decide +kernel

private def box17503_6_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram601_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram601_right : Option (Grid 11) := box17503_6_gram601_rightRows.map Grid.ofRows
private theorem box17503_6_gram601_right_eq : splitChild? row17503Orientation.signs box17503_6_gram601_run0 0 0 1 10 (133628207861626) true = box17503_6_gram601_right := by decide +kernel

private def box17503_6_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram601_left.bind (run row17503Orientation.signs 5 0xa04190414381408184a1))).map Grid.toRows)
private def box17503_6_gram602_run0 : Option (Grid 11) := box17503_6_gram602_run0Rows.map Grid.ofRows
private theorem box17503_6_gram602_run0_eq : (box17503_6_gram601_left.bind (run row17503Orientation.signs 5 0xa04190414381408184a1)) = box17503_6_gram602_run0 := by decide +kernel

private theorem box17503_6_gram602_run : box17503_6_gram601_left.bind (run row17503Orientation.signs 5 0xa04190414381408184a1) = box17503_6_gram602_run0 :=
  box17503_6_gram602_run0_eq

private def box17503_6_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram602_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram602_left : Option (Grid 11) := box17503_6_gram602_leftRows.map Grid.ofRows
private theorem box17503_6_gram602_left_eq : splitChild? row17503Orientation.signs box17503_6_gram602_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram602_left := by decide +kernel

private def box17503_6_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram602_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram602_right : Option (Grid 11) := box17503_6_gram602_rightRows.map Grid.ofRows
private theorem box17503_6_gram602_right_eq : splitChild? row17503Orientation.signs box17503_6_gram602_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram602_right := by decide +kernel

private def box17503_6_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram602_left.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_6_gram603_run0 : Option (Grid 11) := box17503_6_gram603_run0Rows.map Grid.ofRows
private theorem box17503_6_gram603_run0_eq : (box17503_6_gram602_left.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_6_gram603_run0 := by decide +kernel

private theorem box17503_6_gram603_run : box17503_6_gram602_left.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_6_gram603_run0 :=
  box17503_6_gram603_run0_eq

private def box17503_6_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram603_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram603_left : Option (Grid 11) := box17503_6_gram603_leftRows.map Grid.ofRows
private theorem box17503_6_gram603_left_eq : splitChild? row17503Orientation.signs box17503_6_gram603_run0 0 0 1 8 (135617603363148) false = box17503_6_gram603_left := by decide +kernel

private def box17503_6_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram603_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram603_right : Option (Grid 11) := box17503_6_gram603_rightRows.map Grid.ofRows
private theorem box17503_6_gram603_right_eq : splitChild? row17503Orientation.signs box17503_6_gram603_run0 0 0 1 8 (135617603363148) true = box17503_6_gram603_right := by decide +kernel

private def box17503_6_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram603_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a2859285a94395439062605254a192a1a98193814381908182a0215053a851a850a8918484a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_6_gram604_run0 : Option (Grid 11) := box17503_6_gram604_run0Rows.map Grid.ofRows
private theorem box17503_6_gram604_run0_eq : (box17503_6_gram603_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a2859285a94395439062605254a192a1a98193814381908182a0215053a851a850a8918484a190a1a981a381a0818031)) = box17503_6_gram604_run0 := by decide +kernel

private def box17503_6_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram604_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a2859285a94395439062605254a192a1a98193814381908182a0215053a851a8))).map Grid.toRows)
private def box17503_6_gram604_run8 : Option (Grid 11) := box17503_6_gram604_run8Rows.map Grid.ofRows
private theorem box17503_6_gram604_run8_eq : (box17503_6_gram604_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a2859285a94395439062605254a192a1a98193814381908182a0215053a851a8)) = box17503_6_gram604_run8 := by decide +kernel

private def box17503_6_gram604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram604_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a2859285a94395439062605254a192a1))).map Grid.toRows)
private def box17503_6_gram604_run16 : Option (Grid 11) := box17503_6_gram604_run16Rows.map Grid.ofRows
private theorem box17503_6_gram604_run16_eq : (box17503_6_gram604_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a920a2859285a94395439062605254a192a1)) = box17503_6_gram604_run16 := by decide +kernel

private def box17503_6_gram604_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram604_run16.bind (run row17503Orientation.signs 5 0x90a2a092905292a1a920))).map Grid.toRows)
private def box17503_6_gram604_run24 : Option (Grid 11) := box17503_6_gram604_run24Rows.map Grid.ofRows
private theorem box17503_6_gram604_run24_eq : (box17503_6_gram604_run16.bind (run row17503Orientation.signs 5 0x90a2a092905292a1a920)) = box17503_6_gram604_run24 := by decide +kernel

private theorem box17503_6_gram604_run : box17503_6_gram603_left.bind (run row17503Orientation.signs 29 0x90a2a092905292a1a920a2859285a94395439062605254a192a1a98193814381908182a0215053a851a850a8918484a190a1a981a381a0818031) = box17503_6_gram604_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90a2a092905292a1a920a2859285a94395439062605254a192a1a98193814381908182a0215053a851a850a8918484a190a1a981a381a0818031 box17503_6_gram604_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90a2a092905292a1a920a2859285a94395439062605254a192a1a98193814381908182a0215053a851a8 box17503_6_gram604_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90a2a092905292a1a920a2859285a94395439062605254a192a1 box17503_6_gram604_run16_eq (box17503_6_gram604_run24_eq)))

def box17503_6_gram604 : Tree 11 := .close 29 0x90a2a092905292a1a920a2859285a94395439062605254a192a1a98193814381908182a0215053a851a850a8918484a190a1a981a381a0818031
private theorem box17503_6_gram604_checked : box17503_6_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram603_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram604_run (by decide +kernel)

private def box17503_6_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram603_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a985a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_6_gram605_run0 : Option (Grid 11) := box17503_6_gram605_run0Rows.map Grid.ofRows
private theorem box17503_6_gram605_run0_eq : (box17503_6_gram603_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a985a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031)) = box17503_6_gram605_run0 := by decide +kernel

private def box17503_6_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram605_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a985a285a943954354a193814381408182a0))).map Grid.toRows)
private def box17503_6_gram605_run8 : Option (Grid 11) := box17503_6_gram605_run8Rows.map Grid.ofRows
private theorem box17503_6_gram605_run8_eq : (box17503_6_gram605_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a985a285a943954354a193814381408182a0)) = box17503_6_gram605_run8 := by decide +kernel

private def box17503_6_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram605_run8.bind (run row17503Orientation.signs 7 0x4098809490a2905292a121a0a985))).map Grid.toRows)
private def box17503_6_gram605_run16 : Option (Grid 11) := box17503_6_gram605_run16Rows.map Grid.ofRows
private theorem box17503_6_gram605_run16_eq : (box17503_6_gram605_run8.bind (run row17503Orientation.signs 7 0x4098809490a2905292a121a0a985)) = box17503_6_gram605_run16 := by decide +kernel

private theorem box17503_6_gram605_run : box17503_6_gram603_right.bind (run row17503Orientation.signs 23 0x4098809490a2905292a121a0a985a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031) = box17503_6_gram605_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4098809490a2905292a121a0a985a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031 box17503_6_gram605_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4098809490a2905292a121a0a985a285a943954354a193814381408182a0 box17503_6_gram605_run8_eq (box17503_6_gram605_run16_eq))

def box17503_6_gram605 : Tree 11 := .close 23 0x4098809490a2905292a121a0a985a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031
private theorem box17503_6_gram605_checked : box17503_6_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram603_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram605_run (by decide +kernel)

def box17503_6_gram603 : Tree 11 := .split 3 0xa25191a851a8 1 8 (135617603363148) box17503_6_gram604 box17503_6_gram605
private theorem box17503_6_gram603_checked : box17503_6_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram602_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram603_run box17503_6_gram603_left_eq box17503_6_gram603_right_eq box17503_6_gram604_checked box17503_6_gram605_checked

private def box17503_6_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram602_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a285904182a0954354a193814081a25153a891a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_6_gram606_run0 : Option (Grid 11) := box17503_6_gram606_run0Rows.map Grid.ofRows
private theorem box17503_6_gram606_run0_eq : (box17503_6_gram602_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a285904182a0954354a193814081a25153a891a851a850a884a1a381a081)) = box17503_6_gram606_run0 := by decide +kernel

private def box17503_6_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram606_run0.bind (run row17503Orientation.signs 8 0x21a0a28582a0a285904182a0954354a193814081))).map Grid.toRows)
private def box17503_6_gram606_run8 : Option (Grid 11) := box17503_6_gram606_run8Rows.map Grid.ofRows
private theorem box17503_6_gram606_run8_eq : (box17503_6_gram606_run0.bind (run row17503Orientation.signs 8 0x21a0a28582a0a285904182a0954354a193814081)) = box17503_6_gram606_run8 := by decide +kernel

private def box17503_6_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram606_run8.bind (run row17503Orientation.signs 2 0x21a0a285))).map Grid.toRows)
private def box17503_6_gram606_run16 : Option (Grid 11) := box17503_6_gram606_run16Rows.map Grid.ofRows
private theorem box17503_6_gram606_run16_eq : (box17503_6_gram606_run8.bind (run row17503Orientation.signs 2 0x21a0a285)) = box17503_6_gram606_run16 := by decide +kernel

private theorem box17503_6_gram606_run : box17503_6_gram602_right.bind (run row17503Orientation.signs 18 0x21a0a28582a0a285904182a0954354a193814081a25153a891a851a850a884a1a381a081) = box17503_6_gram606_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a0a28582a0a285904182a0954354a193814081a25153a891a851a850a884a1a381a081 box17503_6_gram606_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a0a28582a0a285904182a0954354a193814081 box17503_6_gram606_run8_eq (box17503_6_gram606_run16_eq))

private def box17503_6_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram606_run16 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram606_left : Option (Grid 11) := box17503_6_gram606_leftRows.map Grid.ofRows
private theorem box17503_6_gram606_left_eq : splitChild? row17503Orientation.signs box17503_6_gram606_run16 0 0 1 8 (135617603363148) false = box17503_6_gram606_left := by decide +kernel

private def box17503_6_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram606_run16 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram606_right : Option (Grid 11) := box17503_6_gram606_rightRows.map Grid.ofRows
private theorem box17503_6_gram606_right_eq : splitChild? row17503Orientation.signs box17503_6_gram606_run16 0 0 1 8 (135617603363148) true = box17503_6_gram606_right := by decide +kernel

private def box17503_6_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram606_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a9819081a92182a021a0a92091849084954391a2905284a192a1a98193814381a08140818031))).map Grid.toRows)
private def box17503_6_gram607_run0 : Option (Grid 11) := box17503_6_gram607_run0Rows.map Grid.ofRows
private theorem box17503_6_gram607_run0_eq : (box17503_6_gram606_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a9819081a92182a021a0a92091849084954391a2905284a192a1a98193814381a08140818031)) = box17503_6_gram607_run0 := by decide +kernel

private def box17503_6_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram607_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a9819081a92182a021a0a92091849084954391a29052))).map Grid.toRows)
private def box17503_6_gram607_run8 : Option (Grid 11) := box17503_6_gram607_run8Rows.map Grid.ofRows
private theorem box17503_6_gram607_run8_eq : (box17503_6_gram607_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a9819081a92182a021a0a92091849084954391a29052)) = box17503_6_gram607_run8 := by decide +kernel

private def box17503_6_gram607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram607_run8.bind (run row17503Orientation.signs 7 0x50929582905292a1a9819081a921))).map Grid.toRows)
private def box17503_6_gram607_run16 : Option (Grid 11) := box17503_6_gram607_run16Rows.map Grid.ofRows
private theorem box17503_6_gram607_run16_eq : (box17503_6_gram607_run8.bind (run row17503Orientation.signs 7 0x50929582905292a1a9819081a921)) = box17503_6_gram607_run16 := by decide +kernel

private theorem box17503_6_gram607_run : box17503_6_gram606_left.bind (run row17503Orientation.signs 23 0x50929582905292a1a9819081a92182a021a0a92091849084954391a2905284a192a1a98193814381a08140818031) = box17503_6_gram607_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x50929582905292a1a9819081a92182a021a0a92091849084954391a2905284a192a1a98193814381a08140818031 box17503_6_gram607_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x50929582905292a1a9819081a92182a021a0a92091849084954391a29052 box17503_6_gram607_run8_eq (box17503_6_gram607_run16_eq))

def box17503_6_gram607 : Tree 11 := .close 23 0x50929582905292a1a9819081a92182a021a0a92091849084954391a2905284a192a1a98193814381a08140818031
private theorem box17503_6_gram607_checked : box17503_6_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram606_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram607_run (by decide +kernel)

private def box17503_6_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram606_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a9209184908491a2905284a192a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_6_gram608_run0 : Option (Grid 11) := box17503_6_gram608_run0Rows.map Grid.ofRows
private theorem box17503_6_gram608_run0_eq : (box17503_6_gram606_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a9209184908491a2905284a192a190a140a1a981a0818031)) = box17503_6_gram608_run0 := by decide +kernel

private def box17503_6_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram608_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a9209184908491a2))).map Grid.toRows)
private def box17503_6_gram608_run8 : Option (Grid 11) := box17503_6_gram608_run8Rows.map Grid.ofRows
private theorem box17503_6_gram608_run8_eq : (box17503_6_gram608_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a9209184908491a2)) = box17503_6_gram608_run8 := by decide +kernel

private def box17503_6_gram608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram608_run8.bind (run row17503Orientation.signs 3 0x90a2a0929052))).map Grid.toRows)
private def box17503_6_gram608_run16 : Option (Grid 11) := box17503_6_gram608_run16Rows.map Grid.ofRows
private theorem box17503_6_gram608_run16_eq : (box17503_6_gram608_run8.bind (run row17503Orientation.signs 3 0x90a2a0929052)) = box17503_6_gram608_run16 := by decide +kernel

private theorem box17503_6_gram608_run : box17503_6_gram606_right.bind (run row17503Orientation.signs 19 0x90a2a092905292a19081a9419180a9209184908491a2905284a192a190a140a1a981a0818031) = box17503_6_gram608_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90a2a092905292a19081a9419180a9209184908491a2905284a192a190a140a1a981a0818031 box17503_6_gram608_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90a2a092905292a19081a9419180a9209184908491a2 box17503_6_gram608_run8_eq (box17503_6_gram608_run16_eq))

def box17503_6_gram608 : Tree 11 := .close 19 0x90a2a092905292a19081a9419180a9209184908491a2905284a192a190a140a1a981a0818031
private theorem box17503_6_gram608_checked : box17503_6_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram606_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram608_run (by decide +kernel)

def box17503_6_gram606 : Tree 11 := .split 18 0x21a0a28582a0a285904182a0954354a193814081a25153a891a851a850a884a1a381a081 1 8 (135617603363148) box17503_6_gram607 box17503_6_gram608
private theorem box17503_6_gram606_checked : box17503_6_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram602_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram606_run box17503_6_gram606_left_eq box17503_6_gram606_right_eq box17503_6_gram607_checked box17503_6_gram608_checked

def box17503_6_gram602 : Tree 11 := .split 5 0xa04190414381408184a1 8 10 (-108188775249351) box17503_6_gram603 box17503_6_gram606
private theorem box17503_6_gram602_checked : box17503_6_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram601_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram602_run box17503_6_gram602_left_eq box17503_6_gram602_right_eq box17503_6_gram603_checked box17503_6_gram606_checked

private def box17503_6_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram601_right.bind (run row17503Orientation.signs 5 0x938191a451a440a1a081))).map Grid.toRows)
private def box17503_6_gram609_run0 : Option (Grid 11) := box17503_6_gram609_run0Rows.map Grid.ofRows
private theorem box17503_6_gram609_run0_eq : (box17503_6_gram601_right.bind (run row17503Orientation.signs 5 0x938191a451a440a1a081)) = box17503_6_gram609_run0 := by decide +kernel

private theorem box17503_6_gram609_run : box17503_6_gram601_right.bind (run row17503Orientation.signs 5 0x938191a451a440a1a081) = box17503_6_gram609_run0 :=
  box17503_6_gram609_run0_eq

private def box17503_6_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram609_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram609_left : Option (Grid 11) := box17503_6_gram609_leftRows.map Grid.ofRows
private theorem box17503_6_gram609_left_eq : splitChild? row17503Orientation.signs box17503_6_gram609_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram609_left := by decide +kernel

private def box17503_6_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram609_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram609_right : Option (Grid 11) := box17503_6_gram609_rightRows.map Grid.ofRows
private theorem box17503_6_gram609_right_eq : splitChild? row17503Orientation.signs box17503_6_gram609_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram609_right := by decide +kernel

private def box17503_6_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram609_left.bind (run row17503Orientation.signs 8 0x504354a14381903153a891a851a884a1a381))).map Grid.toRows)
private def box17503_6_gram610_run0 : Option (Grid 11) := box17503_6_gram610_run0Rows.map Grid.ofRows
private theorem box17503_6_gram610_run0_eq : (box17503_6_gram609_left.bind (run row17503Orientation.signs 8 0x504354a14381903153a891a851a884a1a381)) = box17503_6_gram610_run0 := by decide +kernel

private def box17503_6_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram610_run0.bind (run row17503Orientation.signs 1 0x5043))).map Grid.toRows)
private def box17503_6_gram610_run8 : Option (Grid 11) := box17503_6_gram610_run8Rows.map Grid.ofRows
private theorem box17503_6_gram610_run8_eq : (box17503_6_gram610_run0.bind (run row17503Orientation.signs 1 0x5043)) = box17503_6_gram610_run8 := by decide +kernel

private theorem box17503_6_gram610_run : box17503_6_gram609_left.bind (run row17503Orientation.signs 9 0x504354a14381903153a891a851a884a1a381) = box17503_6_gram610_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x504354a14381903153a891a851a884a1a381 box17503_6_gram610_run0_eq (box17503_6_gram610_run8_eq)

private def box17503_6_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram610_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram610_left : Option (Grid 11) := box17503_6_gram610_leftRows.map Grid.ofRows
private theorem box17503_6_gram610_left_eq : splitChild? row17503Orientation.signs box17503_6_gram610_run8 0 0 1 8 (135617603363148) false = box17503_6_gram610_left := by decide +kernel

private def box17503_6_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram610_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram610_right : Option (Grid 11) := box17503_6_gram610_rightRows.map Grid.ofRows
private theorem box17503_6_gram610_right_eq : splitChild? row17503Orientation.signs box17503_6_gram610_run8 0 0 1 8 (135617603363148) true = box17503_6_gram610_right := by decide +kernel

private def box17503_6_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram610_left.bind (run row17503Orientation.signs 8 0x809490a2905292a12130321032a9a285a94395434381408182a0a250215051a850a884a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram611_run0 : Option (Grid 11) := box17503_6_gram611_run0Rows.map Grid.ofRows
private theorem box17503_6_gram611_run0_eq : (box17503_6_gram610_left.bind (run row17503Orientation.signs 8 0x809490a2905292a12130321032a9a285a94395434381408182a0a250215051a850a884a1a981a3819381a0818031)) = box17503_6_gram611_run0 := by decide +kernel

private def box17503_6_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram611_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a12130321032a9a285a94395434381408182a0a2502150))).map Grid.toRows)
private def box17503_6_gram611_run8 : Option (Grid 11) := box17503_6_gram611_run8Rows.map Grid.ofRows
private theorem box17503_6_gram611_run8_eq : (box17503_6_gram611_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a12130321032a9a285a94395434381408182a0a2502150)) = box17503_6_gram611_run8 := by decide +kernel

private def box17503_6_gram611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram611_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a12130321032a9))).map Grid.toRows)
private def box17503_6_gram611_run16 : Option (Grid 11) := box17503_6_gram611_run16Rows.map Grid.ofRows
private theorem box17503_6_gram611_run16_eq : (box17503_6_gram611_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a12130321032a9)) = box17503_6_gram611_run16 := by decide +kernel

private theorem box17503_6_gram611_run : box17503_6_gram610_left.bind (run row17503Orientation.signs 23 0x809490a2905292a12130321032a9a285a94395434381408182a0a250215051a850a884a1a981a3819381a0818031) = box17503_6_gram611_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a12130321032a9a285a94395434381408182a0a250215051a850a884a1a981a3819381a0818031 box17503_6_gram611_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a12130321032a9a285a94395434381408182a0a2502150 box17503_6_gram611_run8_eq (box17503_6_gram611_run16_eq))

def box17503_6_gram611 : Tree 11 := .close 23 0x809490a2905292a12130321032a9a285a94395434381408182a0a250215051a850a884a1a981a3819381a0818031
private theorem box17503_6_gram611_checked : box17503_6_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram610_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram611_run (by decide +kernel)

private def box17503_6_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram610_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a9412150519891a4954375a154a191a85198a985954354a191a851a850a8718387a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram612_run0 : Option (Grid 11) := box17503_6_gram612_run0Rows.map Grid.ofRows
private theorem box17503_6_gram612_run0_eq : (box17503_6_gram610_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a9412150519891a4954375a154a191a85198a985954354a191a851a850a8718387a1a38193814381a0818031)) = box17503_6_gram612_run0 := by decide +kernel

private def box17503_6_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram612_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a9412150519891a4954375a154a191a85198a985954354a191a851a8))).map Grid.toRows)
private def box17503_6_gram612_run8 : Option (Grid 11) := box17503_6_gram612_run8Rows.map Grid.ofRows
private theorem box17503_6_gram612_run8_eq : (box17503_6_gram612_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a9412150519891a4954375a154a191a85198a985954354a191a851a8)) = box17503_6_gram612_run8 := by decide +kernel

private def box17503_6_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram612_run8.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a9412150519891a4954375a1))).map Grid.toRows)
private def box17503_6_gram612_run16 : Option (Grid 11) := box17503_6_gram612_run16Rows.map Grid.ofRows
private theorem box17503_6_gram612_run16_eq : (box17503_6_gram612_run8.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a9412150519891a4954375a1)) = box17503_6_gram612_run16 := by decide +kernel

private def box17503_6_gram612_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram612_run16.bind (run row17503Orientation.signs 6 0x312032a921a9927697a19381))).map Grid.toRows)
private def box17503_6_gram612_run24 : Option (Grid 11) := box17503_6_gram612_run24Rows.map Grid.ofRows
private theorem box17503_6_gram612_run24_eq : (box17503_6_gram612_run16.bind (run row17503Orientation.signs 6 0x312032a921a9927697a19381)) = box17503_6_gram612_run24 := by decide +kernel

private theorem box17503_6_gram612_run : box17503_6_gram610_right.bind (run row17503Orientation.signs 30 0x312032a921a9927697a19381a2517251a9412150519891a4954375a154a191a85198a985954354a191a851a850a8718387a1a38193814381a0818031) = box17503_6_gram612_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312032a921a9927697a19381a2517251a9412150519891a4954375a154a191a85198a985954354a191a851a850a8718387a1a38193814381a0818031 box17503_6_gram612_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a921a9927697a19381a2517251a9412150519891a4954375a154a191a85198a985954354a191a851a8 box17503_6_gram612_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a9927697a19381a2517251a9412150519891a4954375a1 box17503_6_gram612_run16_eq (box17503_6_gram612_run24_eq)))

def box17503_6_gram612 : Tree 11 := .close 30 0x312032a921a9927697a19381a2517251a9412150519891a4954375a154a191a85198a985954354a191a851a850a8718387a1a38193814381a0818031
private theorem box17503_6_gram612_checked : box17503_6_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram610_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram612_run (by decide +kernel)

def box17503_6_gram610 : Tree 11 := .split 9 0x504354a14381903153a891a851a884a1a381 1 8 (135617603363148) box17503_6_gram611 box17503_6_gram612
private theorem box17503_6_gram610_checked : box17503_6_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram609_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram610_run box17503_6_gram610_left_eq box17503_6_gram610_right_eq box17503_6_gram611_checked box17503_6_gram612_checked

private def box17503_6_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram609_right.bind (run row17503Orientation.signs 8 0x903154a19381a25153a891a851a884a1a381))).map Grid.toRows)
private def box17503_6_gram613_run0 : Option (Grid 11) := box17503_6_gram613_run0Rows.map Grid.ofRows
private theorem box17503_6_gram613_run0_eq : (box17503_6_gram609_right.bind (run row17503Orientation.signs 8 0x903154a19381a25153a891a851a884a1a381)) = box17503_6_gram613_run0 := by decide +kernel

private def box17503_6_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram613_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_6_gram613_run8 : Option (Grid 11) := box17503_6_gram613_run8Rows.map Grid.ofRows
private theorem box17503_6_gram613_run8_eq : (box17503_6_gram613_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_6_gram613_run8 := by decide +kernel

private theorem box17503_6_gram613_run : box17503_6_gram609_right.bind (run row17503Orientation.signs 9 0x903154a19381a25153a891a851a884a1a381) = box17503_6_gram613_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x903154a19381a25153a891a851a884a1a381 box17503_6_gram613_run0_eq (box17503_6_gram613_run8_eq)

private def box17503_6_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram613_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram613_left : Option (Grid 11) := box17503_6_gram613_leftRows.map Grid.ofRows
private theorem box17503_6_gram613_left_eq : splitChild? row17503Orientation.signs box17503_6_gram613_run8 0 0 1 8 (135617603363148) false = box17503_6_gram613_left := by decide +kernel

private def box17503_6_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram613_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram613_right : Option (Grid 11) := box17503_6_gram613_rightRows.map Grid.ofRows
private theorem box17503_6_gram613_right_eq : splitChild? row17503Orientation.signs box17503_6_gram613_run8 0 0 1 8 (135617603363148) true = box17503_6_gram613_right := by decide +kernel

private def box17503_6_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram613_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a92091a8a985a2859285a94395439062605254a192a1938143819081a25182a0215053a851a850a89184a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram614_run0 : Option (Grid 11) := box17503_6_gram614_run0Rows.map Grid.ofRows
private theorem box17503_6_gram614_run0_eq : (box17503_6_gram613_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a92091a8a985a2859285a94395439062605254a192a1938143819081a25182a0215053a851a850a89184a94384a1a981a38193814381a0818031)) = box17503_6_gram614_run0 := by decide +kernel

private def box17503_6_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram614_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a92091a8a985a2859285a94395439062605254a192a1938143819081a25182a0215053a851a850a89184))).map Grid.toRows)
private def box17503_6_gram614_run8 : Option (Grid 11) := box17503_6_gram614_run8Rows.map Grid.ofRows
private theorem box17503_6_gram614_run8_eq : (box17503_6_gram614_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a92091a8a985a2859285a94395439062605254a192a1938143819081a25182a0215053a851a850a89184)) = box17503_6_gram614_run8 := by decide +kernel

private def box17503_6_gram614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram614_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a92091a8a985a2859285a94395439062605254a192a193814381))).map Grid.toRows)
private def box17503_6_gram614_run16 : Option (Grid 11) := box17503_6_gram614_run16Rows.map Grid.ofRows
private theorem box17503_6_gram614_run16_eq : (box17503_6_gram614_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a92091a8a985a2859285a94395439062605254a192a193814381)) = box17503_6_gram614_run16 := by decide +kernel

private def box17503_6_gram614_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram614_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a92091a8a985a2859285))).map Grid.toRows)
private def box17503_6_gram614_run24 : Option (Grid 11) := box17503_6_gram614_run24Rows.map Grid.ofRows
private theorem box17503_6_gram614_run24_eq : (box17503_6_gram614_run16.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a92091a8a985a2859285)) = box17503_6_gram614_run24 := by decide +kernel

private def box17503_6_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram614_run24.bind (run row17503Orientation.signs 3 0x90a2a0929052))).map Grid.toRows)
private def box17503_6_gram614_run32 : Option (Grid 11) := box17503_6_gram614_run32Rows.map Grid.ofRows
private theorem box17503_6_gram614_run32_eq : (box17503_6_gram614_run24.bind (run row17503Orientation.signs 3 0x90a2a0929052)) = box17503_6_gram614_run32 := by decide +kernel

private theorem box17503_6_gram614_run : box17503_6_gram613_left.bind (run row17503Orientation.signs 35 0x90a2a092905292a1908121a0a92091a8a985a2859285a94395439062605254a192a1938143819081a25182a0215053a851a850a89184a94384a1a981a38193814381a0818031) = box17503_6_gram614_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x90a2a092905292a1908121a0a92091a8a985a2859285a94395439062605254a192a1938143819081a25182a0215053a851a850a89184a94384a1a981a38193814381a0818031 box17503_6_gram614_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x90a2a092905292a1908121a0a92091a8a985a2859285a94395439062605254a192a1938143819081a25182a0215053a851a850a89184 box17503_6_gram614_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x90a2a092905292a1908121a0a92091a8a985a2859285a94395439062605254a192a193814381 box17503_6_gram614_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x90a2a092905292a1908121a0a92091a8a985a2859285 box17503_6_gram614_run24_eq (box17503_6_gram614_run32_eq))))

def box17503_6_gram614 : Tree 11 := .close 35 0x90a2a092905292a1908121a0a92091a8a985a2859285a94395439062605254a192a1938143819081a25182a0215053a851a850a89184a94384a1a981a38193814381a0818031
private theorem box17503_6_gram614_checked : box17503_6_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram613_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram614_run (by decide +kernel)

private def box17503_6_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram613_right.bind (run row17503Orientation.signs 8 0x9352953292a19381321021a995a8a28591a4a9439381438182a0215053a891a851a850a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram615_run0 : Option (Grid 11) := box17503_6_gram615_run0Rows.map Grid.ofRows
private theorem box17503_6_gram615_run0_eq : (box17503_6_gram613_right.bind (run row17503Orientation.signs 8 0x9352953292a19381321021a995a8a28591a4a9439381438182a0215053a891a851a850a8a985954384a1a38193814381a0818031)) = box17503_6_gram615_run0 := by decide +kernel

private def box17503_6_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram615_run0.bind (run row17503Orientation.signs 8 0x9352953292a19381321021a995a8a28591a4a9439381438182a0215053a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram615_run8 : Option (Grid 11) := box17503_6_gram615_run8Rows.map Grid.ofRows
private theorem box17503_6_gram615_run8_eq : (box17503_6_gram615_run0.bind (run row17503Orientation.signs 8 0x9352953292a19381321021a995a8a28591a4a9439381438182a0215053a891a851a850a8)) = box17503_6_gram615_run8 := by decide +kernel

private def box17503_6_gram615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram615_run8.bind (run row17503Orientation.signs 8 0x9352953292a19381321021a995a8a28591a4a943))).map Grid.toRows)
private def box17503_6_gram615_run16 : Option (Grid 11) := box17503_6_gram615_run16Rows.map Grid.ofRows
private theorem box17503_6_gram615_run16_eq : (box17503_6_gram615_run8.bind (run row17503Orientation.signs 8 0x9352953292a19381321021a995a8a28591a4a943)) = box17503_6_gram615_run16 := by decide +kernel

private def box17503_6_gram615_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram615_run16.bind (run row17503Orientation.signs 2 0x93529532))).map Grid.toRows)
private def box17503_6_gram615_run24 : Option (Grid 11) := box17503_6_gram615_run24Rows.map Grid.ofRows
private theorem box17503_6_gram615_run24_eq : (box17503_6_gram615_run16.bind (run row17503Orientation.signs 2 0x93529532)) = box17503_6_gram615_run24 := by decide +kernel

private theorem box17503_6_gram615_run : box17503_6_gram613_right.bind (run row17503Orientation.signs 26 0x9352953292a19381321021a995a8a28591a4a9439381438182a0215053a891a851a850a8a985954384a1a38193814381a0818031) = box17503_6_gram615_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9352953292a19381321021a995a8a28591a4a9439381438182a0215053a891a851a850a8a985954384a1a38193814381a0818031 box17503_6_gram615_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9352953292a19381321021a995a8a28591a4a9439381438182a0215053a891a851a850a8 box17503_6_gram615_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9352953292a19381321021a995a8a28591a4a943 box17503_6_gram615_run16_eq (box17503_6_gram615_run24_eq)))

def box17503_6_gram615 : Tree 11 := .close 26 0x9352953292a19381321021a995a8a28591a4a9439381438182a0215053a891a851a850a8a985954384a1a38193814381a0818031
private theorem box17503_6_gram615_checked : box17503_6_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram613_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram615_run (by decide +kernel)

def box17503_6_gram613 : Tree 11 := .split 9 0x903154a19381a25153a891a851a884a1a381 1 8 (135617603363148) box17503_6_gram614 box17503_6_gram615
private theorem box17503_6_gram613_checked : box17503_6_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram609_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram613_run box17503_6_gram613_left_eq box17503_6_gram613_right_eq box17503_6_gram614_checked box17503_6_gram615_checked

def box17503_6_gram609 : Tree 11 := .split 5 0x938191a451a440a1a081 8 10 (-108188775249351) box17503_6_gram610 box17503_6_gram613
private theorem box17503_6_gram609_checked : box17503_6_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram601_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram609_run box17503_6_gram609_left_eq box17503_6_gram609_right_eq box17503_6_gram610_checked box17503_6_gram613_checked

def box17503_6_gram601 : Tree 11 := .split 1 0x8031 1 10 (133628207861626) box17503_6_gram602 box17503_6_gram609
private theorem box17503_6_gram601_checked : box17503_6_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram593_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram601_run box17503_6_gram601_left_eq box17503_6_gram601_right_eq box17503_6_gram602_checked box17503_6_gram609_checked

def box17503_6_gram593 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram594 box17503_6_gram601
theorem box17503_6_gram593_checked : box17503_6_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram567_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram593_run box17503_6_gram593_left_eq box17503_6_gram593_right_eq box17503_6_gram594_checked box17503_6_gram601_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

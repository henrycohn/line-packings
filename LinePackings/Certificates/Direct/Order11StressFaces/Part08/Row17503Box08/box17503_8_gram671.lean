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
private theorem box17503_8_gram671_run : box17503_8_gram641_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram641_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram641_right

private def box17503_8_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram641_right 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram671_left : Option (Grid 11) := box17503_8_gram671_leftRows.map Grid.ofRows
private theorem box17503_8_gram671_left_eq : splitChild? row17503Orientation.signs box17503_8_gram641_right 0 0 1 8 (124662301298082) false = box17503_8_gram671_left := by decide +kernel

private def box17503_8_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram641_right 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram671_right : Option (Grid 11) := box17503_8_gram671_rightRows.map Grid.ofRows
private theorem box17503_8_gram671_right_eq : splitChild? row17503Orientation.signs box17503_8_gram641_right 0 0 1 8 (124662301298082) true = box17503_8_gram671_right := by decide +kernel

private def box17503_8_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram671_left.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_8_gram672_run0 : Option (Grid 11) := box17503_8_gram672_run0Rows.map Grid.ofRows
private theorem box17503_8_gram672_run0_eq : (box17503_8_gram671_left.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_8_gram672_run0 := by decide +kernel

private theorem box17503_8_gram672_run : box17503_8_gram671_left.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_8_gram672_run0 :=
  box17503_8_gram672_run0_eq

private def box17503_8_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram672_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram672_left : Option (Grid 11) := box17503_8_gram672_leftRows.map Grid.ofRows
private theorem box17503_8_gram672_left_eq : splitChild? row17503Orientation.signs box17503_8_gram672_run0 0 0 1 10 (134972278045933) false = box17503_8_gram672_left := by decide +kernel

private def box17503_8_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram672_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram672_right : Option (Grid 11) := box17503_8_gram672_rightRows.map Grid.ofRows
private theorem box17503_8_gram672_right_eq : splitChild? row17503Orientation.signs box17503_8_gram672_run0 0 0 1 10 (134972278045933) true = box17503_8_gram672_right := by decide +kernel

private def box17503_8_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram672_left.bind (run row17503Orientation.signs 4 0x9041408184a0a081))).map Grid.toRows)
private def box17503_8_gram673_run0 : Option (Grid 11) := box17503_8_gram673_run0Rows.map Grid.ofRows
private theorem box17503_8_gram673_run0_eq : (box17503_8_gram672_left.bind (run row17503Orientation.signs 4 0x9041408184a0a081)) = box17503_8_gram673_run0 := by decide +kernel

private theorem box17503_8_gram673_run : box17503_8_gram672_left.bind (run row17503Orientation.signs 4 0x9041408184a0a081) = box17503_8_gram673_run0 :=
  box17503_8_gram673_run0_eq

private def box17503_8_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram673_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram673_left : Option (Grid 11) := box17503_8_gram673_leftRows.map Grid.ofRows
private theorem box17503_8_gram673_left_eq : splitChild? row17503Orientation.signs box17503_8_gram673_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram673_left := by decide +kernel

private def box17503_8_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram673_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram673_right : Option (Grid 11) := box17503_8_gram673_rightRows.map Grid.ofRows
private theorem box17503_8_gram673_right_eq : splitChild? row17503Orientation.signs box17503_8_gram673_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram673_right := by decide +kernel

private def box17503_8_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram673_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212180a9204298a2859184905292a184a082a042a021a0a980a28582a091849084954354a1938143814081a25184a053a851a850a882a5a081))).map Grid.toRows)
private def box17503_8_gram674_run0 : Option (Grid 11) := box17503_8_gram674_run0Rows.map Grid.ofRows
private theorem box17503_8_gram674_run0_eq : (box17503_8_gram673_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212180a9204298a2859184905292a184a082a042a021a0a980a28582a091849084954354a1938143814081a25184a053a851a850a882a5a081)) = box17503_8_gram674_run0 := by decide +kernel

private def box17503_8_gram674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram674_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212180a9204298a2859184905292a184a082a042a021a0a980a28582a091849084954354a193814381))).map Grid.toRows)
private def box17503_8_gram674_run8 : Option (Grid 11) := box17503_8_gram674_run8Rows.map Grid.ofRows
private theorem box17503_8_gram674_run8_eq : (box17503_8_gram674_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212180a9204298a2859184905292a184a082a042a021a0a980a28582a091849084954354a193814381)) = box17503_8_gram674_run8 := by decide +kernel

private def box17503_8_gram674_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram674_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212180a9204298a2859184905292a184a082a042a021a0a980))).map Grid.toRows)
private def box17503_8_gram674_run16 : Option (Grid 11) := box17503_8_gram674_run16Rows.map Grid.ofRows
private theorem box17503_8_gram674_run16_eq : (box17503_8_gram674_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212180a9204298a2859184905292a184a082a042a021a0a980)) = box17503_8_gram674_run16 := by decide +kernel

private def box17503_8_gram674_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram674_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212180a9204298a285))).map Grid.toRows)
private def box17503_8_gram674_run24 : Option (Grid 11) := box17503_8_gram674_run24Rows.map Grid.ofRows
private theorem box17503_8_gram674_run24_eq : (box17503_8_gram674_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a9212180a9204298a285)) = box17503_8_gram674_run24 := by decide +kernel

private theorem box17503_8_gram674_run : box17503_8_gram673_left.bind (run row17503Orientation.signs 32 0xa94292a142a1a9212180a9204298a2859184905292a184a082a042a021a0a980a28582a091849084954354a1938143814081a25184a053a851a850a882a5a081) = box17503_8_gram674_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa94292a142a1a9212180a9204298a2859184905292a184a082a042a021a0a980a28582a091849084954354a1938143814081a25184a053a851a850a882a5a081 box17503_8_gram674_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa94292a142a1a9212180a9204298a2859184905292a184a082a042a021a0a980a28582a091849084954354a193814381 box17503_8_gram674_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa94292a142a1a9212180a9204298a2859184905292a184a082a042a021a0a980 box17503_8_gram674_run16_eq (box17503_8_gram674_run24_eq)))

def box17503_8_gram674 : Tree 11 := .close 32 0xa94292a142a1a9212180a9204298a2859184905292a184a082a042a021a0a980a28582a091849084954354a1938143814081a25184a053a851a850a882a5a081
private theorem box17503_8_gram674_checked : box17503_8_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram673_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram674_run (by decide +kernel)

private def box17503_8_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram673_right.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a021a99276a285728591849084954375a1a981978193814381873184a082a09184718387a154a14081a25184a075a853a851a850a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_8_gram675_run0 : Option (Grid 11) := box17503_8_gram675_run0Rows.map Grid.ofRows
private theorem box17503_8_gram675_run0_eq : (box17503_8_gram673_right.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a021a99276a285728591849084954375a1a981978193814381873184a082a09184718387a154a14081a25184a075a853a851a850a887a3a381a081408184a0)) = box17503_8_gram675_run0 := by decide +kernel

private def box17503_8_gram675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram675_run0.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a021a99276a285728591849084954375a1a981978193814381873184a082a09184718387a154a14081a25184a075a8))).map Grid.toRows)
private def box17503_8_gram675_run8 : Option (Grid 11) := box17503_8_gram675_run8Rows.map Grid.ofRows
private theorem box17503_8_gram675_run8_eq : (box17503_8_gram675_run0.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a021a99276a285728591849084954375a1a981978193814381873184a082a09184718387a154a14081a25184a075a8)) = box17503_8_gram675_run8 := by decide +kernel

private def box17503_8_gram675_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram675_run8.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a021a99276a285728591849084954375a1a981978193814381873184a082a0))).map Grid.toRows)
private def box17503_8_gram675_run16 : Option (Grid 11) := box17503_8_gram675_run16Rows.map Grid.ofRows
private theorem box17503_8_gram675_run16_eq : (box17503_8_gram675_run8.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a021a99276a285728591849084954375a1a981978193814381873184a082a0)) = box17503_8_gram675_run16 := by decide +kernel

private def box17503_8_gram675_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram675_run16.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a021a99276a2857285918490849543))).map Grid.toRows)
private def box17503_8_gram675_run24 : Option (Grid 11) := box17503_8_gram675_run24Rows.map Grid.ofRows
private theorem box17503_8_gram675_run24_eq : (box17503_8_gram675_run16.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a021a99276a2857285918490849543)) = box17503_8_gram675_run24 := by decide +kernel

private def box17503_8_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram675_run24.bind (run row17503Orientation.signs 5 0x50929582905292a182a0))).map Grid.toRows)
private def box17503_8_gram675_run32 : Option (Grid 11) := box17503_8_gram675_run32Rows.map Grid.ofRows
private theorem box17503_8_gram675_run32_eq : (box17503_8_gram675_run24.bind (run row17503Orientation.signs 5 0x50929582905292a182a0)) = box17503_8_gram675_run32 := by decide +kernel

private theorem box17503_8_gram675_run : box17503_8_gram673_right.bind (run row17503Orientation.signs 37 0x50929582905292a182a021a021a99276a285728591849084954375a1a981978193814381873184a082a09184718387a154a14081a25184a075a853a851a850a887a3a381a081408184a0) = box17503_8_gram675_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x50929582905292a182a021a021a99276a285728591849084954375a1a981978193814381873184a082a09184718387a154a14081a25184a075a853a851a850a887a3a381a081408184a0 box17503_8_gram675_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x50929582905292a182a021a021a99276a285728591849084954375a1a981978193814381873184a082a09184718387a154a14081a25184a075a8 box17503_8_gram675_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x50929582905292a182a021a021a99276a285728591849084954375a1a981978193814381873184a082a0 box17503_8_gram675_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x50929582905292a182a021a021a99276a2857285918490849543 box17503_8_gram675_run24_eq (box17503_8_gram675_run32_eq))))

def box17503_8_gram675 : Tree 11 := .close 37 0x50929582905292a182a021a021a99276a285728591849084954375a1a981978193814381873184a082a09184718387a154a14081a25184a075a853a851a850a887a3a381a081408184a0
private theorem box17503_8_gram675_checked : box17503_8_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram673_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram675_run (by decide +kernel)

def box17503_8_gram673 : Tree 11 := .split 4 0x9041408184a0a081 8 10 (-109726581454584) box17503_8_gram674 box17503_8_gram675
private theorem box17503_8_gram673_checked : box17503_8_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram672_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram673_run box17503_8_gram673_left_eq box17503_8_gram673_right_eq box17503_8_gram674_checked box17503_8_gram675_checked

private def box17503_8_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram672_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_8_gram676_run0 : Option (Grid 11) := box17503_8_gram676_run0Rows.map Grid.ofRows
private theorem box17503_8_gram676_run0_eq : (box17503_8_gram672_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_8_gram676_run0 := by decide +kernel

private theorem box17503_8_gram676_run : box17503_8_gram672_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_8_gram676_run0 :=
  box17503_8_gram676_run0_eq

private def box17503_8_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram676_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram676_left : Option (Grid 11) := box17503_8_gram676_leftRows.map Grid.ofRows
private theorem box17503_8_gram676_left_eq : splitChild? row17503Orientation.signs box17503_8_gram676_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram676_left := by decide +kernel

private def box17503_8_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram676_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram676_right : Option (Grid 11) := box17503_8_gram676_rightRows.map Grid.ofRows
private theorem box17503_8_gram676_right_eq : splitChild? row17503Orientation.signs box17503_8_gram676_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram676_right := by decide +kernel

private def box17503_8_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram676_left.bind (run row17503Orientation.signs 8 0x809490a24081a94191a2905292a121a0a28582a0a28582a0954354a193814381a2519041215053a851a850a884a1a981a381a081))).map Grid.toRows)
private def box17503_8_gram677_run0 : Option (Grid 11) := box17503_8_gram677_run0Rows.map Grid.ofRows
private theorem box17503_8_gram677_run0_eq : (box17503_8_gram676_left.bind (run row17503Orientation.signs 8 0x809490a24081a94191a2905292a121a0a28582a0a28582a0954354a193814381a2519041215053a851a850a884a1a981a381a081)) = box17503_8_gram677_run0 := by decide +kernel

private def box17503_8_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram677_run0.bind (run row17503Orientation.signs 8 0x809490a24081a94191a2905292a121a0a28582a0a28582a0954354a193814381a2519041))).map Grid.toRows)
private def box17503_8_gram677_run8 : Option (Grid 11) := box17503_8_gram677_run8Rows.map Grid.ofRows
private theorem box17503_8_gram677_run8_eq : (box17503_8_gram677_run0.bind (run row17503Orientation.signs 8 0x809490a24081a94191a2905292a121a0a28582a0a28582a0954354a193814381a2519041)) = box17503_8_gram677_run8 := by decide +kernel

private def box17503_8_gram677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram677_run8.bind (run row17503Orientation.signs 8 0x809490a24081a94191a2905292a121a0a28582a0))).map Grid.toRows)
private def box17503_8_gram677_run16 : Option (Grid 11) := box17503_8_gram677_run16Rows.map Grid.ofRows
private theorem box17503_8_gram677_run16_eq : (box17503_8_gram677_run8.bind (run row17503Orientation.signs 8 0x809490a24081a94191a2905292a121a0a28582a0)) = box17503_8_gram677_run16 := by decide +kernel

private def box17503_8_gram677_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram677_run16.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_8_gram677_run24 : Option (Grid 11) := box17503_8_gram677_run24Rows.map Grid.ofRows
private theorem box17503_8_gram677_run24_eq : (box17503_8_gram677_run16.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_8_gram677_run24 := by decide +kernel

private theorem box17503_8_gram677_run : box17503_8_gram676_left.bind (run row17503Orientation.signs 26 0x809490a24081a94191a2905292a121a0a28582a0a28582a0954354a193814381a2519041215053a851a850a884a1a981a381a081) = box17503_8_gram677_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490a24081a94191a2905292a121a0a28582a0a28582a0954354a193814381a2519041215053a851a850a884a1a981a381a081 box17503_8_gram677_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a24081a94191a2905292a121a0a28582a0a28582a0954354a193814381a2519041 box17503_8_gram677_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a24081a94191a2905292a121a0a28582a0 box17503_8_gram677_run16_eq (box17503_8_gram677_run24_eq)))

def box17503_8_gram677 : Tree 11 := .close 26 0x809490a24081a94191a2905292a121a0a28582a0a28582a0954354a193814381a2519041215053a851a850a884a1a981a381a081
private theorem box17503_8_gram677_checked : box17503_8_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram676_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram677_run (by decide +kernel)

private def box17503_8_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram676_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a285928590849543906292a19381438182a021a0a980a285918484a082a0605254a14081a251904184a053a851a850a8a381a081))).map Grid.toRows)
private def box17503_8_gram678_run0 : Option (Grid 11) := box17503_8_gram678_run0Rows.map Grid.ofRows
private theorem box17503_8_gram678_run0_eq : (box17503_8_gram676_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a285928590849543906292a19381438182a021a0a980a285918484a082a0605254a14081a251904184a053a851a850a8a381a081)) = box17503_8_gram678_run0 := by decide +kernel

private def box17503_8_gram678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram678_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a285928590849543906292a19381438182a021a0a980a285918484a082a0605254a14081))).map Grid.toRows)
private def box17503_8_gram678_run8 : Option (Grid 11) := box17503_8_gram678_run8Rows.map Grid.ofRows
private theorem box17503_8_gram678_run8_eq : (box17503_8_gram678_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a285928590849543906292a19381438182a021a0a980a285918484a082a0605254a14081)) = box17503_8_gram678_run8 := by decide +kernel

private def box17503_8_gram678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram678_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a285928590849543906292a19381438182a021a0))).map Grid.toRows)
private def box17503_8_gram678_run16 : Option (Grid 11) := box17503_8_gram678_run16Rows.map Grid.ofRows
private theorem box17503_8_gram678_run16_eq : (box17503_8_gram678_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a285928590849543906292a19381438182a021a0)) = box17503_8_gram678_run16 := by decide +kernel

private def box17503_8_gram678_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram678_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a2859285))).map Grid.toRows)
private def box17503_8_gram678_run24 : Option (Grid 11) := box17503_8_gram678_run24Rows.map Grid.ofRows
private theorem box17503_8_gram678_run24_eq : (box17503_8_gram678_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a2859285)) = box17503_8_gram678_run24 := by decide +kernel

private def box17503_8_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram678_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_8_gram678_run32 : Option (Grid 11) := box17503_8_gram678_run32Rows.map Grid.ofRows
private theorem box17503_8_gram678_run32_eq : (box17503_8_gram678_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_8_gram678_run32 := by decide +kernel

private theorem box17503_8_gram678_run : box17503_8_gram676_right.bind (run row17503Orientation.signs 33 0x809490a2905292a121a0a980a920a285928590849543906292a19381438182a021a0a980a285918484a082a0605254a14081a251904184a053a851a850a8a381a081) = box17503_8_gram678_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x809490a2905292a121a0a980a920a285928590849543906292a19381438182a021a0a980a285918484a082a0605254a14081a251904184a053a851a850a8a381a081 box17503_8_gram678_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a121a0a980a920a285928590849543906292a19381438182a021a0a980a285918484a082a0605254a14081 box17503_8_gram678_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a121a0a980a920a285928590849543906292a19381438182a021a0 box17503_8_gram678_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a121a0a980a920a2859285 box17503_8_gram678_run24_eq (box17503_8_gram678_run32_eq))))

def box17503_8_gram678 : Tree 11 := .close 33 0x809490a2905292a121a0a980a920a285928590849543906292a19381438182a021a0a980a285918484a082a0605254a14081a251904184a053a851a850a8a381a081
private theorem box17503_8_gram678_checked : box17503_8_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram676_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram678_run (by decide +kernel)

def box17503_8_gram676 : Tree 11 := .split 2 0x91a451a4 8 10 (-109726581454584) box17503_8_gram677 box17503_8_gram678
private theorem box17503_8_gram676_checked : box17503_8_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram672_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram676_run box17503_8_gram676_left_eq box17503_8_gram676_right_eq box17503_8_gram677_checked box17503_8_gram678_checked

def box17503_8_gram672 : Tree 11 := .split 4 0xa041408184a18031 1 10 (134972278045933) box17503_8_gram673 box17503_8_gram676
private theorem box17503_8_gram672_checked : box17503_8_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram671_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram672_run box17503_8_gram672_left_eq box17503_8_gram672_right_eq box17503_8_gram673_checked box17503_8_gram676_checked

private def box17503_8_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram671_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram679_run0 : Option (Grid 11) := box17503_8_gram679_run0Rows.map Grid.ofRows
private theorem box17503_8_gram679_run0_eq : (box17503_8_gram671_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram679_run0 := by decide +kernel

private theorem box17503_8_gram679_run : box17503_8_gram671_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram679_run0 :=
  box17503_8_gram679_run0_eq

private def box17503_8_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram679_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram679_left : Option (Grid 11) := box17503_8_gram679_leftRows.map Grid.ofRows
private theorem box17503_8_gram679_left_eq : splitChild? row17503Orientation.signs box17503_8_gram679_run0 0 0 1 10 (134972278045933) false = box17503_8_gram679_left := by decide +kernel

private def box17503_8_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram679_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram679_right : Option (Grid 11) := box17503_8_gram679_rightRows.map Grid.ofRows
private theorem box17503_8_gram679_right_eq : splitChild? row17503Orientation.signs box17503_8_gram679_run0 0 0 1 10 (134972278045933) true = box17503_8_gram679_right := by decide +kernel

private def box17503_8_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram679_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_8_gram680_run0 : Option (Grid 11) := box17503_8_gram680_run0Rows.map Grid.ofRows
private theorem box17503_8_gram680_run0_eq : (box17503_8_gram679_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_8_gram680_run0 := by decide +kernel

private theorem box17503_8_gram680_run : box17503_8_gram679_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_8_gram680_run0 :=
  box17503_8_gram680_run0_eq

private def box17503_8_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram680_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram680_left : Option (Grid 11) := box17503_8_gram680_leftRows.map Grid.ofRows
private theorem box17503_8_gram680_left_eq : splitChild? row17503Orientation.signs box17503_8_gram680_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram680_left := by decide +kernel

private def box17503_8_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram680_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram680_right : Option (Grid 11) := box17503_8_gram680_rightRows.map Grid.ofRows
private theorem box17503_8_gram680_right_eq : splitChild? row17503Orientation.signs box17503_8_gram680_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram680_right := by decide +kernel

private def box17503_8_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram680_left.bind (run row17503Orientation.signs 4 0x90319381a25151a8))).map Grid.toRows)
private def box17503_8_gram681_run0 : Option (Grid 11) := box17503_8_gram681_run0Rows.map Grid.ofRows
private theorem box17503_8_gram681_run0_eq : (box17503_8_gram680_left.bind (run row17503Orientation.signs 4 0x90319381a25151a8)) = box17503_8_gram681_run0 := by decide +kernel

private theorem box17503_8_gram681_run : box17503_8_gram680_left.bind (run row17503Orientation.signs 4 0x90319381a25151a8) = box17503_8_gram681_run0 :=
  box17503_8_gram681_run0_eq

private def box17503_8_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram681_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram681_left : Option (Grid 11) := box17503_8_gram681_leftRows.map Grid.ofRows
private theorem box17503_8_gram681_left_eq : splitChild? row17503Orientation.signs box17503_8_gram681_run0 0 0 1 8 (136899671002453) false = box17503_8_gram681_left := by decide +kernel

private def box17503_8_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram681_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram681_right : Option (Grid 11) := box17503_8_gram681_rightRows.map Grid.ofRows
private theorem box17503_8_gram681_right_eq : splitChild? row17503Orientation.signs box17503_8_gram681_run0 0 0 1 8 (136899671002453) true = box17503_8_gram681_right := by decide +kernel

private def box17503_8_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram681_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943954354a19381438182a053a850a8918484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram682_run0 : Option (Grid 11) := box17503_8_gram682_run0Rows.map Grid.ofRows
private theorem box17503_8_gram682_run0_eq : (box17503_8_gram681_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943954354a19381438182a053a850a8918484a140a1a981a381a0818031)) = box17503_8_gram682_run0 := by decide +kernel

private def box17503_8_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram682_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943954354a19381438182a053a8))).map Grid.toRows)
private def box17503_8_gram682_run8 : Option (Grid 11) := box17503_8_gram682_run8Rows.map Grid.ofRows
private theorem box17503_8_gram682_run8_eq : (box17503_8_gram682_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a943954354a19381438182a053a8)) = box17503_8_gram682_run8 := by decide +kernel

private def box17503_8_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram682_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0))).map Grid.toRows)
private def box17503_8_gram682_run16 : Option (Grid 11) := box17503_8_gram682_run16Rows.map Grid.ofRows
private theorem box17503_8_gram682_run16_eq : (box17503_8_gram682_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0)) = box17503_8_gram682_run16 := by decide +kernel

private theorem box17503_8_gram682_run : box17503_8_gram681_left.bind (run row17503Orientation.signs 21 0x809490a2905292a121a0a285a943954354a19381438182a053a850a8918484a140a1a981a381a0818031) = box17503_8_gram682_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a121a0a285a943954354a19381438182a053a850a8918484a140a1a981a381a0818031 box17503_8_gram682_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a121a0a285a943954354a19381438182a053a8 box17503_8_gram682_run8_eq (box17503_8_gram682_run16_eq))

def box17503_8_gram682 : Tree 11 := .close 21 0x809490a2905292a121a0a285a943954354a19381438182a053a850a8918484a140a1a981a381a0818031
private theorem box17503_8_gram682_checked : box17503_8_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram681_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram682_run (by decide +kernel)

private def box17503_8_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram681_right.bind (run row17503Orientation.signs 8 0x809490a240a1a941a9809180409890a2a092905292a1a94121a09180a285905292a182a021a0a285a943954354a193814381908182a053a891a884a190a150a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram683_run0 : Option (Grid 11) := box17503_8_gram683_run0Rows.map Grid.ofRows
private theorem box17503_8_gram683_run0_eq : (box17503_8_gram681_right.bind (run row17503Orientation.signs 8 0x809490a240a1a941a9809180409890a2a092905292a1a94121a09180a285905292a182a021a0a285a943954354a193814381908182a053a891a884a190a150a1a981a381a0818031)) = box17503_8_gram683_run0 := by decide +kernel

private def box17503_8_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram683_run0.bind (run row17503Orientation.signs 8 0x809490a240a1a941a9809180409890a2a092905292a1a94121a09180a285905292a182a021a0a285a943954354a193814381908182a053a8))).map Grid.toRows)
private def box17503_8_gram683_run8 : Option (Grid 11) := box17503_8_gram683_run8Rows.map Grid.ofRows
private theorem box17503_8_gram683_run8_eq : (box17503_8_gram683_run0.bind (run row17503Orientation.signs 8 0x809490a240a1a941a9809180409890a2a092905292a1a94121a09180a285905292a182a021a0a285a943954354a193814381908182a053a8)) = box17503_8_gram683_run8 := by decide +kernel

private def box17503_8_gram683_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram683_run8.bind (run row17503Orientation.signs 8 0x809490a240a1a941a9809180409890a2a092905292a1a94121a09180a285905292a182a021a0a285))).map Grid.toRows)
private def box17503_8_gram683_run16 : Option (Grid 11) := box17503_8_gram683_run16Rows.map Grid.ofRows
private theorem box17503_8_gram683_run16_eq : (box17503_8_gram683_run8.bind (run row17503Orientation.signs 8 0x809490a240a1a941a9809180409890a2a092905292a1a94121a09180a285905292a182a021a0a285)) = box17503_8_gram683_run16 := by decide +kernel

private def box17503_8_gram683_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram683_run16.bind (run row17503Orientation.signs 8 0x809490a240a1a941a9809180409890a2a092905292a1a941))).map Grid.toRows)
private def box17503_8_gram683_run24 : Option (Grid 11) := box17503_8_gram683_run24Rows.map Grid.ofRows
private theorem box17503_8_gram683_run24_eq : (box17503_8_gram683_run16.bind (run row17503Orientation.signs 8 0x809490a240a1a941a9809180409890a2a092905292a1a941)) = box17503_8_gram683_run24 := by decide +kernel

private def box17503_8_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram683_run24.bind (run row17503Orientation.signs 4 0x809490a240a1a941))).map Grid.toRows)
private def box17503_8_gram683_run32 : Option (Grid 11) := box17503_8_gram683_run32Rows.map Grid.ofRows
private theorem box17503_8_gram683_run32_eq : (box17503_8_gram683_run24.bind (run row17503Orientation.signs 4 0x809490a240a1a941)) = box17503_8_gram683_run32 := by decide +kernel

private theorem box17503_8_gram683_run : box17503_8_gram681_right.bind (run row17503Orientation.signs 36 0x809490a240a1a941a9809180409890a2a092905292a1a94121a09180a285905292a182a021a0a285a943954354a193814381908182a053a891a884a190a150a1a981a381a0818031) = box17503_8_gram683_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x809490a240a1a941a9809180409890a2a092905292a1a94121a09180a285905292a182a021a0a285a943954354a193814381908182a053a891a884a190a150a1a981a381a0818031 box17503_8_gram683_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x809490a240a1a941a9809180409890a2a092905292a1a94121a09180a285905292a182a021a0a285a943954354a193814381908182a053a8 box17503_8_gram683_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a240a1a941a9809180409890a2a092905292a1a94121a09180a285905292a182a021a0a285 box17503_8_gram683_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a240a1a941a9809180409890a2a092905292a1a941 box17503_8_gram683_run24_eq (box17503_8_gram683_run32_eq))))

def box17503_8_gram683 : Tree 11 := .close 36 0x809490a240a1a941a9809180409890a2a092905292a1a94121a09180a285905292a182a021a0a285a943954354a193814381908182a053a891a884a190a150a1a981a381a0818031
private theorem box17503_8_gram683_checked : box17503_8_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram681_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram683_run (by decide +kernel)

def box17503_8_gram681 : Tree 11 := .split 4 0x90319381a25151a8 1 8 (136899671002453) box17503_8_gram682 box17503_8_gram683
private theorem box17503_8_gram681_checked : box17503_8_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram680_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram681_run box17503_8_gram681_left_eq box17503_8_gram681_right_eq box17503_8_gram682_checked box17503_8_gram683_checked

private def box17503_8_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram680_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a884a1a081))).map Grid.toRows)
private def box17503_8_gram684_run0 : Option (Grid 11) := box17503_8_gram684_run0Rows.map Grid.ofRows
private theorem box17503_8_gram684_run0_eq : (box17503_8_gram680_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a884a1a081)) = box17503_8_gram684_run0 := by decide +kernel

private def box17503_8_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram684_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285903182a0))).map Grid.toRows)
private def box17503_8_gram684_run8 : Option (Grid 11) := box17503_8_gram684_run8Rows.map Grid.ofRows
private theorem box17503_8_gram684_run8_eq : (box17503_8_gram684_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285903182a0)) = box17503_8_gram684_run8 := by decide +kernel

private theorem box17503_8_gram684_run : box17503_8_gram680_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a884a1a081) = box17503_8_gram684_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a884a1a081 box17503_8_gram684_run0_eq (box17503_8_gram684_run8_eq)

private def box17503_8_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram684_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram684_left : Option (Grid 11) := box17503_8_gram684_leftRows.map Grid.ofRows
private theorem box17503_8_gram684_left_eq : splitChild? row17503Orientation.signs box17503_8_gram684_run8 0 0 1 8 (136899671002453) false = box17503_8_gram684_left := by decide +kernel

private def box17503_8_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram684_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram684_right : Option (Grid 11) := box17503_8_gram684_rightRows.map Grid.ofRows
private theorem box17503_8_gram684_right_eq : splitChild? row17503Orientation.signs box17503_8_gram684_run8 0 0 1 8 (136899671002453) true = box17503_8_gram684_right := by decide +kernel

private def box17503_8_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram684_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a14381a081))).map Grid.toRows)
private def box17503_8_gram685_run0 : Option (Grid 11) := box17503_8_gram685_run0Rows.map Grid.ofRows
private theorem box17503_8_gram685_run0_eq : (box17503_8_gram684_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a14381a081)) = box17503_8_gram685_run0 := by decide +kernel

private def box17503_8_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram685_run0.bind (run row17503Orientation.signs 5 0x809490a2905292a1a981))).map Grid.toRows)
private def box17503_8_gram685_run8 : Option (Grid 11) := box17503_8_gram685_run8Rows.map Grid.ofRows
private theorem box17503_8_gram685_run8_eq : (box17503_8_gram685_run0.bind (run row17503Orientation.signs 5 0x809490a2905292a1a981)) = box17503_8_gram685_run8 := by decide +kernel

private theorem box17503_8_gram685_run : box17503_8_gram684_left.bind (run row17503Orientation.signs 13 0x809490a2905292a1a981408121a050a89184954384a14381a081) = box17503_8_gram685_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a981408121a050a89184954384a14381a081 box17503_8_gram685_run0_eq (box17503_8_gram685_run8_eq)

def box17503_8_gram685 : Tree 11 := .close 13 0x809490a2905292a1a981408121a050a89184954384a14381a081
private theorem box17503_8_gram685_checked : box17503_8_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram684_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram685_run (by decide +kernel)

private def box17503_8_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram684_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a091a850a89184a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram686_run0 : Option (Grid 11) := box17503_8_gram686_run0Rows.map Grid.ofRows
private theorem box17503_8_gram686_run0_eq : (box17503_8_gram684_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a091a850a89184a943954384a1a981a38193814381a0818031)) = box17503_8_gram686_run0 := by decide +kernel

private def box17503_8_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram686_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a091a850a89184a943))).map Grid.toRows)
private def box17503_8_gram686_run8 : Option (Grid 11) := box17503_8_gram686_run8Rows.map Grid.ofRows
private theorem box17503_8_gram686_run8_eq : (box17503_8_gram686_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a091a850a89184a943)) = box17503_8_gram686_run8 := by decide +kernel

private def box17503_8_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram686_run8.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_8_gram686_run16 : Option (Grid 11) := box17503_8_gram686_run16Rows.map Grid.ofRows
private theorem box17503_8_gram686_run16_eq : (box17503_8_gram686_run8.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_8_gram686_run16 := by decide +kernel

private theorem box17503_8_gram686_run : box17503_8_gram684_right.bind (run row17503Orientation.signs 18 0x809490a2905292a1408121a091a850a89184a943954384a1a981a38193814381a0818031) = box17503_8_gram686_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a1408121a091a850a89184a943954384a1a981a38193814381a0818031 box17503_8_gram686_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a1408121a091a850a89184a943 box17503_8_gram686_run8_eq (box17503_8_gram686_run16_eq))

def box17503_8_gram686 : Tree 11 := .close 18 0x809490a2905292a1408121a091a850a89184a943954384a1a981a38193814381a0818031
private theorem box17503_8_gram686_checked : box17503_8_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram684_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram686_run (by decide +kernel)

def box17503_8_gram684 : Tree 11 := .split 15 0xa28582a0a28582a0a285903182a054a19381a25153a891a851a884a1a081 1 8 (136899671002453) box17503_8_gram685 box17503_8_gram686
private theorem box17503_8_gram684_checked : box17503_8_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram680_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram684_run box17503_8_gram684_left_eq box17503_8_gram684_right_eq box17503_8_gram685_checked box17503_8_gram686_checked

def box17503_8_gram680 : Tree 11 := .split 3 0xa041408184a1 8 10 (-109726581454584) box17503_8_gram681 box17503_8_gram684
private theorem box17503_8_gram680_checked : box17503_8_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram679_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram680_run box17503_8_gram680_left_eq box17503_8_gram680_right_eq box17503_8_gram681_checked box17503_8_gram684_checked

private def box17503_8_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram679_right.bind (run row17503Orientation.signs 5 0x938191a451a440a1a081))).map Grid.toRows)
private def box17503_8_gram687_run0 : Option (Grid 11) := box17503_8_gram687_run0Rows.map Grid.ofRows
private theorem box17503_8_gram687_run0_eq : (box17503_8_gram679_right.bind (run row17503Orientation.signs 5 0x938191a451a440a1a081)) = box17503_8_gram687_run0 := by decide +kernel

private theorem box17503_8_gram687_run : box17503_8_gram679_right.bind (run row17503Orientation.signs 5 0x938191a451a440a1a081) = box17503_8_gram687_run0 :=
  box17503_8_gram687_run0_eq

private def box17503_8_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram687_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram687_left : Option (Grid 11) := box17503_8_gram687_leftRows.map Grid.ofRows
private theorem box17503_8_gram687_left_eq : splitChild? row17503Orientation.signs box17503_8_gram687_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram687_left := by decide +kernel

private def box17503_8_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram687_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram687_right : Option (Grid 11) := box17503_8_gram687_rightRows.map Grid.ofRows
private theorem box17503_8_gram687_right_eq : splitChild? row17503Orientation.signs box17503_8_gram687_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram687_right := by decide +kernel

private def box17503_8_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram687_left.bind (run row17503Orientation.signs 8 0x504354a14381903153a891a851a8a28584a1a381))).map Grid.toRows)
private def box17503_8_gram688_run0 : Option (Grid 11) := box17503_8_gram688_run0Rows.map Grid.ofRows
private theorem box17503_8_gram688_run0_eq : (box17503_8_gram687_left.bind (run row17503Orientation.signs 8 0x504354a14381903153a891a851a8a28584a1a381)) = box17503_8_gram688_run0 := by decide +kernel

private def box17503_8_gram688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram688_run0.bind (run row17503Orientation.signs 2 0x504354a1))).map Grid.toRows)
private def box17503_8_gram688_run8 : Option (Grid 11) := box17503_8_gram688_run8Rows.map Grid.ofRows
private theorem box17503_8_gram688_run8_eq : (box17503_8_gram688_run0.bind (run row17503Orientation.signs 2 0x504354a1)) = box17503_8_gram688_run8 := by decide +kernel

private theorem box17503_8_gram688_run : box17503_8_gram687_left.bind (run row17503Orientation.signs 10 0x504354a14381903153a891a851a8a28584a1a381) = box17503_8_gram688_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x504354a14381903153a891a851a8a28584a1a381 box17503_8_gram688_run0_eq (box17503_8_gram688_run8_eq)

private def box17503_8_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram688_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram688_left : Option (Grid 11) := box17503_8_gram688_leftRows.map Grid.ofRows
private theorem box17503_8_gram688_left_eq : splitChild? row17503Orientation.signs box17503_8_gram688_run8 0 0 1 8 (136899671002453) false = box17503_8_gram688_left := by decide +kernel

private def box17503_8_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram688_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram688_right : Option (Grid 11) := box17503_8_gram688_rightRows.map Grid.ofRows
private theorem box17503_8_gram688_right_eq : splitChild? row17503Orientation.signs box17503_8_gram688_run8 0 0 1 8 (136899671002453) true = box17503_8_gram688_right := by decide +kernel

private def box17503_8_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram688_left.bind (run row17503Orientation.signs 8 0xa920a21021a990a2a092905292a1a9419180213032a9a285905292a182a021a0a285a9439543438182a050a884a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_8_gram689_run0 : Option (Grid 11) := box17503_8_gram689_run0Rows.map Grid.ofRows
private theorem box17503_8_gram689_run0_eq : (box17503_8_gram688_left.bind (run row17503Orientation.signs 8 0xa920a21021a990a2a092905292a1a9419180213032a9a285905292a182a021a0a285a9439543438182a050a884a1a981a3819381a08190818031)) = box17503_8_gram689_run0 := by decide +kernel

private def box17503_8_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram689_run0.bind (run row17503Orientation.signs 8 0xa920a21021a990a2a092905292a1a9419180213032a9a285905292a182a021a0a285a9439543438182a0))).map Grid.toRows)
private def box17503_8_gram689_run8 : Option (Grid 11) := box17503_8_gram689_run8Rows.map Grid.ofRows
private theorem box17503_8_gram689_run8_eq : (box17503_8_gram689_run0.bind (run row17503Orientation.signs 8 0xa920a21021a990a2a092905292a1a9419180213032a9a285905292a182a021a0a285a9439543438182a0)) = box17503_8_gram689_run8 := by decide +kernel

private def box17503_8_gram689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram689_run8.bind (run row17503Orientation.signs 8 0xa920a21021a990a2a092905292a1a9419180213032a9a2859052))).map Grid.toRows)
private def box17503_8_gram689_run16 : Option (Grid 11) := box17503_8_gram689_run16Rows.map Grid.ofRows
private theorem box17503_8_gram689_run16_eq : (box17503_8_gram689_run8.bind (run row17503Orientation.signs 8 0xa920a21021a990a2a092905292a1a9419180213032a9a2859052)) = box17503_8_gram689_run16 := by decide +kernel

private def box17503_8_gram689_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram689_run16.bind (run row17503Orientation.signs 5 0xa920a21021a990a2a092))).map Grid.toRows)
private def box17503_8_gram689_run24 : Option (Grid 11) := box17503_8_gram689_run24Rows.map Grid.ofRows
private theorem box17503_8_gram689_run24_eq : (box17503_8_gram689_run16.bind (run row17503Orientation.signs 5 0xa920a21021a990a2a092)) = box17503_8_gram689_run24 := by decide +kernel

private theorem box17503_8_gram689_run : box17503_8_gram688_left.bind (run row17503Orientation.signs 29 0xa920a21021a990a2a092905292a1a9419180213032a9a285905292a182a021a0a285a9439543438182a050a884a1a981a3819381a08190818031) = box17503_8_gram689_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa920a21021a990a2a092905292a1a9419180213032a9a285905292a182a021a0a285a9439543438182a050a884a1a981a3819381a08190818031 box17503_8_gram689_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa920a21021a990a2a092905292a1a9419180213032a9a285905292a182a021a0a285a9439543438182a0 box17503_8_gram689_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa920a21021a990a2a092905292a1a9419180213032a9a2859052 box17503_8_gram689_run16_eq (box17503_8_gram689_run24_eq)))

def box17503_8_gram689 : Tree 11 := .close 29 0xa920a21021a990a2a092905292a1a9419180213032a9a285905292a182a021a0a285a9439543438182a050a884a1a981a3819381a08190818031
private theorem box17503_8_gram689_checked : box17503_8_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram688_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram689_run (by decide +kernel)

private def box17503_8_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram688_right.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a195a8519864a7954397a174a154a19381438190817451a941703175a853a891a851a850a8718387a184a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram690_run0 : Option (Grid 11) := box17503_8_gram690_run0Rows.map Grid.ofRows
private theorem box17503_8_gram690_run0_eq : (box17503_8_gram688_right.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a195a8519864a7954397a174a154a19381438190817451a941703175a853a891a851a850a8718387a184a1a381a0818031)) = box17503_8_gram690_run0 := by decide +kernel

private def box17503_8_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram690_run0.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a195a8519864a7954397a174a154a19381438190817451a941703175a853a891a8))).map Grid.toRows)
private def box17503_8_gram690_run8 : Option (Grid 11) := box17503_8_gram690_run8Rows.map Grid.ofRows
private theorem box17503_8_gram690_run8_eq : (box17503_8_gram690_run0.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a195a8519864a7954397a174a154a19381438190817451a941703175a853a891a8)) = box17503_8_gram690_run8 := by decide +kernel

private def box17503_8_gram690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram690_run8.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a195a8519864a7954397a174a154a19381))).map Grid.toRows)
private def box17503_8_gram690_run16 : Option (Grid 11) := box17503_8_gram690_run16Rows.map Grid.ofRows
private theorem box17503_8_gram690_run16_eq : (box17503_8_gram690_run8.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a195a8519864a7954397a174a154a19381)) = box17503_8_gram690_run16 := by decide +kernel

private def box17503_8_gram690_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram690_run16.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a1))).map Grid.toRows)
private def box17503_8_gram690_run24 : Option (Grid 11) := box17503_8_gram690_run24Rows.map Grid.ofRows
private theorem box17503_8_gram690_run24_eq : (box17503_8_gram690_run16.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a1)) = box17503_8_gram690_run24 := by decide +kernel

private def box17503_8_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram690_run24.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052))).map Grid.toRows)
private def box17503_8_gram690_run32 : Option (Grid 11) := box17503_8_gram690_run32Rows.map Grid.ofRows
private theorem box17503_8_gram690_run32_eq : (box17503_8_gram690_run24.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052)) = box17503_8_gram690_run32 := by decide +kernel

private def box17503_8_gram690_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram690_run32.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a251725121306120321032a921a995a851987296))).map Grid.toRows)
private def box17503_8_gram690_run40 : Option (Grid 11) := box17503_8_gram690_run40Rows.map Grid.ofRows
private theorem box17503_8_gram690_run40_eq : (box17503_8_gram690_run32.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a251725121306120321032a921a995a851987296)) = box17503_8_gram690_run40 := by decide +kernel

private def box17503_8_gram690_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram690_run40.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a2517251))).map Grid.toRows)
private def box17503_8_gram690_run48 : Option (Grid 11) := box17503_8_gram690_run48Rows.map Grid.ofRows
private theorem box17503_8_gram690_run48_eq : (box17503_8_gram690_run40.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a193816571a2517251)) = box17503_8_gram690_run48 := by decide +kernel

private def box17503_8_gram690_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram690_run48.bind (run row17503Orientation.signs 3 0x907670936092))).map Grid.toRows)
private def box17503_8_gram690_run56 : Option (Grid 11) := box17503_8_gram690_run56Rows.map Grid.ofRows
private theorem box17503_8_gram690_run56_eq : (box17503_8_gram690_run48.bind (run row17503Orientation.signs 3 0x907670936092)) = box17503_8_gram690_run56 := by decide +kernel

private theorem box17503_8_gram690_run : box17503_8_gram688_right.bind (run row17503Orientation.signs 59 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a195a8519864a7954397a174a154a19381438190817451a941703175a853a891a851a850a8718387a184a1a381a0818031) = box17503_8_gram690_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a195a8519864a7954397a174a154a19381438190817451a941703175a853a891a851a850a8718387a184a1a381a0818031 box17503_8_gram690_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a195a8519864a7954397a174a154a19381438190817451a941703175a853a891a8 box17503_8_gram690_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a195a8519864a7954397a174a154a19381 box17503_8_gram690_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a1 box17503_8_gram690_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052 box17503_8_gram690_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x90767093609297629052605292a193816571a251725121306120321032a921a995a851987296 box17503_8_gram690_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x90767093609297629052605292a193816571a2517251 box17503_8_gram690_run48_eq (box17503_8_gram690_run56_eq)))))))

def box17503_8_gram690 : Tree 11 := .close 59 0x90767093609297629052605292a193816571a251725121306120321032a921a995a8519872969276a2517251a9419180215050989052927692a1a251725121505198619475a195a8519864a7954397a174a154a19381438190817451a941703175a853a891a851a850a8718387a184a1a381a0818031
private theorem box17503_8_gram690_checked : box17503_8_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram688_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram690_run (by decide +kernel)

def box17503_8_gram688 : Tree 11 := .split 10 0x504354a14381903153a891a851a8a28584a1a381 1 8 (136899671002453) box17503_8_gram689 box17503_8_gram690
private theorem box17503_8_gram688_checked : box17503_8_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram687_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram688_run box17503_8_gram688_left_eq box17503_8_gram688_right_eq box17503_8_gram689_checked box17503_8_gram690_checked

private def box17503_8_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram687_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_8_gram691_run0 : Option (Grid 11) := box17503_8_gram691_run0Rows.map Grid.ofRows
private theorem box17503_8_gram691_run0_eq : (box17503_8_gram687_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_8_gram691_run0 := by decide +kernel

private theorem box17503_8_gram691_run : box17503_8_gram687_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_8_gram691_run0 :=
  box17503_8_gram691_run0_eq

private def box17503_8_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram691_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram691_left : Option (Grid 11) := box17503_8_gram691_leftRows.map Grid.ofRows
private theorem box17503_8_gram691_left_eq : splitChild? row17503Orientation.signs box17503_8_gram691_run0 0 0 1 8 (136899671002453) false = box17503_8_gram691_left := by decide +kernel

private def box17503_8_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram691_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram691_right : Option (Grid 11) := box17503_8_gram691_rightRows.map Grid.ofRows
private theorem box17503_8_gram691_right_eq : splitChild? row17503Orientation.signs box17503_8_gram691_run0 0 0 1 8 (136899671002453) true = box17503_8_gram691_right := by decide +kernel

private def box17503_8_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram691_left.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a182a021a0a285a943954354a1438182a053a850a884a1a981a381a08190818031))).map Grid.toRows)
private def box17503_8_gram692_run0 : Option (Grid 11) := box17503_8_gram692_run0Rows.map Grid.ofRows
private theorem box17503_8_gram692_run0_eq : (box17503_8_gram691_left.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a182a021a0a285a943954354a1438182a053a850a884a1a981a381a08190818031)) = box17503_8_gram692_run0 := by decide +kernel

private def box17503_8_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram692_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a182a021a0a285a943954354a1438182a0))).map Grid.toRows)
private def box17503_8_gram692_run8 : Option (Grid 11) := box17503_8_gram692_run8Rows.map Grid.ofRows
private theorem box17503_8_gram692_run8_eq : (box17503_8_gram692_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a182a021a0a285a943954354a1438182a0)) = box17503_8_gram692_run8 := by decide +kernel

private def box17503_8_gram692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram692_run8.bind (run row17503Orientation.signs 6 0xa9419180a920a285905292a1))).map Grid.toRows)
private def box17503_8_gram692_run16 : Option (Grid 11) := box17503_8_gram692_run16Rows.map Grid.ofRows
private theorem box17503_8_gram692_run16_eq : (box17503_8_gram692_run8.bind (run row17503Orientation.signs 6 0xa9419180a920a285905292a1)) = box17503_8_gram692_run16 := by decide +kernel

private theorem box17503_8_gram692_run : box17503_8_gram691_left.bind (run row17503Orientation.signs 22 0xa9419180a920a285905292a182a021a0a285a943954354a1438182a053a850a884a1a981a381a08190818031) = box17503_8_gram692_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa9419180a920a285905292a182a021a0a285a943954354a1438182a053a850a884a1a981a381a08190818031 box17503_8_gram692_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa9419180a920a285905292a182a021a0a285a943954354a1438182a0 box17503_8_gram692_run8_eq (box17503_8_gram692_run16_eq))

def box17503_8_gram692 : Tree 11 := .close 22 0xa9419180a920a285905292a182a021a0a285a943954354a1438182a053a850a884a1a981a381a08190818031
private theorem box17503_8_gram692_checked : box17503_8_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram691_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram692_run (by decide +kernel)

private def box17503_8_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram691_right.bind (run row17503Orientation.signs 8 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a891a850a884a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram693_run0 : Option (Grid 11) := box17503_8_gram693_run0Rows.map Grid.ofRows
private theorem box17503_8_gram693_run0_eq : (box17503_8_gram691_right.bind (run row17503Orientation.signs 8 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a891a850a884a140a1a981a381a0818031)) = box17503_8_gram693_run0 := by decide +kernel

private def box17503_8_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram693_run0.bind (run row17503Orientation.signs 8 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a8))).map Grid.toRows)
private def box17503_8_gram693_run8 : Option (Grid 11) := box17503_8_gram693_run8Rows.map Grid.ofRows
private theorem box17503_8_gram693_run8_eq : (box17503_8_gram693_run0.bind (run row17503Orientation.signs 8 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a8)) = box17503_8_gram693_run8 := by decide +kernel

private def box17503_8_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram693_run8.bind (run row17503Orientation.signs 8 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a09180a285905292a182a021a095a8a285))).map Grid.toRows)
private def box17503_8_gram693_run16 : Option (Grid 11) := box17503_8_gram693_run16Rows.map Grid.ofRows
private theorem box17503_8_gram693_run16_eq : (box17503_8_gram693_run8.bind (run row17503Orientation.signs 8 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a09180a285905292a182a021a095a8a285)) = box17503_8_gram693_run16 := by decide +kernel

private def box17503_8_gram693_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram693_run16.bind (run row17503Orientation.signs 8 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a0))).map Grid.toRows)
private def box17503_8_gram693_run24 : Option (Grid 11) := box17503_8_gram693_run24Rows.map Grid.ofRows
private theorem box17503_8_gram693_run24_eq : (box17503_8_gram693_run16.bind (run row17503Orientation.signs 8 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a0)) = box17503_8_gram693_run24 := by decide +kernel

private def box17503_8_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram693_run24.bind (run row17503Orientation.signs 8 0x806464538692659260929052605292a1823121303210))).map Grid.toRows)
private def box17503_8_gram693_run32 : Option (Grid 11) := box17503_8_gram693_run32Rows.map Grid.ofRows
private theorem box17503_8_gram693_run32_eq : (box17503_8_gram693_run24.bind (run row17503Orientation.signs 8 0x806464538692659260929052605292a1823121303210)) = box17503_8_gram693_run32 := by decide +kernel

private def box17503_8_gram693_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram693_run32.bind (run row17503Orientation.signs 3 0x806464538692))).map Grid.toRows)
private def box17503_8_gram693_run40 : Option (Grid 11) := box17503_8_gram693_run40Rows.map Grid.ofRows
private theorem box17503_8_gram693_run40_eq : (box17503_8_gram693_run32.bind (run row17503Orientation.signs 3 0x806464538692)) = box17503_8_gram693_run40 := by decide +kernel

private theorem box17503_8_gram693_run : box17503_8_gram691_right.bind (run row17503Orientation.signs 43 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a891a850a884a140a1a981a381a0818031) = box17503_8_gram693_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a891a850a884a140a1a981a381a0818031 box17503_8_gram693_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a8 box17503_8_gram693_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a09180a285905292a182a021a095a8a285 box17503_8_gram693_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a0 box17503_8_gram693_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x806464538692659260929052605292a1823121303210 box17503_8_gram693_run32_eq (box17503_8_gram693_run40_eq)))))

def box17503_8_gram693 : Tree 11 := .close 43 0x806464538692659260929052605292a182312130321032a921a9659292a193819081a94121a09180a285905292a182a021a095a8a285a943954354a193814381908182a053a891a850a884a140a1a981a381a0818031
private theorem box17503_8_gram693_checked : box17503_8_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram691_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram693_run (by decide +kernel)

def box17503_8_gram691 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (136899671002453) box17503_8_gram692 box17503_8_gram693
private theorem box17503_8_gram691_checked : box17503_8_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram687_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram691_run box17503_8_gram691_left_eq box17503_8_gram691_right_eq box17503_8_gram692_checked box17503_8_gram693_checked

def box17503_8_gram687 : Tree 11 := .split 5 0x938191a451a440a1a081 8 10 (-109726581454584) box17503_8_gram688 box17503_8_gram691
private theorem box17503_8_gram687_checked : box17503_8_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram679_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram687_run box17503_8_gram687_left_eq box17503_8_gram687_right_eq box17503_8_gram688_checked box17503_8_gram691_checked

def box17503_8_gram679 : Tree 11 := .split 1 0x8031 1 10 (134972278045933) box17503_8_gram680 box17503_8_gram687
private theorem box17503_8_gram679_checked : box17503_8_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram671_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram679_run box17503_8_gram679_left_eq box17503_8_gram679_right_eq box17503_8_gram680_checked box17503_8_gram687_checked

def box17503_8_gram671 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram672 box17503_8_gram679
theorem box17503_8_gram671_checked : box17503_8_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram641_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram671_run box17503_8_gram671_left_eq box17503_8_gram671_right_eq box17503_8_gram672_checked box17503_8_gram679_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

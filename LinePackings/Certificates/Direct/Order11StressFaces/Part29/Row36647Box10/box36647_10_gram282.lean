module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram281_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
private def box36647_10_gram282_run0 : Option (Grid 11) := box36647_10_gram282_run0Rows.map Grid.ofRows
private theorem box36647_10_gram282_run0_eq : (box36647_10_gram281_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_10_gram282_run0 := by decide +kernel

private theorem box36647_10_gram282_run : box36647_10_gram281_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_10_gram282_run0 :=
  box36647_10_gram282_run0_eq

private def box36647_10_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram282_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram282_left : Option (Grid 11) := box36647_10_gram282_leftRows.map Grid.ofRows
private theorem box36647_10_gram282_left_eq : splitChild? row36647Orientation.signs box36647_10_gram282_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram282_left := by decide +kernel

private def box36647_10_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram282_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram282_right : Option (Grid 11) := box36647_10_gram282_rightRows.map Grid.ofRows
private theorem box36647_10_gram282_right_eq : splitChild? row36647Orientation.signs box36647_10_gram282_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram282_right := by decide +kernel

private def box36647_10_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram282_left.bind (run row36647Orientation.signs 3 0x82a686949864))).map Grid.toRows)
private def box36647_10_gram283_run0 : Option (Grid 11) := box36647_10_gram283_run0Rows.map Grid.ofRows
private theorem box36647_10_gram283_run0_eq : (box36647_10_gram282_left.bind (run row36647Orientation.signs 3 0x82a686949864)) = box36647_10_gram283_run0 := by decide +kernel

private theorem box36647_10_gram283_run : box36647_10_gram282_left.bind (run row36647Orientation.signs 3 0x82a686949864) = box36647_10_gram283_run0 :=
  box36647_10_gram283_run0_eq

private def box36647_10_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram283_run0 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram283_left : Option (Grid 11) := box36647_10_gram283_leftRows.map Grid.ofRows
private theorem box36647_10_gram283_left_eq : splitChild? row36647Orientation.signs box36647_10_gram283_run0 0 0 4 5 (11066392646450) false = box36647_10_gram283_left := by decide +kernel

private def box36647_10_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram283_run0 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram283_right : Option (Grid 11) := box36647_10_gram283_rightRows.map Grid.ofRows
private theorem box36647_10_gram283_right_eq : splitChild? row36647Orientation.signs box36647_10_gram283_run0 0 0 4 5 (11066392646450) true = box36647_10_gram283_right := by decide +kernel

private def box36647_10_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram283_left.bind (run row36647Orientation.signs 8 0x9041405142a69154815450626052a4515041))).map Grid.toRows)
private def box36647_10_gram284_run0 : Option (Grid 11) := box36647_10_gram284_run0Rows.map Grid.ofRows
private theorem box36647_10_gram284_run0_eq : (box36647_10_gram283_left.bind (run row36647Orientation.signs 8 0x9041405142a69154815450626052a4515041)) = box36647_10_gram284_run0 := by decide +kernel

private def box36647_10_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram284_run0.bind (run row36647Orientation.signs 1 0x9041))).map Grid.toRows)
private def box36647_10_gram284_run8 : Option (Grid 11) := box36647_10_gram284_run8Rows.map Grid.ofRows
private theorem box36647_10_gram284_run8_eq : (box36647_10_gram284_run0.bind (run row36647Orientation.signs 1 0x9041)) = box36647_10_gram284_run8 := by decide +kernel

private theorem box36647_10_gram284_run : box36647_10_gram283_left.bind (run row36647Orientation.signs 9 0x9041405142a69154815450626052a4515041) = box36647_10_gram284_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x9041405142a69154815450626052a4515041 box36647_10_gram284_run0_eq (box36647_10_gram284_run8_eq)

private def box36647_10_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram284_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram284_left : Option (Grid 11) := box36647_10_gram284_leftRows.map Grid.ofRows
private theorem box36647_10_gram284_left_eq : splitChild? row36647Orientation.signs box36647_10_gram284_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram284_left := by decide +kernel

private def box36647_10_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram284_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram284_right : Option (Grid 11) := box36647_10_gram284_rightRows.map Grid.ofRows
private theorem box36647_10_gram284_right_eq : splitChild? row36647Orientation.signs box36647_10_gram284_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram284_right := by decide +kernel

private def box36647_10_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram284_left.bind (run row36647Orientation.signs 8 0x85a6867282a9a964985485a6a465869461949564))).map Grid.toRows)
private def box36647_10_gram285_run0 : Option (Grid 11) := box36647_10_gram285_run0Rows.map Grid.ofRows
private theorem box36647_10_gram285_run0_eq : (box36647_10_gram284_left.bind (run row36647Orientation.signs 8 0x85a6867282a9a964985485a6a465869461949564)) = box36647_10_gram285_run0 := by decide +kernel

private def box36647_10_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram285_run0.bind (run row36647Orientation.signs 2 0x85a68672))).map Grid.toRows)
private def box36647_10_gram285_run8 : Option (Grid 11) := box36647_10_gram285_run8Rows.map Grid.ofRows
private theorem box36647_10_gram285_run8_eq : (box36647_10_gram285_run0.bind (run row36647Orientation.signs 2 0x85a68672)) = box36647_10_gram285_run8 := by decide +kernel

private theorem box36647_10_gram285_run : box36647_10_gram284_left.bind (run row36647Orientation.signs 10 0x85a6867282a9a964985485a6a465869461949564) = box36647_10_gram285_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6867282a9a964985485a6a465869461949564 box36647_10_gram285_run0_eq (box36647_10_gram285_run8_eq)

private def box36647_10_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram285_run8 0 0 5 6 (161370278254329) false).map Grid.toRows)
private def box36647_10_gram285_left : Option (Grid 11) := box36647_10_gram285_leftRows.map Grid.ofRows
private theorem box36647_10_gram285_left_eq : splitChild? row36647Orientation.signs box36647_10_gram285_run8 0 0 5 6 (161370278254329) false = box36647_10_gram285_left := by decide +kernel

private def box36647_10_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram285_run8 0 0 5 6 (161370278254329) true).map Grid.toRows)
private def box36647_10_gram285_right : Option (Grid 11) := box36647_10_gram285_rightRows.map Grid.ofRows
private theorem box36647_10_gram285_right_eq : splitChild? row36647Orientation.signs box36647_10_gram285_run8 0 0 5 6 (161370278254329) true = box36647_10_gram285_right := by decide +kernel

private def box36647_10_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram285_left.bind (run row36647Orientation.signs 8 0x982092a890a8a9869085a0658065a0845084985486548254805450626052854290418210509885a681a69854865491542154805485a6a26542658065956486546154))).map Grid.toRows)
private def box36647_10_gram286_run0 : Option (Grid 11) := box36647_10_gram286_run0Rows.map Grid.ofRows
private theorem box36647_10_gram286_run0_eq : (box36647_10_gram285_left.bind (run row36647Orientation.signs 8 0x982092a890a8a9869085a0658065a0845084985486548254805450626052854290418210509885a681a69854865491542154805485a6a26542658065956486546154)) = box36647_10_gram286_run0 := by decide +kernel

private def box36647_10_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram286_run0.bind (run row36647Orientation.signs 8 0x982092a890a8a9869085a0658065a0845084985486548254805450626052854290418210509885a681a69854865491542154))).map Grid.toRows)
private def box36647_10_gram286_run8 : Option (Grid 11) := box36647_10_gram286_run8Rows.map Grid.ofRows
private theorem box36647_10_gram286_run8_eq : (box36647_10_gram286_run0.bind (run row36647Orientation.signs 8 0x982092a890a8a9869085a0658065a0845084985486548254805450626052854290418210509885a681a69854865491542154)) = box36647_10_gram286_run8 := by decide +kernel

private def box36647_10_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram286_run8.bind (run row36647Orientation.signs 8 0x982092a890a8a9869085a0658065a084508498548654825480545062605285429041))).map Grid.toRows)
private def box36647_10_gram286_run16 : Option (Grid 11) := box36647_10_gram286_run16Rows.map Grid.ofRows
private theorem box36647_10_gram286_run16_eq : (box36647_10_gram286_run8.bind (run row36647Orientation.signs 8 0x982092a890a8a9869085a0658065a084508498548654825480545062605285429041)) = box36647_10_gram286_run16 := by decide +kernel

private def box36647_10_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram286_run16.bind (run row36647Orientation.signs 8 0x982092a890a8a9869085a0658065a0845084))).map Grid.toRows)
private def box36647_10_gram286_run24 : Option (Grid 11) := box36647_10_gram286_run24Rows.map Grid.ofRows
private theorem box36647_10_gram286_run24_eq : (box36647_10_gram286_run16.bind (run row36647Orientation.signs 8 0x982092a890a8a9869085a0658065a0845084)) = box36647_10_gram286_run24 := by decide +kernel

private def box36647_10_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram286_run24.bind (run row36647Orientation.signs 1 0x9820))).map Grid.toRows)
private def box36647_10_gram286_run32 : Option (Grid 11) := box36647_10_gram286_run32Rows.map Grid.ofRows
private theorem box36647_10_gram286_run32_eq : (box36647_10_gram286_run24.bind (run row36647Orientation.signs 1 0x9820)) = box36647_10_gram286_run32 := by decide +kernel

private theorem box36647_10_gram286_run : box36647_10_gram285_left.bind (run row36647Orientation.signs 33 0x982092a890a8a9869085a0658065a0845084985486548254805450626052854290418210509885a681a69854865491542154805485a6a26542658065956486546154) = box36647_10_gram286_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x982092a890a8a9869085a0658065a0845084985486548254805450626052854290418210509885a681a69854865491542154805485a6a26542658065956486546154 box36647_10_gram286_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x982092a890a8a9869085a0658065a0845084985486548254805450626052854290418210509885a681a69854865491542154 box36647_10_gram286_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x982092a890a8a9869085a0658065a084508498548654825480545062605285429041 box36647_10_gram286_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x982092a890a8a9869085a0658065a0845084 box36647_10_gram286_run24_eq (box36647_10_gram286_run32_eq))))

def box36647_10_gram286 : Tree 11 := .close 33 0x982092a890a8a9869085a0658065a0845084985486548254805450626052854290418210509885a681a69854865491542154805485a6a26542658065956486546154
private theorem box36647_10_gram286_checked : box36647_10_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram285_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram286_run (by decide +kernel)

private def box36647_10_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram285_right.bind (run row36647Orientation.signs 8 0x20a992a890a8a0989854a083a392a982a052821082a992a8509885a69854865480549041821085a681a6619486549254915480548672405182a985a686a521a58095a265426595645062))).map Grid.toRows)
private def box36647_10_gram287_run0 : Option (Grid 11) := box36647_10_gram287_run0Rows.map Grid.ofRows
private theorem box36647_10_gram287_run0_eq : (box36647_10_gram285_right.bind (run row36647Orientation.signs 8 0x20a992a890a8a0989854a083a392a982a052821082a992a8509885a69854865480549041821085a681a6619486549254915480548672405182a985a686a521a58095a265426595645062)) = box36647_10_gram287_run0 := by decide +kernel

private def box36647_10_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram287_run0.bind (run row36647Orientation.signs 8 0x20a992a890a8a0989854a083a392a982a052821082a992a8509885a69854865480549041821085a681a6619486549254915480548672405182a9))).map Grid.toRows)
private def box36647_10_gram287_run8 : Option (Grid 11) := box36647_10_gram287_run8Rows.map Grid.ofRows
private theorem box36647_10_gram287_run8_eq : (box36647_10_gram287_run0.bind (run row36647Orientation.signs 8 0x20a992a890a8a0989854a083a392a982a052821082a992a8509885a69854865480549041821085a681a6619486549254915480548672405182a9)) = box36647_10_gram287_run8 := by decide +kernel

private def box36647_10_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram287_run8.bind (run row36647Orientation.signs 8 0x20a992a890a8a0989854a083a392a982a052821082a992a8509885a69854865480549041821085a681a6))).map Grid.toRows)
private def box36647_10_gram287_run16 : Option (Grid 11) := box36647_10_gram287_run16Rows.map Grid.ofRows
private theorem box36647_10_gram287_run16_eq : (box36647_10_gram287_run8.bind (run row36647Orientation.signs 8 0x20a992a890a8a0989854a083a392a982a052821082a992a8509885a69854865480549041821085a681a6)) = box36647_10_gram287_run16 := by decide +kernel

private def box36647_10_gram287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram287_run16.bind (run row36647Orientation.signs 8 0x20a992a890a8a0989854a083a392a982a052821082a992a85098))).map Grid.toRows)
private def box36647_10_gram287_run24 : Option (Grid 11) := box36647_10_gram287_run24Rows.map Grid.ofRows
private theorem box36647_10_gram287_run24_eq : (box36647_10_gram287_run16.bind (run row36647Orientation.signs 8 0x20a992a890a8a0989854a083a392a982a052821082a992a85098)) = box36647_10_gram287_run24 := by decide +kernel

private def box36647_10_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram287_run24.bind (run row36647Orientation.signs 5 0x20a992a890a8a0989854))).map Grid.toRows)
private def box36647_10_gram287_run32 : Option (Grid 11) := box36647_10_gram287_run32Rows.map Grid.ofRows
private theorem box36647_10_gram287_run32_eq : (box36647_10_gram287_run24.bind (run row36647Orientation.signs 5 0x20a992a890a8a0989854)) = box36647_10_gram287_run32 := by decide +kernel

private theorem box36647_10_gram287_run : box36647_10_gram285_right.bind (run row36647Orientation.signs 37 0x20a992a890a8a0989854a083a392a982a052821082a992a8509885a69854865480549041821085a681a6619486549254915480548672405182a985a686a521a58095a265426595645062) = box36647_10_gram287_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x20a992a890a8a0989854a083a392a982a052821082a992a8509885a69854865480549041821085a681a6619486549254915480548672405182a985a686a521a58095a265426595645062 box36647_10_gram287_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x20a992a890a8a0989854a083a392a982a052821082a992a8509885a69854865480549041821085a681a6619486549254915480548672405182a9 box36647_10_gram287_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x20a992a890a8a0989854a083a392a982a052821082a992a8509885a69854865480549041821085a681a6 box36647_10_gram287_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x20a992a890a8a0989854a083a392a982a052821082a992a85098 box36647_10_gram287_run24_eq (box36647_10_gram287_run32_eq))))

def box36647_10_gram287 : Tree 11 := .close 37 0x20a992a890a8a0989854a083a392a982a052821082a992a8509885a69854865480549041821085a681a6619486549254915480548672405182a985a686a521a58095a265426595645062
private theorem box36647_10_gram287_checked : box36647_10_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram285_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram287_run (by decide +kernel)

def box36647_10_gram285 : Tree 11 := .split 10 0x85a6867282a9a964985485a6a465869461949564 5 6 (161370278254329) box36647_10_gram286 box36647_10_gram287
private theorem box36647_10_gram285_checked : box36647_10_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram284_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram285_run box36647_10_gram285_left_eq box36647_10_gram285_right_eq box36647_10_gram286_checked box36647_10_gram287_checked

private def box36647_10_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram284_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68065865485a6865485a686a443a8a4656194))).map Grid.toRows)
private def box36647_10_gram288_run0 : Option (Grid 11) := box36647_10_gram288_run0Rows.map Grid.ofRows
private theorem box36647_10_gram288_run0_eq : (box36647_10_gram284_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68065865485a6865485a686a443a8a4656194)) = box36647_10_gram288_run0 := by decide +kernel

private def box36647_10_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram288_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68065))).map Grid.toRows)
private def box36647_10_gram288_run8 : Option (Grid 11) := box36647_10_gram288_run8Rows.map Grid.ofRows
private theorem box36647_10_gram288_run8_eq : (box36647_10_gram288_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68065)) = box36647_10_gram288_run8 := by decide +kernel

private def box36647_10_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram288_run8.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_10_gram288_run16 : Option (Grid 11) := box36647_10_gram288_run16Rows.map Grid.ofRows
private theorem box36647_10_gram288_run16_eq : (box36647_10_gram288_run8.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_10_gram288_run16 := by decide +kernel

private theorem box36647_10_gram288_run : box36647_10_gram284_right.bind (run row36647Orientation.signs 18 0x85a6865485a6865485a6865485a6865485a68065865485a6865485a686a443a8a4656194) = box36647_10_gram288_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a6865485a6865485a68065865485a6865485a686a443a8a4656194 box36647_10_gram288_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865485a68065 box36647_10_gram288_run8_eq (box36647_10_gram288_run16_eq))

private def box36647_10_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram288_run16 0 0 5 6 (161370278254329) false).map Grid.toRows)
private def box36647_10_gram288_left : Option (Grid 11) := box36647_10_gram288_leftRows.map Grid.ofRows
private theorem box36647_10_gram288_left_eq : splitChild? row36647Orientation.signs box36647_10_gram288_run16 0 0 5 6 (161370278254329) false = box36647_10_gram288_left := by decide +kernel

private def box36647_10_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram288_run16 0 0 5 6 (161370278254329) true).map Grid.toRows)
private def box36647_10_gram288_right : Option (Grid 11) := box36647_10_gram288_rightRows.map Grid.ofRows
private theorem box36647_10_gram288_right_eq : splitChild? row36647Orientation.signs box36647_10_gram288_run16 0 0 5 6 (161370278254329) true = box36647_10_gram288_right := by decide +kernel

private def box36647_10_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram288_left.bind (run row36647Orientation.signs 8 0x873232a13280876031606320821076852165806563848654825481543154215470834382605287428542821085a682a621a650867495a2654265806595648654815461546052))).map Grid.toRows)
private def box36647_10_gram289_run0 : Option (Grid 11) := box36647_10_gram289_run0Rows.map Grid.ofRows
private theorem box36647_10_gram289_run0_eq : (box36647_10_gram288_left.bind (run row36647Orientation.signs 8 0x873232a13280876031606320821076852165806563848654825481543154215470834382605287428542821085a682a621a650867495a2654265806595648654815461546052)) = box36647_10_gram289_run0 := by decide +kernel

private def box36647_10_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram289_run0.bind (run row36647Orientation.signs 8 0x873232a13280876031606320821076852165806563848654825481543154215470834382605287428542821085a682a621a650867495))).map Grid.toRows)
private def box36647_10_gram289_run8 : Option (Grid 11) := box36647_10_gram289_run8Rows.map Grid.ofRows
private theorem box36647_10_gram289_run8_eq : (box36647_10_gram289_run0.bind (run row36647Orientation.signs 8 0x873232a13280876031606320821076852165806563848654825481543154215470834382605287428542821085a682a621a650867495)) = box36647_10_gram289_run8 := by decide +kernel

private def box36647_10_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram289_run8.bind (run row36647Orientation.signs 8 0x873232a132808760316063208210768521658065638486548254815431542154708343826052))).map Grid.toRows)
private def box36647_10_gram289_run16 : Option (Grid 11) := box36647_10_gram289_run16Rows.map Grid.ofRows
private theorem box36647_10_gram289_run16_eq : (box36647_10_gram289_run8.bind (run row36647Orientation.signs 8 0x873232a132808760316063208210768521658065638486548254815431542154708343826052)) = box36647_10_gram289_run16 := by decide +kernel

private def box36647_10_gram289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram289_run16.bind (run row36647Orientation.signs 8 0x873232a1328087603160632082107685216580656384))).map Grid.toRows)
private def box36647_10_gram289_run24 : Option (Grid 11) := box36647_10_gram289_run24Rows.map Grid.ofRows
private theorem box36647_10_gram289_run24_eq : (box36647_10_gram289_run16.bind (run row36647Orientation.signs 8 0x873232a1328087603160632082107685216580656384)) = box36647_10_gram289_run24 := by decide +kernel

private def box36647_10_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram289_run24.bind (run row36647Orientation.signs 3 0x873232a13280))).map Grid.toRows)
private def box36647_10_gram289_run32 : Option (Grid 11) := box36647_10_gram289_run32Rows.map Grid.ofRows
private theorem box36647_10_gram289_run32_eq : (box36647_10_gram289_run24.bind (run row36647Orientation.signs 3 0x873232a13280)) = box36647_10_gram289_run32 := by decide +kernel

private theorem box36647_10_gram289_run : box36647_10_gram288_left.bind (run row36647Orientation.signs 35 0x873232a13280876031606320821076852165806563848654825481543154215470834382605287428542821085a682a621a650867495a2654265806595648654815461546052) = box36647_10_gram289_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x873232a13280876031606320821076852165806563848654825481543154215470834382605287428542821085a682a621a650867495a2654265806595648654815461546052 box36647_10_gram289_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x873232a13280876031606320821076852165806563848654825481543154215470834382605287428542821085a682a621a650867495 box36647_10_gram289_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x873232a132808760316063208210768521658065638486548254815431542154708343826052 box36647_10_gram289_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x873232a1328087603160632082107685216580656384 box36647_10_gram289_run24_eq (box36647_10_gram289_run32_eq))))

def box36647_10_gram289 : Tree 11 := .close 35 0x873232a13280876031606320821076852165806563848654825481543154215470834382605287428542821085a682a621a650867495a2654265806595648654815461546052
private theorem box36647_10_gram289_checked : box36647_10_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram288_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram289_run (by decide +kernel)

private def box36647_10_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram288_right.bind (run row36647Orientation.signs 8 0xa28686a4a48286528542821082a985a6a96498548654815421548054506285a6a465a265426595648654))).map Grid.toRows)
private def box36647_10_gram290_run0 : Option (Grid 11) := box36647_10_gram290_run0Rows.map Grid.ofRows
private theorem box36647_10_gram290_run0_eq : (box36647_10_gram288_right.bind (run row36647Orientation.signs 8 0xa28686a4a48286528542821082a985a6a96498548654815421548054506285a6a465a265426595648654)) = box36647_10_gram290_run0 := by decide +kernel

private def box36647_10_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram290_run0.bind (run row36647Orientation.signs 8 0xa28686a4a48286528542821082a985a6a9649854865481542154))).map Grid.toRows)
private def box36647_10_gram290_run8 : Option (Grid 11) := box36647_10_gram290_run8Rows.map Grid.ofRows
private theorem box36647_10_gram290_run8_eq : (box36647_10_gram290_run0.bind (run row36647Orientation.signs 8 0xa28686a4a48286528542821082a985a6a9649854865481542154)) = box36647_10_gram290_run8 := by decide +kernel

private def box36647_10_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram290_run8.bind (run row36647Orientation.signs 5 0xa28686a4a48286528542))).map Grid.toRows)
private def box36647_10_gram290_run16 : Option (Grid 11) := box36647_10_gram290_run16Rows.map Grid.ofRows
private theorem box36647_10_gram290_run16_eq : (box36647_10_gram290_run8.bind (run row36647Orientation.signs 5 0xa28686a4a48286528542)) = box36647_10_gram290_run16 := by decide +kernel

private theorem box36647_10_gram290_run : box36647_10_gram288_right.bind (run row36647Orientation.signs 21 0xa28686a4a48286528542821082a985a6a96498548654815421548054506285a6a465a265426595648654) = box36647_10_gram290_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa28686a4a48286528542821082a985a6a96498548654815421548054506285a6a465a265426595648654 box36647_10_gram290_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa28686a4a48286528542821082a985a6a9649854865481542154 box36647_10_gram290_run8_eq (box36647_10_gram290_run16_eq))

def box36647_10_gram290 : Tree 11 := .close 21 0xa28686a4a48286528542821082a985a6a96498548654815421548054506285a6a465a265426595648654
private theorem box36647_10_gram290_checked : box36647_10_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram288_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram290_run (by decide +kernel)

def box36647_10_gram288 : Tree 11 := .split 18 0x85a6865485a6865485a6865485a6865485a68065865485a6865485a686a443a8a4656194 5 6 (161370278254329) box36647_10_gram289 box36647_10_gram290
private theorem box36647_10_gram288_checked : box36647_10_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram284_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram288_run box36647_10_gram288_left_eq box36647_10_gram288_right_eq box36647_10_gram289_checked box36647_10_gram290_checked

def box36647_10_gram284 : Tree 11 := .split 9 0x9041405142a69154815450626052a4515041 4 6 (-186420925855644) box36647_10_gram285 box36647_10_gram288
private theorem box36647_10_gram284_checked : box36647_10_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram283_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram284_run box36647_10_gram284_left_eq box36647_10_gram284_right_eq box36647_10_gram285_checked box36647_10_gram288_checked

private def box36647_10_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram283_right.bind (run row36647Orientation.signs 1 0x8154))).map Grid.toRows)
private def box36647_10_gram291_run0 : Option (Grid 11) := box36647_10_gram291_run0Rows.map Grid.ofRows
private theorem box36647_10_gram291_run0_eq : (box36647_10_gram283_right.bind (run row36647Orientation.signs 1 0x8154)) = box36647_10_gram291_run0 := by decide +kernel

private theorem box36647_10_gram291_run : box36647_10_gram283_right.bind (run row36647Orientation.signs 1 0x8154) = box36647_10_gram291_run0 :=
  box36647_10_gram291_run0_eq

private def box36647_10_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram291_run0 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram291_left : Option (Grid 11) := box36647_10_gram291_leftRows.map Grid.ofRows
private theorem box36647_10_gram291_left_eq : splitChild? row36647Orientation.signs box36647_10_gram291_run0 0 0 4 6 (-186420925855644) false = box36647_10_gram291_left := by decide +kernel

private def box36647_10_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram291_run0 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram291_right : Option (Grid 11) := box36647_10_gram291_rightRows.map Grid.ofRows
private theorem box36647_10_gram291_right_eq : splitChild? row36647Orientation.signs box36647_10_gram291_run0 0 0 4 6 (-186420925855644) true = box36647_10_gram291_right := by decide +kernel

private def box36647_10_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram291_left.bind (run row36647Orientation.signs 4 0x85a642a6a4968694))).map Grid.toRows)
private def box36647_10_gram292_run0 : Option (Grid 11) := box36647_10_gram292_run0Rows.map Grid.ofRows
private theorem box36647_10_gram292_run0_eq : (box36647_10_gram291_left.bind (run row36647Orientation.signs 4 0x85a642a6a4968694)) = box36647_10_gram292_run0 := by decide +kernel

private theorem box36647_10_gram292_run : box36647_10_gram291_left.bind (run row36647Orientation.signs 4 0x85a642a6a4968694) = box36647_10_gram292_run0 :=
  box36647_10_gram292_run0_eq

private def box36647_10_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram292_run0 0 0 5 6 (161370278254329) false).map Grid.toRows)
private def box36647_10_gram292_left : Option (Grid 11) := box36647_10_gram292_leftRows.map Grid.ofRows
private theorem box36647_10_gram292_left_eq : splitChild? row36647Orientation.signs box36647_10_gram292_run0 0 0 5 6 (161370278254329) false = box36647_10_gram292_left := by decide +kernel

private def box36647_10_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram292_run0 0 0 5 6 (161370278254329) true).map Grid.toRows)
private def box36647_10_gram292_right : Option (Grid 11) := box36647_10_gram292_rightRows.map Grid.ofRows
private theorem box36647_10_gram292_right_eq : splitChild? row36647Orientation.signs box36647_10_gram292_run0 0 0 5 6 (161370278254329) true = box36647_10_gram292_right := by decide +kernel

private def box36647_10_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram292_left.bind (run row36647Orientation.signs 8 0x85a68654405185a6806586545062605285a686548672506182a985a686a46194a9649854915421a5a465a2659564))).map Grid.toRows)
private def box36647_10_gram293_run0 : Option (Grid 11) := box36647_10_gram293_run0Rows.map Grid.ofRows
private theorem box36647_10_gram293_run0_eq : (box36647_10_gram292_left.bind (run row36647Orientation.signs 8 0x85a68654405185a6806586545062605285a686548672506182a985a686a46194a9649854915421a5a465a2659564)) = box36647_10_gram293_run0 := by decide +kernel

private def box36647_10_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram293_run0.bind (run row36647Orientation.signs 8 0x85a68654405185a6806586545062605285a686548672506182a985a686a4))).map Grid.toRows)
private def box36647_10_gram293_run8 : Option (Grid 11) := box36647_10_gram293_run8Rows.map Grid.ofRows
private theorem box36647_10_gram293_run8_eq : (box36647_10_gram293_run0.bind (run row36647Orientation.signs 8 0x85a68654405185a6806586545062605285a686548672506182a985a686a4)) = box36647_10_gram293_run8 := by decide +kernel

private def box36647_10_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram293_run8.bind (run row36647Orientation.signs 7 0x85a68654405185a6806586545062))).map Grid.toRows)
private def box36647_10_gram293_run16 : Option (Grid 11) := box36647_10_gram293_run16Rows.map Grid.ofRows
private theorem box36647_10_gram293_run16_eq : (box36647_10_gram293_run8.bind (run row36647Orientation.signs 7 0x85a68654405185a6806586545062)) = box36647_10_gram293_run16 := by decide +kernel

private theorem box36647_10_gram293_run : box36647_10_gram292_left.bind (run row36647Orientation.signs 23 0x85a68654405185a6806586545062605285a686548672506182a985a686a46194a9649854915421a5a465a2659564) = box36647_10_gram293_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a68654405185a6806586545062605285a686548672506182a985a686a46194a9649854915421a5a465a2659564 box36647_10_gram293_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a68654405185a6806586545062605285a686548672506182a985a686a4 box36647_10_gram293_run8_eq (box36647_10_gram293_run16_eq))

private def box36647_10_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram293_run16 0 0 4 5 (17329054546778) false).map Grid.toRows)
private def box36647_10_gram293_left : Option (Grid 11) := box36647_10_gram293_leftRows.map Grid.ofRows
private theorem box36647_10_gram293_left_eq : splitChild? row36647Orientation.signs box36647_10_gram293_run16 0 0 4 5 (17329054546778) false = box36647_10_gram293_left := by decide +kernel

private def box36647_10_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram293_run16 0 0 4 5 (17329054546778) true).map Grid.toRows)
private def box36647_10_gram293_right : Option (Grid 11) := box36647_10_gram293_rightRows.map Grid.ofRows
private theorem box36647_10_gram293_right_eq : splitChild? row36647Orientation.signs box36647_10_gram293_run16 0 0 4 5 (17329054546778) true = box36647_10_gram293_right := by decide +kernel

private def box36647_10_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram293_left.bind (run row36647Orientation.signs 8 0x50845042408140518120821082a985a681a6a986426521656194985486549154815461548054))).map Grid.toRows)
private def box36647_10_gram294_run0 : Option (Grid 11) := box36647_10_gram294_run0Rows.map Grid.ofRows
private theorem box36647_10_gram294_run0_eq : (box36647_10_gram293_left.bind (run row36647Orientation.signs 8 0x50845042408140518120821082a985a681a6a986426521656194985486549154815461548054)) = box36647_10_gram294_run0 := by decide +kernel

private def box36647_10_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram294_run0.bind (run row36647Orientation.signs 8 0x50845042408140518120821082a985a681a6a9864265))).map Grid.toRows)
private def box36647_10_gram294_run8 : Option (Grid 11) := box36647_10_gram294_run8Rows.map Grid.ofRows
private theorem box36647_10_gram294_run8_eq : (box36647_10_gram294_run0.bind (run row36647Orientation.signs 8 0x50845042408140518120821082a985a681a6a9864265)) = box36647_10_gram294_run8 := by decide +kernel

private def box36647_10_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram294_run8.bind (run row36647Orientation.signs 3 0x508450424081))).map Grid.toRows)
private def box36647_10_gram294_run16 : Option (Grid 11) := box36647_10_gram294_run16Rows.map Grid.ofRows
private theorem box36647_10_gram294_run16_eq : (box36647_10_gram294_run8.bind (run row36647Orientation.signs 3 0x508450424081)) = box36647_10_gram294_run16 := by decide +kernel

private theorem box36647_10_gram294_run : box36647_10_gram293_left.bind (run row36647Orientation.signs 19 0x50845042408140518120821082a985a681a6a986426521656194985486549154815461548054) = box36647_10_gram294_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x50845042408140518120821082a985a681a6a986426521656194985486549154815461548054 box36647_10_gram294_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x50845042408140518120821082a985a681a6a9864265 box36647_10_gram294_run8_eq (box36647_10_gram294_run16_eq))

def box36647_10_gram294 : Tree 11 := .close 19 0x50845042408140518120821082a985a681a6a986426521656194985486549154815461548054
private theorem box36647_10_gram294_checked : box36647_10_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram293_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram294_run (by decide +kernel)

private def box36647_10_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram293_right.bind (run row36647Orientation.signs 8 0x40a84085a065a08450848054605250424081405150218120821082a9a98681959854915421548054506185a642652165619495648654915481546154))).map Grid.toRows)
private def box36647_10_gram295_run0 : Option (Grid 11) := box36647_10_gram295_run0Rows.map Grid.ofRows
private theorem box36647_10_gram295_run0_eq : (box36647_10_gram293_right.bind (run row36647Orientation.signs 8 0x40a84085a065a08450848054605250424081405150218120821082a9a98681959854915421548054506185a642652165619495648654915481546154)) = box36647_10_gram295_run0 := by decide +kernel

private def box36647_10_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram295_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a08450848054605250424081405150218120821082a9a98681959854915421548054506185a6))).map Grid.toRows)
private def box36647_10_gram295_run8 : Option (Grid 11) := box36647_10_gram295_run8Rows.map Grid.ofRows
private theorem box36647_10_gram295_run8_eq : (box36647_10_gram295_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a08450848054605250424081405150218120821082a9a98681959854915421548054506185a6)) = box36647_10_gram295_run8 := by decide +kernel

private def box36647_10_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram295_run8.bind (run row36647Orientation.signs 8 0x40a84085a065a08450848054605250424081405150218120821082a9))).map Grid.toRows)
private def box36647_10_gram295_run16 : Option (Grid 11) := box36647_10_gram295_run16Rows.map Grid.ofRows
private theorem box36647_10_gram295_run16_eq : (box36647_10_gram295_run8.bind (run row36647Orientation.signs 8 0x40a84085a065a08450848054605250424081405150218120821082a9)) = box36647_10_gram295_run16 := by decide +kernel

private def box36647_10_gram295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram295_run16.bind (run row36647Orientation.signs 6 0x40a84085a065a08450848054))).map Grid.toRows)
private def box36647_10_gram295_run24 : Option (Grid 11) := box36647_10_gram295_run24Rows.map Grid.ofRows
private theorem box36647_10_gram295_run24_eq : (box36647_10_gram295_run16.bind (run row36647Orientation.signs 6 0x40a84085a065a08450848054)) = box36647_10_gram295_run24 := by decide +kernel

private theorem box36647_10_gram295_run : box36647_10_gram293_right.bind (run row36647Orientation.signs 30 0x40a84085a065a08450848054605250424081405150218120821082a9a98681959854915421548054506185a642652165619495648654915481546154) = box36647_10_gram295_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x40a84085a065a08450848054605250424081405150218120821082a9a98681959854915421548054506185a642652165619495648654915481546154 box36647_10_gram295_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x40a84085a065a08450848054605250424081405150218120821082a9a98681959854915421548054506185a6 box36647_10_gram295_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x40a84085a065a08450848054605250424081405150218120821082a9 box36647_10_gram295_run16_eq (box36647_10_gram295_run24_eq)))

def box36647_10_gram295 : Tree 11 := .close 30 0x40a84085a065a08450848054605250424081405150218120821082a9a98681959854915421548054506185a642652165619495648654915481546154
private theorem box36647_10_gram295_checked : box36647_10_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram293_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram295_run (by decide +kernel)

def box36647_10_gram293 : Tree 11 := .split 23 0x85a68654405185a6806586545062605285a686548672506182a985a686a46194a9649854915421a5a465a2659564 4 5 (17329054546778) box36647_10_gram294 box36647_10_gram295
private theorem box36647_10_gram293_checked : box36647_10_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram292_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram293_run box36647_10_gram293_left_eq box36647_10_gram293_right_eq box36647_10_gram294_checked box36647_10_gram295_checked

private def box36647_10_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram292_right.bind (run row36647Orientation.signs 8 0x82a9429698549254405185a6429680959854925486725062605290a1a9615061904182a985a686a5a0656194a96498549154a06250626052506185a686a521a5a465a265426595646154))).map Grid.toRows)
private def box36647_10_gram296_run0 : Option (Grid 11) := box36647_10_gram296_run0Rows.map Grid.ofRows
private theorem box36647_10_gram296_run0_eq : (box36647_10_gram292_right.bind (run row36647Orientation.signs 8 0x82a9429698549254405185a6429680959854925486725062605290a1a9615061904182a985a686a5a0656194a96498549154a06250626052506185a686a521a5a465a265426595646154)) = box36647_10_gram296_run0 := by decide +kernel

private def box36647_10_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram296_run0.bind (run row36647Orientation.signs 8 0x82a9429698549254405185a6429680959854925486725062605290a1a9615061904182a985a686a5a0656194a96498549154a062506260525061))).map Grid.toRows)
private def box36647_10_gram296_run8 : Option (Grid 11) := box36647_10_gram296_run8Rows.map Grid.ofRows
private theorem box36647_10_gram296_run8_eq : (box36647_10_gram296_run0.bind (run row36647Orientation.signs 8 0x82a9429698549254405185a6429680959854925486725062605290a1a9615061904182a985a686a5a0656194a96498549154a062506260525061)) = box36647_10_gram296_run8 := by decide +kernel

private def box36647_10_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram296_run8.bind (run row36647Orientation.signs 8 0x82a9429698549254405185a6429680959854925486725062605290a1a9615061904182a985a686a5a065))).map Grid.toRows)
private def box36647_10_gram296_run16 : Option (Grid 11) := box36647_10_gram296_run16Rows.map Grid.ofRows
private theorem box36647_10_gram296_run16_eq : (box36647_10_gram296_run8.bind (run row36647Orientation.signs 8 0x82a9429698549254405185a6429680959854925486725062605290a1a9615061904182a985a686a5a065)) = box36647_10_gram296_run16 := by decide +kernel

private def box36647_10_gram296_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram296_run16.bind (run row36647Orientation.signs 8 0x82a9429698549254405185a64296809598549254867250626052))).map Grid.toRows)
private def box36647_10_gram296_run24 : Option (Grid 11) := box36647_10_gram296_run24Rows.map Grid.ofRows
private theorem box36647_10_gram296_run24_eq : (box36647_10_gram296_run16.bind (run row36647Orientation.signs 8 0x82a9429698549254405185a64296809598549254867250626052)) = box36647_10_gram296_run24 := by decide +kernel

private def box36647_10_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram296_run24.bind (run row36647Orientation.signs 5 0x82a94296985492544051))).map Grid.toRows)
private def box36647_10_gram296_run32 : Option (Grid 11) := box36647_10_gram296_run32Rows.map Grid.ofRows
private theorem box36647_10_gram296_run32_eq : (box36647_10_gram296_run24.bind (run row36647Orientation.signs 5 0x82a94296985492544051)) = box36647_10_gram296_run32 := by decide +kernel

private theorem box36647_10_gram296_run : box36647_10_gram292_right.bind (run row36647Orientation.signs 37 0x82a9429698549254405185a6429680959854925486725062605290a1a9615061904182a985a686a5a0656194a96498549154a06250626052506185a686a521a5a465a265426595646154) = box36647_10_gram296_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x82a9429698549254405185a6429680959854925486725062605290a1a9615061904182a985a686a5a0656194a96498549154a06250626052506185a686a521a5a465a265426595646154 box36647_10_gram296_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x82a9429698549254405185a6429680959854925486725062605290a1a9615061904182a985a686a5a0656194a96498549154a062506260525061 box36647_10_gram296_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x82a9429698549254405185a6429680959854925486725062605290a1a9615061904182a985a686a5a065 box36647_10_gram296_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x82a9429698549254405185a64296809598549254867250626052 box36647_10_gram296_run24_eq (box36647_10_gram296_run32_eq))))

private def box36647_10_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram296_run32 0 0 4 5 (17329054546778) false).map Grid.toRows)
private def box36647_10_gram296_left : Option (Grid 11) := box36647_10_gram296_leftRows.map Grid.ofRows
private theorem box36647_10_gram296_left_eq : splitChild? row36647Orientation.signs box36647_10_gram296_run32 0 0 4 5 (17329054546778) false = box36647_10_gram296_left := by decide +kernel

private def box36647_10_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram296_run32 0 0 4 5 (17329054546778) true).map Grid.toRows)
private def box36647_10_gram296_right : Option (Grid 11) := box36647_10_gram296_rightRows.map Grid.ofRows
private theorem box36647_10_gram296_right_eq : splitChild? row36647Orientation.signs box36647_10_gram296_run32 0 0 4 5 (17329054546778) true = box36647_10_gram296_right := by decide +kernel

private def box36647_10_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram296_left.bind (run row36647Orientation.signs 8 0x1054504240818120821082a981a94296216598549254805450626052a961506185a621a642656194956486549154815461544051))).map Grid.toRows)
private def box36647_10_gram297_run0 : Option (Grid 11) := box36647_10_gram297_run0Rows.map Grid.ofRows
private theorem box36647_10_gram297_run0_eq : (box36647_10_gram296_left.bind (run row36647Orientation.signs 8 0x1054504240818120821082a981a94296216598549254805450626052a961506185a621a642656194956486549154815461544051)) = box36647_10_gram297_run0 := by decide +kernel

private def box36647_10_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram297_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a981a94296216598549254805450626052a961506185a621a6))).map Grid.toRows)
private def box36647_10_gram297_run8 : Option (Grid 11) := box36647_10_gram297_run8Rows.map Grid.ofRows
private theorem box36647_10_gram297_run8_eq : (box36647_10_gram297_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a981a94296216598549254805450626052a961506185a621a6)) = box36647_10_gram297_run8 := by decide +kernel

private def box36647_10_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram297_run8.bind (run row36647Orientation.signs 8 0x1054504240818120821082a981a9429621659854))).map Grid.toRows)
private def box36647_10_gram297_run16 : Option (Grid 11) := box36647_10_gram297_run16Rows.map Grid.ofRows
private theorem box36647_10_gram297_run16_eq : (box36647_10_gram297_run8.bind (run row36647Orientation.signs 8 0x1054504240818120821082a981a9429621659854)) = box36647_10_gram297_run16 := by decide +kernel

private def box36647_10_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram297_run16.bind (run row36647Orientation.signs 2 0x10545042))).map Grid.toRows)
private def box36647_10_gram297_run24 : Option (Grid 11) := box36647_10_gram297_run24Rows.map Grid.ofRows
private theorem box36647_10_gram297_run24_eq : (box36647_10_gram297_run16.bind (run row36647Orientation.signs 2 0x10545042)) = box36647_10_gram297_run24 := by decide +kernel

private theorem box36647_10_gram297_run : box36647_10_gram296_left.bind (run row36647Orientation.signs 26 0x1054504240818120821082a981a94296216598549254805450626052a961506185a621a642656194956486549154815461544051) = box36647_10_gram297_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x1054504240818120821082a981a94296216598549254805450626052a961506185a621a642656194956486549154815461544051 box36647_10_gram297_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x1054504240818120821082a981a94296216598549254805450626052a961506185a621a6 box36647_10_gram297_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x1054504240818120821082a981a9429621659854 box36647_10_gram297_run16_eq (box36647_10_gram297_run24_eq)))

def box36647_10_gram297 : Tree 11 := .close 26 0x1054504240818120821082a981a94296216598549254805450626052a961506185a621a642656194956486549154815461544051
private theorem box36647_10_gram297_checked : box36647_10_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram296_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram297_run (by decide +kernel)

private def box36647_10_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram296_right.bind (run row36647Orientation.signs 8 0x50845042408140518120821085a982a9429692768195985476549254805450626052a9615061425121a985a67496429661949564925491548154615486724251))).map Grid.toRows)
private def box36647_10_gram298_run0 : Option (Grid 11) := box36647_10_gram298_run0Rows.map Grid.ofRows
private theorem box36647_10_gram298_run0_eq : (box36647_10_gram296_right.bind (run row36647Orientation.signs 8 0x50845042408140518120821085a982a9429692768195985476549254805450626052a9615061425121a985a67496429661949564925491548154615486724251)) = box36647_10_gram298_run0 := by decide +kernel

private def box36647_10_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram298_run0.bind (run row36647Orientation.signs 8 0x50845042408140518120821085a982a9429692768195985476549254805450626052a9615061425121a985a674964296))).map Grid.toRows)
private def box36647_10_gram298_run8 : Option (Grid 11) := box36647_10_gram298_run8Rows.map Grid.ofRows
private theorem box36647_10_gram298_run8_eq : (box36647_10_gram298_run0.bind (run row36647Orientation.signs 8 0x50845042408140518120821085a982a9429692768195985476549254805450626052a9615061425121a985a674964296)) = box36647_10_gram298_run8 := by decide +kernel

private def box36647_10_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram298_run8.bind (run row36647Orientation.signs 8 0x50845042408140518120821085a982a942969276819598547654925480545062))).map Grid.toRows)
private def box36647_10_gram298_run16 : Option (Grid 11) := box36647_10_gram298_run16Rows.map Grid.ofRows
private theorem box36647_10_gram298_run16_eq : (box36647_10_gram298_run8.bind (run row36647Orientation.signs 8 0x50845042408140518120821085a982a942969276819598547654925480545062)) = box36647_10_gram298_run16 := by decide +kernel

private def box36647_10_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram298_run16.bind (run row36647Orientation.signs 8 0x50845042408140518120821085a982a9))).map Grid.toRows)
private def box36647_10_gram298_run24 : Option (Grid 11) := box36647_10_gram298_run24Rows.map Grid.ofRows
private theorem box36647_10_gram298_run24_eq : (box36647_10_gram298_run16.bind (run row36647Orientation.signs 8 0x50845042408140518120821085a982a9)) = box36647_10_gram298_run24 := by decide +kernel

private theorem box36647_10_gram298_run : box36647_10_gram296_right.bind (run row36647Orientation.signs 32 0x50845042408140518120821085a982a9429692768195985476549254805450626052a9615061425121a985a67496429661949564925491548154615486724251) = box36647_10_gram298_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x50845042408140518120821085a982a9429692768195985476549254805450626052a9615061425121a985a67496429661949564925491548154615486724251 box36647_10_gram298_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x50845042408140518120821085a982a9429692768195985476549254805450626052a9615061425121a985a674964296 box36647_10_gram298_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x50845042408140518120821085a982a942969276819598547654925480545062 box36647_10_gram298_run16_eq (box36647_10_gram298_run24_eq)))

def box36647_10_gram298 : Tree 11 := .close 32 0x50845042408140518120821085a982a9429692768195985476549254805450626052a9615061425121a985a67496429661949564925491548154615486724251
private theorem box36647_10_gram298_checked : box36647_10_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram296_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram298_run (by decide +kernel)

def box36647_10_gram296 : Tree 11 := .split 37 0x82a9429698549254405185a6429680959854925486725062605290a1a9615061904182a985a686a5a0656194a96498549154a06250626052506185a686a521a5a465a265426595646154 4 5 (17329054546778) box36647_10_gram297 box36647_10_gram298
private theorem box36647_10_gram296_checked : box36647_10_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram292_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram296_run box36647_10_gram296_left_eq box36647_10_gram296_right_eq box36647_10_gram297_checked box36647_10_gram298_checked

def box36647_10_gram292 : Tree 11 := .split 4 0x85a642a6a4968694 5 6 (161370278254329) box36647_10_gram293 box36647_10_gram296
private theorem box36647_10_gram292_checked : box36647_10_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram291_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram292_run box36647_10_gram292_left_eq box36647_10_gram292_right_eq box36647_10_gram293_checked box36647_10_gram296_checked

private def box36647_10_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram291_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_10_gram299_run0 : Option (Grid 11) := box36647_10_gram299_run0Rows.map Grid.ofRows
private theorem box36647_10_gram299_run0_eq : (box36647_10_gram291_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_10_gram299_run0 := by decide +kernel

private theorem box36647_10_gram299_run : box36647_10_gram291_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_10_gram299_run0 :=
  box36647_10_gram299_run0_eq

private def box36647_10_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram299_run0 0 0 5 6 (161370278254329) false).map Grid.toRows)
private def box36647_10_gram299_left : Option (Grid 11) := box36647_10_gram299_leftRows.map Grid.ofRows
private theorem box36647_10_gram299_left_eq : splitChild? row36647Orientation.signs box36647_10_gram299_run0 0 0 5 6 (161370278254329) false = box36647_10_gram299_left := by decide +kernel

private def box36647_10_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram299_run0 0 0 5 6 (161370278254329) true).map Grid.toRows)
private def box36647_10_gram299_right : Option (Grid 11) := box36647_10_gram299_rightRows.map Grid.ofRows
private theorem box36647_10_gram299_right_eq : splitChild? row36647Orientation.signs box36647_10_gram299_run0 0 0 5 6 (161370278254329) true = box36647_10_gram299_right := by decide +kernel

private def box36647_10_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram299_left.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a680656384865482549054605250619041312085a6865461524051a021502185a68654215485a6216586a461949154425143a821a6a465a26542659564))).map Grid.toRows)
private def box36647_10_gram300_run0 : Option (Grid 11) := box36647_10_gram300_run0Rows.map Grid.ofRows
private theorem box36647_10_gram300_run0_eq : (box36647_10_gram299_left.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a680656384865482549054605250619041312085a6865461524051a021502185a68654215485a6216586a461949154425143a821a6a465a26542659564)) = box36647_10_gram300_run0 := by decide +kernel

private def box36647_10_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram300_run0.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a680656384865482549054605250619041312085a6865461524051a021502185a68654215485a6216586a46194))).map Grid.toRows)
private def box36647_10_gram300_run8 : Option (Grid 11) := box36647_10_gram300_run8Rows.map Grid.ofRows
private theorem box36647_10_gram300_run8_eq : (box36647_10_gram300_run0.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a680656384865482549054605250619041312085a6865461524051a021502185a68654215485a6216586a46194)) = box36647_10_gram300_run8 := by decide +kernel

private def box36647_10_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram300_run8.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a680656384865482549054605250619041312085a6865461524051a021))).map Grid.toRows)
private def box36647_10_gram300_run16 : Option (Grid 11) := box36647_10_gram300_run16Rows.map Grid.ofRows
private theorem box36647_10_gram300_run16_eq : (box36647_10_gram300_run8.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a680656384865482549054605250619041312085a6865461524051a021)) = box36647_10_gram300_run16 := by decide +kernel

private def box36647_10_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram300_run16.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a6806563848654825490546052))).map Grid.toRows)
private def box36647_10_gram300_run24 : Option (Grid 11) := box36647_10_gram300_run24Rows.map Grid.ofRows
private theorem box36647_10_gram300_run24_eq : (box36647_10_gram300_run16.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a6806563848654825490546052)) = box36647_10_gram300_run24 := by decide +kernel

private def box36647_10_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram300_run24.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a3423160821080658654815443826372854282103210))).map Grid.toRows)
private def box36647_10_gram300_run32 : Option (Grid 11) := box36647_10_gram300_run32Rows.map Grid.ofRows
private theorem box36647_10_gram300_run32_eq : (box36647_10_gram300_run24.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a3423160821080658654815443826372854282103210)) = box36647_10_gram300_run32 := by decide +kernel

private def box36647_10_gram300_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram300_run32.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a34231608210))).map Grid.toRows)
private def box36647_10_gram300_run40 : Option (Grid 11) := box36647_10_gram300_run40Rows.map Grid.ofRows
private theorem box36647_10_gram300_run40_eq : (box36647_10_gram300_run32.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a34231608210)) = box36647_10_gram300_run40 := by decide +kernel

private def box36647_10_gram300_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram300_run40.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210))).map Grid.toRows)
private def box36647_10_gram300_run48 : Option (Grid 11) := box36647_10_gram300_run48Rows.map Grid.ofRows
private theorem box36647_10_gram300_run48_eq : (box36647_10_gram300_run40.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a5908580659854a0838542a3428210)) = box36647_10_gram300_run48 := by decide +kernel

private def box36647_10_gram300_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram300_run48.bind (run row36647Orientation.signs 4 0xa120a210a098a986))).map Grid.toRows)
private def box36647_10_gram300_run56 : Option (Grid 11) := box36647_10_gram300_run56Rows.map Grid.ofRows
private theorem box36647_10_gram300_run56_eq : (box36647_10_gram300_run48.bind (run row36647Orientation.signs 4 0xa120a210a098a986)) = box36647_10_gram300_run56 := by decide +kernel

private theorem box36647_10_gram300_run : box36647_10_gram299_left.bind (run row36647Orientation.signs 60 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a680656384865482549054605250619041312085a6865461524051a021502185a68654215485a6216586a461949154425143a821a6a465a26542659564) = box36647_10_gram300_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a680656384865482549054605250619041312085a6865461524051a021502185a68654215485a6216586a461949154425143a821a6a465a26542659564 box36647_10_gram300_run0_eq (run_from_eq row36647Orientation.signs 8 44 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a680656384865482549054605250619041312085a6865461524051a021502185a68654215485a6216586a46194 box36647_10_gram300_run8_eq (run_from_eq row36647Orientation.signs 8 36 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a680656384865482549054605250619041312085a6865461524051a021 box36647_10_gram300_run16_eq (run_from_eq row36647Orientation.signs 8 28 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a6806563848654825490546052 box36647_10_gram300_run24_eq (run_from_eq row36647Orientation.signs 8 20 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a3423160821080658654815443826372854282103210 box36647_10_gram300_run32_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a34231608210 box36647_10_gram300_run40_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a210a098a98686a5908580659854a0838542a3428210 box36647_10_gram300_run48_eq (box36647_10_gram300_run56_eq)))))))

def box36647_10_gram300 : Tree 11 := .close 60 0xa120a210a098a98686a5908580659854a0838542a3428210321043a885a681548542a342316082108065865481544382637285428210321085a681a680656384865482549054605250619041312085a6865461524051a021502185a68654215485a6216586a461949154425143a821a6a465a26542659564
private theorem box36647_10_gram300_checked : box36647_10_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram299_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram300_run (by decide +kernel)

private def box36647_10_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram299_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a64051865450626052867250626052506182a99854615285a921656194a9649854915485a621a6a465a26542659564))).map Grid.toRows)
private def box36647_10_gram301_run0 : Option (Grid 11) := box36647_10_gram301_run0Rows.map Grid.ofRows
private theorem box36647_10_gram301_run0_eq : (box36647_10_gram299_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a64051865450626052867250626052506182a99854615285a921656194a9649854915485a621a6a465a26542659564)) = box36647_10_gram301_run0 := by decide +kernel

private def box36647_10_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram301_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a64051865450626052867250626052506182a99854615285a921656194a964))).map Grid.toRows)
private def box36647_10_gram301_run8 : Option (Grid 11) := box36647_10_gram301_run8Rows.map Grid.ofRows
private theorem box36647_10_gram301_run8_eq : (box36647_10_gram301_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a64051865450626052867250626052506182a99854615285a921656194a964)) = box36647_10_gram301_run8 := by decide +kernel

private def box36647_10_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram301_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a64051865450626052867250626052))).map Grid.toRows)
private def box36647_10_gram301_run16 : Option (Grid 11) := box36647_10_gram301_run16Rows.map Grid.ofRows
private theorem box36647_10_gram301_run16_eq : (box36647_10_gram301_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a64051865450626052867250626052)) = box36647_10_gram301_run16 := by decide +kernel

private def box36647_10_gram301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram301_run16.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_10_gram301_run24 : Option (Grid 11) := box36647_10_gram301_run24Rows.map Grid.ofRows
private theorem box36647_10_gram301_run24_eq : (box36647_10_gram301_run16.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654)) = box36647_10_gram301_run24 := by decide +kernel

private theorem box36647_10_gram301_run : box36647_10_gram299_right.bind (run row36647Orientation.signs 32 0x85a6865485a6865485a6865485a6865485a64051865450626052867250626052506182a99854615285a921656194a9649854915485a621a6a465a26542659564) = box36647_10_gram301_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x85a6865485a6865485a6865485a6865485a64051865450626052867250626052506182a99854615285a921656194a9649854915485a621a6a465a26542659564 box36647_10_gram301_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x85a6865485a6865485a6865485a6865485a64051865450626052867250626052506182a99854615285a921656194a964 box36647_10_gram301_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x85a6865485a6865485a6865485a6865485a64051865450626052867250626052 box36647_10_gram301_run16_eq (box36647_10_gram301_run24_eq)))

private def box36647_10_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram301_run24 0 0 4 5 (17329054546778) false).map Grid.toRows)
private def box36647_10_gram301_left : Option (Grid 11) := box36647_10_gram301_leftRows.map Grid.ofRows
private theorem box36647_10_gram301_left_eq : splitChild? row36647Orientation.signs box36647_10_gram301_run24 0 0 4 5 (17329054546778) false = box36647_10_gram301_left := by decide +kernel

private def box36647_10_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram301_run24 0 0 4 5 (17329054546778) true).map Grid.toRows)
private def box36647_10_gram301_right : Option (Grid 11) := box36647_10_gram301_rightRows.map Grid.ofRows
private theorem box36647_10_gram301_right_eq : splitChild? row36647Orientation.signs box36647_10_gram301_run24 0 0 4 5 (17329054546778) true = box36647_10_gram301_right := by decide +kernel

private def box36647_10_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram301_left.bind (run row36647Orientation.signs 8 0x805450424081405185415021812082a981a6985481546154215480548542821085a681a621656194a964865491548054405185a6a465426580659564865481545062605242515041))).map Grid.toRows)
private def box36647_10_gram302_run0 : Option (Grid 11) := box36647_10_gram302_run0Rows.map Grid.ofRows
private theorem box36647_10_gram302_run0_eq : (box36647_10_gram301_left.bind (run row36647Orientation.signs 8 0x805450424081405185415021812082a981a6985481546154215480548542821085a681a621656194a964865491548054405185a6a465426580659564865481545062605242515041)) = box36647_10_gram302_run0 := by decide +kernel

private def box36647_10_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram302_run0.bind (run row36647Orientation.signs 8 0x805450424081405185415021812082a981a6985481546154215480548542821085a681a621656194a964865491548054405185a6a4654265))).map Grid.toRows)
private def box36647_10_gram302_run8 : Option (Grid 11) := box36647_10_gram302_run8Rows.map Grid.ofRows
private theorem box36647_10_gram302_run8_eq : (box36647_10_gram302_run0.bind (run row36647Orientation.signs 8 0x805450424081405185415021812082a981a6985481546154215480548542821085a681a621656194a964865491548054405185a6a4654265)) = box36647_10_gram302_run8 := by decide +kernel

private def box36647_10_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram302_run8.bind (run row36647Orientation.signs 8 0x805450424081405185415021812082a981a6985481546154215480548542821085a681a621656194))).map Grid.toRows)
private def box36647_10_gram302_run16 : Option (Grid 11) := box36647_10_gram302_run16Rows.map Grid.ofRows
private theorem box36647_10_gram302_run16_eq : (box36647_10_gram302_run8.bind (run row36647Orientation.signs 8 0x805450424081405185415021812082a981a6985481546154215480548542821085a681a621656194)) = box36647_10_gram302_run16 := by decide +kernel

private def box36647_10_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram302_run16.bind (run row36647Orientation.signs 8 0x805450424081405185415021812082a981a6985481546154))).map Grid.toRows)
private def box36647_10_gram302_run24 : Option (Grid 11) := box36647_10_gram302_run24Rows.map Grid.ofRows
private theorem box36647_10_gram302_run24_eq : (box36647_10_gram302_run16.bind (run row36647Orientation.signs 8 0x805450424081405185415021812082a981a6985481546154)) = box36647_10_gram302_run24 := by decide +kernel

private def box36647_10_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram302_run24.bind (run row36647Orientation.signs 4 0x8054504240814051))).map Grid.toRows)
private def box36647_10_gram302_run32 : Option (Grid 11) := box36647_10_gram302_run32Rows.map Grid.ofRows
private theorem box36647_10_gram302_run32_eq : (box36647_10_gram302_run24.bind (run row36647Orientation.signs 4 0x8054504240814051)) = box36647_10_gram302_run32 := by decide +kernel

private theorem box36647_10_gram302_run : box36647_10_gram301_left.bind (run row36647Orientation.signs 36 0x805450424081405185415021812082a981a6985481546154215480548542821085a681a621656194a964865491548054405185a6a465426580659564865481545062605242515041) = box36647_10_gram302_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x805450424081405185415021812082a981a6985481546154215480548542821085a681a621656194a964865491548054405185a6a465426580659564865481545062605242515041 box36647_10_gram302_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x805450424081405185415021812082a981a6985481546154215480548542821085a681a621656194a964865491548054405185a6a4654265 box36647_10_gram302_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x805450424081405185415021812082a981a6985481546154215480548542821085a681a621656194 box36647_10_gram302_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x805450424081405185415021812082a981a6985481546154 box36647_10_gram302_run24_eq (box36647_10_gram302_run32_eq))))

def box36647_10_gram302 : Tree 11 := .close 36 0x805450424081405185415021812082a981a6985481546154215480548542821085a681a621656194a964865491548054405185a6a465426580659564865481545062605242515041
private theorem box36647_10_gram302_checked : box36647_10_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram301_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram302_run (by decide +kernel)

private def box36647_10_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram301_right.bind (run row36647Orientation.signs 8 0x50848054504240814051854150218120821082a981a9985421548054a961506140518041502181a985a642656194a964956486549154815461542154a4524251))).map Grid.toRows)
private def box36647_10_gram303_run0 : Option (Grid 11) := box36647_10_gram303_run0Rows.map Grid.ofRows
private theorem box36647_10_gram303_run0_eq : (box36647_10_gram301_right.bind (run row36647Orientation.signs 8 0x50848054504240814051854150218120821082a981a9985421548054a961506140518041502181a985a642656194a964956486549154815461542154a4524251)) = box36647_10_gram303_run0 := by decide +kernel

private def box36647_10_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram303_run0.bind (run row36647Orientation.signs 8 0x50848054504240814051854150218120821082a981a9985421548054a961506140518041502181a985a642656194a964))).map Grid.toRows)
private def box36647_10_gram303_run8 : Option (Grid 11) := box36647_10_gram303_run8Rows.map Grid.ofRows
private theorem box36647_10_gram303_run8_eq : (box36647_10_gram303_run0.bind (run row36647Orientation.signs 8 0x50848054504240814051854150218120821082a981a9985421548054a961506140518041502181a985a642656194a964)) = box36647_10_gram303_run8 := by decide +kernel

private def box36647_10_gram303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram303_run8.bind (run row36647Orientation.signs 8 0x50848054504240814051854150218120821082a981a9985421548054a9615061))).map Grid.toRows)
private def box36647_10_gram303_run16 : Option (Grid 11) := box36647_10_gram303_run16Rows.map Grid.ofRows
private theorem box36647_10_gram303_run16_eq : (box36647_10_gram303_run8.bind (run row36647Orientation.signs 8 0x50848054504240814051854150218120821082a981a9985421548054a9615061)) = box36647_10_gram303_run16 := by decide +kernel

private def box36647_10_gram303_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram303_run16.bind (run row36647Orientation.signs 8 0x50848054504240814051854150218120))).map Grid.toRows)
private def box36647_10_gram303_run24 : Option (Grid 11) := box36647_10_gram303_run24Rows.map Grid.ofRows
private theorem box36647_10_gram303_run24_eq : (box36647_10_gram303_run16.bind (run row36647Orientation.signs 8 0x50848054504240814051854150218120)) = box36647_10_gram303_run24 := by decide +kernel

private theorem box36647_10_gram303_run : box36647_10_gram301_right.bind (run row36647Orientation.signs 32 0x50848054504240814051854150218120821082a981a9985421548054a961506140518041502181a985a642656194a964956486549154815461542154a4524251) = box36647_10_gram303_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x50848054504240814051854150218120821082a981a9985421548054a961506140518041502181a985a642656194a964956486549154815461542154a4524251 box36647_10_gram303_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x50848054504240814051854150218120821082a981a9985421548054a961506140518041502181a985a642656194a964 box36647_10_gram303_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x50848054504240814051854150218120821082a981a9985421548054a9615061 box36647_10_gram303_run16_eq (box36647_10_gram303_run24_eq)))

def box36647_10_gram303 : Tree 11 := .close 32 0x50848054504240814051854150218120821082a981a9985421548054a961506140518041502181a985a642656194a964956486549154815461542154a4524251
private theorem box36647_10_gram303_checked : box36647_10_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram301_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram303_run (by decide +kernel)

def box36647_10_gram301 : Tree 11 := .split 32 0x85a6865485a6865485a6865485a6865485a64051865450626052867250626052506182a99854615285a921656194a9649854915485a621a6a465a26542659564 4 5 (17329054546778) box36647_10_gram302 box36647_10_gram303
private theorem box36647_10_gram301_checked : box36647_10_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram299_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram301_run box36647_10_gram301_left_eq box36647_10_gram301_right_eq box36647_10_gram302_checked box36647_10_gram303_checked

def box36647_10_gram299 : Tree 11 := .split 4 0x6194915442a69564 5 6 (161370278254329) box36647_10_gram300 box36647_10_gram301
private theorem box36647_10_gram299_checked : box36647_10_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram291_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram299_run box36647_10_gram299_left_eq box36647_10_gram299_right_eq box36647_10_gram300_checked box36647_10_gram301_checked

def box36647_10_gram291 : Tree 11 := .split 1 0x8154 4 6 (-186420925855644) box36647_10_gram292 box36647_10_gram299
private theorem box36647_10_gram291_checked : box36647_10_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram283_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram291_run box36647_10_gram291_left_eq box36647_10_gram291_right_eq box36647_10_gram292_checked box36647_10_gram299_checked

def box36647_10_gram283 : Tree 11 := .split 3 0x82a686949864 4 5 (11066392646450) box36647_10_gram284 box36647_10_gram291
private theorem box36647_10_gram283_checked : box36647_10_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram282_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram283_run box36647_10_gram283_left_eq box36647_10_gram283_right_eq box36647_10_gram284_checked box36647_10_gram291_checked

private def box36647_10_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram282_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_10_gram304_run0 : Option (Grid 11) := box36647_10_gram304_run0Rows.map Grid.ofRows
private theorem box36647_10_gram304_run0_eq : (box36647_10_gram282_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_10_gram304_run0 := by decide +kernel

private theorem box36647_10_gram304_run : box36647_10_gram282_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_10_gram304_run0 :=
  box36647_10_gram304_run0_eq

private def box36647_10_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram304_run0 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram304_left : Option (Grid 11) := box36647_10_gram304_leftRows.map Grid.ofRows
private theorem box36647_10_gram304_left_eq : splitChild? row36647Orientation.signs box36647_10_gram304_run0 0 0 4 5 (11066392646450) false = box36647_10_gram304_left := by decide +kernel

private def box36647_10_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram304_run0 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram304_right : Option (Grid 11) := box36647_10_gram304_rightRows.map Grid.ofRows
private theorem box36647_10_gram304_right_eq : splitChild? row36647Orientation.signs box36647_10_gram304_run0 0 0 4 5 (11066392646450) true = box36647_10_gram304_right := by decide +kernel

private def box36647_10_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram304_left.bind (run row36647Orientation.signs 8 0x82a6215443a8a4654265915440515041))).map Grid.toRows)
private def box36647_10_gram305_run0 : Option (Grid 11) := box36647_10_gram305_run0Rows.map Grid.ofRows
private theorem box36647_10_gram305_run0_eq : (box36647_10_gram304_left.bind (run row36647Orientation.signs 8 0x82a6215443a8a4654265915440515041)) = box36647_10_gram305_run0 := by decide +kernel

private theorem box36647_10_gram305_run : box36647_10_gram304_left.bind (run row36647Orientation.signs 8 0x82a6215443a8a4654265915440515041) = box36647_10_gram305_run0 :=
  box36647_10_gram305_run0_eq

private def box36647_10_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram305_run0 0 0 4 6 (-161370278254331) false).map Grid.toRows)
private def box36647_10_gram305_left : Option (Grid 11) := box36647_10_gram305_leftRows.map Grid.ofRows
private theorem box36647_10_gram305_left_eq : splitChild? row36647Orientation.signs box36647_10_gram305_run0 0 0 4 6 (-161370278254331) false = box36647_10_gram305_left := by decide +kernel

private def box36647_10_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram305_run0 0 0 4 6 (-161370278254331) true).map Grid.toRows)
private def box36647_10_gram305_right : Option (Grid 11) := box36647_10_gram305_rightRows.map Grid.ofRows
private theorem box36647_10_gram305_right_eq : splitChild? row36647Orientation.signs box36647_10_gram305_run0 0 0 4 6 (-161370278254331) true = box36647_10_gram305_right := by decide +kernel

private def box36647_10_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram305_left.bind (run row36647Orientation.signs 5 0x85a686a4a46586946194))).map Grid.toRows)
private def box36647_10_gram306_run0 : Option (Grid 11) := box36647_10_gram306_run0Rows.map Grid.ofRows
private theorem box36647_10_gram306_run0_eq : (box36647_10_gram305_left.bind (run row36647Orientation.signs 5 0x85a686a4a46586946194)) = box36647_10_gram306_run0 := by decide +kernel

private theorem box36647_10_gram306_run : box36647_10_gram305_left.bind (run row36647Orientation.signs 5 0x85a686a4a46586946194) = box36647_10_gram306_run0 :=
  box36647_10_gram306_run0_eq

private def box36647_10_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram306_run0 0 0 5 6 (161370278254329) false).map Grid.toRows)
private def box36647_10_gram306_left : Option (Grid 11) := box36647_10_gram306_leftRows.map Grid.ofRows
private theorem box36647_10_gram306_left_eq : splitChild? row36647Orientation.signs box36647_10_gram306_run0 0 0 5 6 (161370278254329) false = box36647_10_gram306_left := by decide +kernel

private def box36647_10_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram306_run0 0 0 5 6 (161370278254329) true).map Grid.toRows)
private def box36647_10_gram306_right : Option (Grid 11) := box36647_10_gram306_rightRows.map Grid.ofRows
private theorem box36647_10_gram306_right_eq : splitChild? row36647Orientation.signs box36647_10_gram306_run0 0 0 5 6 (161370278254329) true = box36647_10_gram306_right := by decide +kernel

private def box36647_10_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram306_left.bind (run row36647Orientation.signs 8 0x82738720821082a980659854865481547083854232708760821085a6806586548154708360528742821085a692a682a686a48194a964925491548154805485a67495a465a2654265216580659564865450626052))).map Grid.toRows)
private def box36647_10_gram307_run0 : Option (Grid 11) := box36647_10_gram307_run0Rows.map Grid.ofRows
private theorem box36647_10_gram307_run0_eq : (box36647_10_gram306_left.bind (run row36647Orientation.signs 8 0x82738720821082a980659854865481547083854232708760821085a6806586548154708360528742821085a692a682a686a48194a964925491548154805485a67495a465a2654265216580659564865450626052)) = box36647_10_gram307_run0 := by decide +kernel

private def box36647_10_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram307_run0.bind (run row36647Orientation.signs 8 0x82738720821082a980659854865481547083854232708760821085a6806586548154708360528742821085a692a682a686a48194a964925491548154805485a67495a465))).map Grid.toRows)
private def box36647_10_gram307_run8 : Option (Grid 11) := box36647_10_gram307_run8Rows.map Grid.ofRows
private theorem box36647_10_gram307_run8_eq : (box36647_10_gram307_run0.bind (run row36647Orientation.signs 8 0x82738720821082a980659854865481547083854232708760821085a6806586548154708360528742821085a692a682a686a48194a964925491548154805485a67495a465)) = box36647_10_gram307_run8 := by decide +kernel

private def box36647_10_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram307_run8.bind (run row36647Orientation.signs 8 0x82738720821082a980659854865481547083854232708760821085a6806586548154708360528742821085a692a682a686a48194))).map Grid.toRows)
private def box36647_10_gram307_run16 : Option (Grid 11) := box36647_10_gram307_run16Rows.map Grid.ofRows
private theorem box36647_10_gram307_run16_eq : (box36647_10_gram307_run8.bind (run row36647Orientation.signs 8 0x82738720821082a980659854865481547083854232708760821085a6806586548154708360528742821085a692a682a686a48194)) = box36647_10_gram307_run16 := by decide +kernel

private def box36647_10_gram307_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram307_run16.bind (run row36647Orientation.signs 8 0x82738720821082a980659854865481547083854232708760821085a68065865481547083))).map Grid.toRows)
private def box36647_10_gram307_run24 : Option (Grid 11) := box36647_10_gram307_run24Rows.map Grid.ofRows
private theorem box36647_10_gram307_run24_eq : (box36647_10_gram307_run16.bind (run row36647Orientation.signs 8 0x82738720821082a980659854865481547083854232708760821085a68065865481547083)) = box36647_10_gram307_run24 := by decide +kernel

private def box36647_10_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram307_run24.bind (run row36647Orientation.signs 8 0x82738720821082a9806598548654815470838542))).map Grid.toRows)
private def box36647_10_gram307_run32 : Option (Grid 11) := box36647_10_gram307_run32Rows.map Grid.ofRows
private theorem box36647_10_gram307_run32_eq : (box36647_10_gram307_run24.bind (run row36647Orientation.signs 8 0x82738720821082a9806598548654815470838542)) = box36647_10_gram307_run32 := by decide +kernel

private def box36647_10_gram307_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram307_run32.bind (run row36647Orientation.signs 2 0x82738720))).map Grid.toRows)
private def box36647_10_gram307_run40 : Option (Grid 11) := box36647_10_gram307_run40Rows.map Grid.ofRows
private theorem box36647_10_gram307_run40_eq : (box36647_10_gram307_run32.bind (run row36647Orientation.signs 2 0x82738720)) = box36647_10_gram307_run40 := by decide +kernel

private theorem box36647_10_gram307_run : box36647_10_gram306_left.bind (run row36647Orientation.signs 42 0x82738720821082a980659854865481547083854232708760821085a6806586548154708360528742821085a692a682a686a48194a964925491548154805485a67495a465a2654265216580659564865450626052) = box36647_10_gram307_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x82738720821082a980659854865481547083854232708760821085a6806586548154708360528742821085a692a682a686a48194a964925491548154805485a67495a465a2654265216580659564865450626052 box36647_10_gram307_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x82738720821082a980659854865481547083854232708760821085a6806586548154708360528742821085a692a682a686a48194a964925491548154805485a67495a465 box36647_10_gram307_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x82738720821082a980659854865481547083854232708760821085a6806586548154708360528742821085a692a682a686a48194 box36647_10_gram307_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x82738720821082a980659854865481547083854232708760821085a68065865481547083 box36647_10_gram307_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x82738720821082a9806598548654815470838542 box36647_10_gram307_run32_eq (box36647_10_gram307_run40_eq)))))

def box36647_10_gram307 : Tree 11 := .close 42 0x82738720821082a980659854865481547083854232708760821085a6806586548154708360528742821085a692a682a686a48194a964925491548154805485a67495a465a2654265216580659564865450626052
private theorem box36647_10_gram307_checked : box36647_10_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram306_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram307_run (by decide +kernel)

private def box36647_10_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram306_right.bind (run row36647Orientation.signs 8 0xa982823032a1316082a9638498548654315480546372605285a692a676a5806586a46194a984a964925491545062a7526052a465a26542659564))).map Grid.toRows)
private def box36647_10_gram308_run0 : Option (Grid 11) := box36647_10_gram308_run0Rows.map Grid.ofRows
private theorem box36647_10_gram308_run0_eq : (box36647_10_gram306_right.bind (run row36647Orientation.signs 8 0xa982823032a1316082a9638498548654315480546372605285a692a676a5806586a46194a984a964925491545062a7526052a465a26542659564)) = box36647_10_gram308_run0 := by decide +kernel

private def box36647_10_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram308_run0.bind (run row36647Orientation.signs 8 0xa982823032a1316082a9638498548654315480546372605285a692a676a5806586a46194a984a9649254))).map Grid.toRows)
private def box36647_10_gram308_run8 : Option (Grid 11) := box36647_10_gram308_run8Rows.map Grid.ofRows
private theorem box36647_10_gram308_run8_eq : (box36647_10_gram308_run0.bind (run row36647Orientation.signs 8 0xa982823032a1316082a9638498548654315480546372605285a692a676a5806586a46194a984a9649254)) = box36647_10_gram308_run8 := by decide +kernel

private def box36647_10_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram308_run8.bind (run row36647Orientation.signs 8 0xa982823032a1316082a9638498548654315480546372605285a6))).map Grid.toRows)
private def box36647_10_gram308_run16 : Option (Grid 11) := box36647_10_gram308_run16Rows.map Grid.ofRows
private theorem box36647_10_gram308_run16_eq : (box36647_10_gram308_run8.bind (run row36647Orientation.signs 8 0xa982823032a1316082a9638498548654315480546372605285a6)) = box36647_10_gram308_run16 := by decide +kernel

private def box36647_10_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram308_run16.bind (run row36647Orientation.signs 5 0xa982823032a1316082a9))).map Grid.toRows)
private def box36647_10_gram308_run24 : Option (Grid 11) := box36647_10_gram308_run24Rows.map Grid.ofRows
private theorem box36647_10_gram308_run24_eq : (box36647_10_gram308_run16.bind (run row36647Orientation.signs 5 0xa982823032a1316082a9)) = box36647_10_gram308_run24 := by decide +kernel

private theorem box36647_10_gram308_run : box36647_10_gram306_right.bind (run row36647Orientation.signs 29 0xa982823032a1316082a9638498548654315480546372605285a692a676a5806586a46194a984a964925491545062a7526052a465a26542659564) = box36647_10_gram308_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa982823032a1316082a9638498548654315480546372605285a692a676a5806586a46194a984a964925491545062a7526052a465a26542659564 box36647_10_gram308_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa982823032a1316082a9638498548654315480546372605285a692a676a5806586a46194a984a9649254 box36647_10_gram308_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa982823032a1316082a9638498548654315480546372605285a6 box36647_10_gram308_run16_eq (box36647_10_gram308_run24_eq)))

def box36647_10_gram308 : Tree 11 := .close 29 0xa982823032a1316082a9638498548654315480546372605285a692a676a5806586a46194a984a964925491545062a7526052a465a26542659564
private theorem box36647_10_gram308_checked : box36647_10_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram306_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram308_run (by decide +kernel)

def box36647_10_gram306 : Tree 11 := .split 5 0x85a686a4a46586946194 5 6 (161370278254329) box36647_10_gram307 box36647_10_gram308
private theorem box36647_10_gram306_checked : box36647_10_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram305_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram306_run box36647_10_gram306_left_eq box36647_10_gram306_right_eq box36647_10_gram307_checked box36647_10_gram308_checked

private def box36647_10_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram305_right.bind (run row36647Orientation.signs 7 0x904142104052426586a461949864))).map Grid.toRows)
private def box36647_10_gram309_run0 : Option (Grid 11) := box36647_10_gram309_run0Rows.map Grid.ofRows
private theorem box36647_10_gram309_run0_eq : (box36647_10_gram305_right.bind (run row36647Orientation.signs 7 0x904142104052426586a461949864)) = box36647_10_gram309_run0 := by decide +kernel

private theorem box36647_10_gram309_run : box36647_10_gram305_right.bind (run row36647Orientation.signs 7 0x904142104052426586a461949864) = box36647_10_gram309_run0 :=
  box36647_10_gram309_run0_eq

private def box36647_10_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram309_run0 0 0 5 6 (161370278254329) false).map Grid.toRows)
private def box36647_10_gram309_left : Option (Grid 11) := box36647_10_gram309_leftRows.map Grid.ofRows
private theorem box36647_10_gram309_left_eq : splitChild? row36647Orientation.signs box36647_10_gram309_run0 0 0 5 6 (161370278254329) false = box36647_10_gram309_left := by decide +kernel

private def box36647_10_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram309_run0 0 0 5 6 (161370278254329) true).map Grid.toRows)
private def box36647_10_gram309_right : Option (Grid 11) := box36647_10_gram309_rightRows.map Grid.ofRows
private theorem box36647_10_gram309_right_eq : splitChild? row36647Orientation.signs box36647_10_gram309_run0 0 0 5 6 (161370278254329) true = box36647_10_gram309_right := by decide +kernel

private def box36647_10_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram309_left.bind (run row36647Orientation.signs 8 0xa210a098a08498549041854040a885a68096a06586a4a96491649854905461525042a061904185a6a465a2654265216595649164506261526052))).map Grid.toRows)
private def box36647_10_gram310_run0 : Option (Grid 11) := box36647_10_gram310_run0Rows.map Grid.ofRows
private theorem box36647_10_gram310_run0_eq : (box36647_10_gram309_left.bind (run row36647Orientation.signs 8 0xa210a098a08498549041854040a885a68096a06586a4a96491649854905461525042a061904185a6a465a2654265216595649164506261526052)) = box36647_10_gram310_run0 := by decide +kernel

private def box36647_10_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram310_run0.bind (run row36647Orientation.signs 8 0xa210a098a08498549041854040a885a68096a06586a4a96491649854905461525042a061904185a6a465))).map Grid.toRows)
private def box36647_10_gram310_run8 : Option (Grid 11) := box36647_10_gram310_run8Rows.map Grid.ofRows
private theorem box36647_10_gram310_run8_eq : (box36647_10_gram310_run0.bind (run row36647Orientation.signs 8 0xa210a098a08498549041854040a885a68096a06586a4a96491649854905461525042a061904185a6a465)) = box36647_10_gram310_run8 := by decide +kernel

private def box36647_10_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram310_run8.bind (run row36647Orientation.signs 8 0xa210a098a08498549041854040a885a68096a06586a4a9649164))).map Grid.toRows)
private def box36647_10_gram310_run16 : Option (Grid 11) := box36647_10_gram310_run16Rows.map Grid.ofRows
private theorem box36647_10_gram310_run16_eq : (box36647_10_gram310_run8.bind (run row36647Orientation.signs 8 0xa210a098a08498549041854040a885a68096a06586a4a9649164)) = box36647_10_gram310_run16 := by decide +kernel

private def box36647_10_gram310_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram310_run16.bind (run row36647Orientation.signs 5 0xa210a098a08498549041))).map Grid.toRows)
private def box36647_10_gram310_run24 : Option (Grid 11) := box36647_10_gram310_run24Rows.map Grid.ofRows
private theorem box36647_10_gram310_run24_eq : (box36647_10_gram310_run16.bind (run row36647Orientation.signs 5 0xa210a098a08498549041)) = box36647_10_gram310_run24 := by decide +kernel

private theorem box36647_10_gram310_run : box36647_10_gram309_left.bind (run row36647Orientation.signs 29 0xa210a098a08498549041854040a885a68096a06586a4a96491649854905461525042a061904185a6a465a2654265216595649164506261526052) = box36647_10_gram310_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa210a098a08498549041854040a885a68096a06586a4a96491649854905461525042a061904185a6a465a2654265216595649164506261526052 box36647_10_gram310_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa210a098a08498549041854040a885a68096a06586a4a96491649854905461525042a061904185a6a465 box36647_10_gram310_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa210a098a08498549041854040a885a68096a06586a4a9649164 box36647_10_gram310_run16_eq (box36647_10_gram310_run24_eq)))

def box36647_10_gram310 : Tree 11 := .close 29 0xa210a098a08498549041854040a885a68096a06586a4a96491649854905461525042a061904185a6a465a2654265216595649164506261526052
private theorem box36647_10_gram310_checked : box36647_10_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram309_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram310_run (by decide +kernel)

private def box36647_10_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram309_right.bind (run row36647Orientation.signs 8 0x90a8a065a08450849854905480545042421085a940a88096a06586a4a084a9649854905460524052504285a68096a4654265956450626052))).map Grid.toRows)
private def box36647_10_gram311_run0 : Option (Grid 11) := box36647_10_gram311_run0Rows.map Grid.ofRows
private theorem box36647_10_gram311_run0_eq : (box36647_10_gram309_right.bind (run row36647Orientation.signs 8 0x90a8a065a08450849854905480545042421085a940a88096a06586a4a084a9649854905460524052504285a68096a4654265956450626052)) = box36647_10_gram311_run0 := by decide +kernel

private def box36647_10_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram311_run0.bind (run row36647Orientation.signs 8 0x90a8a065a08450849854905480545042421085a940a88096a06586a4a084a9649854905460524052))).map Grid.toRows)
private def box36647_10_gram311_run8 : Option (Grid 11) := box36647_10_gram311_run8Rows.map Grid.ofRows
private theorem box36647_10_gram311_run8_eq : (box36647_10_gram311_run0.bind (run row36647Orientation.signs 8 0x90a8a065a08450849854905480545042421085a940a88096a06586a4a084a9649854905460524052)) = box36647_10_gram311_run8 := by decide +kernel

private def box36647_10_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram311_run8.bind (run row36647Orientation.signs 8 0x90a8a065a08450849854905480545042421085a940a88096))).map Grid.toRows)
private def box36647_10_gram311_run16 : Option (Grid 11) := box36647_10_gram311_run16Rows.map Grid.ofRows
private theorem box36647_10_gram311_run16_eq : (box36647_10_gram311_run8.bind (run row36647Orientation.signs 8 0x90a8a065a08450849854905480545042421085a940a88096)) = box36647_10_gram311_run16 := by decide +kernel

private def box36647_10_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram311_run16.bind (run row36647Orientation.signs 4 0x90a8a065a0845084))).map Grid.toRows)
private def box36647_10_gram311_run24 : Option (Grid 11) := box36647_10_gram311_run24Rows.map Grid.ofRows
private theorem box36647_10_gram311_run24_eq : (box36647_10_gram311_run16.bind (run row36647Orientation.signs 4 0x90a8a065a0845084)) = box36647_10_gram311_run24 := by decide +kernel

private theorem box36647_10_gram311_run : box36647_10_gram309_right.bind (run row36647Orientation.signs 28 0x90a8a065a08450849854905480545042421085a940a88096a06586a4a084a9649854905460524052504285a68096a4654265956450626052) = box36647_10_gram311_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x90a8a065a08450849854905480545042421085a940a88096a06586a4a084a9649854905460524052504285a68096a4654265956450626052 box36647_10_gram311_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x90a8a065a08450849854905480545042421085a940a88096a06586a4a084a9649854905460524052 box36647_10_gram311_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x90a8a065a08450849854905480545042421085a940a88096 box36647_10_gram311_run16_eq (box36647_10_gram311_run24_eq)))

def box36647_10_gram311 : Tree 11 := .close 28 0x90a8a065a08450849854905480545042421085a940a88096a06586a4a084a9649854905460524052504285a68096a4654265956450626052
private theorem box36647_10_gram311_checked : box36647_10_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram309_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram311_run (by decide +kernel)

def box36647_10_gram309 : Tree 11 := .split 7 0x904142104052426586a461949864 5 6 (161370278254329) box36647_10_gram310 box36647_10_gram311
private theorem box36647_10_gram309_checked : box36647_10_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram305_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram309_run box36647_10_gram309_left_eq box36647_10_gram309_right_eq box36647_10_gram310_checked box36647_10_gram311_checked

def box36647_10_gram305 : Tree 11 := .split 8 0x82a6215443a8a4654265915440515041 4 6 (-161370278254331) box36647_10_gram306 box36647_10_gram309
private theorem box36647_10_gram305_checked : box36647_10_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram304_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram305_run box36647_10_gram305_left_eq box36647_10_gram305_right_eq box36647_10_gram306_checked box36647_10_gram309_checked

private def box36647_10_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram304_right.bind (run row36647Orientation.signs 1 0x8154))).map Grid.toRows)
private def box36647_10_gram312_run0 : Option (Grid 11) := box36647_10_gram312_run0Rows.map Grid.ofRows
private theorem box36647_10_gram312_run0_eq : (box36647_10_gram304_right.bind (run row36647Orientation.signs 1 0x8154)) = box36647_10_gram312_run0 := by decide +kernel

private theorem box36647_10_gram312_run : box36647_10_gram304_right.bind (run row36647Orientation.signs 1 0x8154) = box36647_10_gram312_run0 :=
  box36647_10_gram312_run0_eq

private def box36647_10_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram312_run0 0 0 4 6 (-161370278254331) false).map Grid.toRows)
private def box36647_10_gram312_left : Option (Grid 11) := box36647_10_gram312_leftRows.map Grid.ofRows
private theorem box36647_10_gram312_left_eq : splitChild? row36647Orientation.signs box36647_10_gram312_run0 0 0 4 6 (-161370278254331) false = box36647_10_gram312_left := by decide +kernel

private def box36647_10_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram312_run0 0 0 4 6 (-161370278254331) true).map Grid.toRows)
private def box36647_10_gram312_right : Option (Grid 11) := box36647_10_gram312_rightRows.map Grid.ofRows
private theorem box36647_10_gram312_right_eq : splitChild? row36647Orientation.signs box36647_10_gram312_run0 0 0 4 6 (-161370278254331) true = box36647_10_gram312_right := by decide +kernel

private def box36647_10_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram312_left.bind (run row36647Orientation.signs 7 0x21a66194915482a6869495646154))).map Grid.toRows)
private def box36647_10_gram313_run0 : Option (Grid 11) := box36647_10_gram313_run0Rows.map Grid.ofRows
private theorem box36647_10_gram313_run0_eq : (box36647_10_gram312_left.bind (run row36647Orientation.signs 7 0x21a66194915482a6869495646154)) = box36647_10_gram313_run0 := by decide +kernel

private theorem box36647_10_gram313_run : box36647_10_gram312_left.bind (run row36647Orientation.signs 7 0x21a66194915482a6869495646154) = box36647_10_gram313_run0 :=
  box36647_10_gram313_run0_eq

private def box36647_10_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram313_run0 0 0 5 6 (161370278254329) false).map Grid.toRows)
private def box36647_10_gram313_left : Option (Grid 11) := box36647_10_gram313_leftRows.map Grid.ofRows
private theorem box36647_10_gram313_left_eq : splitChild? row36647Orientation.signs box36647_10_gram313_run0 0 0 5 6 (161370278254329) false = box36647_10_gram313_left := by decide +kernel

private def box36647_10_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram313_run0 0 0 5 6 (161370278254329) true).map Grid.toRows)
private def box36647_10_gram313_right : Option (Grid 11) := box36647_10_gram313_rightRows.map Grid.ofRows
private theorem box36647_10_gram313_right_eq : splitChild? row36647Orientation.signs box36647_10_gram313_run0 0 0 5 6 (161370278254329) true = box36647_10_gram313_right := by decide +kernel

private def box36647_10_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram313_left.bind (run row36647Orientation.signs 8 0x419090a840a8a08498548054a96190418041a0215021402185a681a6a16586a4a964916421546152425140515021a465a2654265216595646154))).map Grid.toRows)
private def box36647_10_gram314_run0 : Option (Grid 11) := box36647_10_gram314_run0Rows.map Grid.ofRows
private theorem box36647_10_gram314_run0_eq : (box36647_10_gram313_left.bind (run row36647Orientation.signs 8 0x419090a840a8a08498548054a96190418041a0215021402185a681a6a16586a4a964916421546152425140515021a465a2654265216595646154)) = box36647_10_gram314_run0 := by decide +kernel

private def box36647_10_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram314_run0.bind (run row36647Orientation.signs 8 0x419090a840a8a08498548054a96190418041a0215021402185a681a6a16586a4a9649164215461524251))).map Grid.toRows)
private def box36647_10_gram314_run8 : Option (Grid 11) := box36647_10_gram314_run8Rows.map Grid.ofRows
private theorem box36647_10_gram314_run8_eq : (box36647_10_gram314_run0.bind (run row36647Orientation.signs 8 0x419090a840a8a08498548054a96190418041a0215021402185a681a6a16586a4a9649164215461524251)) = box36647_10_gram314_run8 := by decide +kernel

private def box36647_10_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram314_run8.bind (run row36647Orientation.signs 8 0x419090a840a8a08498548054a96190418041a0215021402185a6))).map Grid.toRows)
private def box36647_10_gram314_run16 : Option (Grid 11) := box36647_10_gram314_run16Rows.map Grid.ofRows
private theorem box36647_10_gram314_run16_eq : (box36647_10_gram314_run8.bind (run row36647Orientation.signs 8 0x419090a840a8a08498548054a96190418041a0215021402185a6)) = box36647_10_gram314_run16 := by decide +kernel

private def box36647_10_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram314_run16.bind (run row36647Orientation.signs 5 0x419090a840a8a0849854))).map Grid.toRows)
private def box36647_10_gram314_run24 : Option (Grid 11) := box36647_10_gram314_run24Rows.map Grid.ofRows
private theorem box36647_10_gram314_run24_eq : (box36647_10_gram314_run16.bind (run row36647Orientation.signs 5 0x419090a840a8a0849854)) = box36647_10_gram314_run24 := by decide +kernel

private theorem box36647_10_gram314_run : box36647_10_gram313_left.bind (run row36647Orientation.signs 29 0x419090a840a8a08498548054a96190418041a0215021402185a681a6a16586a4a964916421546152425140515021a465a2654265216595646154) = box36647_10_gram314_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x419090a840a8a08498548054a96190418041a0215021402185a681a6a16586a4a964916421546152425140515021a465a2654265216595646154 box36647_10_gram314_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x419090a840a8a08498548054a96190418041a0215021402185a681a6a16586a4a9649164215461524251 box36647_10_gram314_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x419090a840a8a08498548054a96190418041a0215021402185a6 box36647_10_gram314_run16_eq (box36647_10_gram314_run24_eq)))

def box36647_10_gram314 : Tree 11 := .close 29 0x419090a840a8a08498548054a96190418041a0215021402185a681a6a16586a4a964916421546152425140515021a465a2654265216595646154
private theorem box36647_10_gram314_checked : box36647_10_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram313_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram314_run (by decide +kernel)

private def box36647_10_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram313_right.bind (run row36647Orientation.signs 8 0x21a0a120a083a34243828210321082a981a943a88054a321312032108095905440519041a021502131209854215485a6216586a46194a96491544251a465a265426521659564))).map Grid.toRows)
private def box36647_10_gram315_run0 : Option (Grid 11) := box36647_10_gram315_run0Rows.map Grid.ofRows
private theorem box36647_10_gram315_run0_eq : (box36647_10_gram313_right.bind (run row36647Orientation.signs 8 0x21a0a120a083a34243828210321082a981a943a88054a321312032108095905440519041a021502131209854215485a6216586a46194a96491544251a465a265426521659564)) = box36647_10_gram315_run0 := by decide +kernel

private def box36647_10_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram315_run0.bind (run row36647Orientation.signs 8 0x21a0a120a083a34243828210321082a981a943a88054a321312032108095905440519041a021502131209854215485a6216586a46194))).map Grid.toRows)
private def box36647_10_gram315_run8 : Option (Grid 11) := box36647_10_gram315_run8Rows.map Grid.ofRows
private theorem box36647_10_gram315_run8_eq : (box36647_10_gram315_run0.bind (run row36647Orientation.signs 8 0x21a0a120a083a34243828210321082a981a943a88054a321312032108095905440519041a021502131209854215485a6216586a46194)) = box36647_10_gram315_run8 := by decide +kernel

private def box36647_10_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram315_run8.bind (run row36647Orientation.signs 8 0x21a0a120a083a34243828210321082a981a943a88054a321312032108095905440519041a021))).map Grid.toRows)
private def box36647_10_gram315_run16 : Option (Grid 11) := box36647_10_gram315_run16Rows.map Grid.ofRows
private theorem box36647_10_gram315_run16_eq : (box36647_10_gram315_run8.bind (run row36647Orientation.signs 8 0x21a0a120a083a34243828210321082a981a943a88054a321312032108095905440519041a021)) = box36647_10_gram315_run16 := by decide +kernel

private def box36647_10_gram315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram315_run16.bind (run row36647Orientation.signs 8 0x21a0a120a083a34243828210321082a981a943a88054))).map Grid.toRows)
private def box36647_10_gram315_run24 : Option (Grid 11) := box36647_10_gram315_run24Rows.map Grid.ofRows
private theorem box36647_10_gram315_run24_eq : (box36647_10_gram315_run16.bind (run row36647Orientation.signs 8 0x21a0a120a083a34243828210321082a981a943a88054)) = box36647_10_gram315_run24 := by decide +kernel

private def box36647_10_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram315_run24.bind (run row36647Orientation.signs 3 0x21a0a120a083))).map Grid.toRows)
private def box36647_10_gram315_run32 : Option (Grid 11) := box36647_10_gram315_run32Rows.map Grid.ofRows
private theorem box36647_10_gram315_run32_eq : (box36647_10_gram315_run24.bind (run row36647Orientation.signs 3 0x21a0a120a083)) = box36647_10_gram315_run32 := by decide +kernel

private theorem box36647_10_gram315_run : box36647_10_gram313_right.bind (run row36647Orientation.signs 35 0x21a0a120a083a34243828210321082a981a943a88054a321312032108095905440519041a021502131209854215485a6216586a46194a96491544251a465a265426521659564) = box36647_10_gram315_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x21a0a120a083a34243828210321082a981a943a88054a321312032108095905440519041a021502131209854215485a6216586a46194a96491544251a465a265426521659564 box36647_10_gram315_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x21a0a120a083a34243828210321082a981a943a88054a321312032108095905440519041a021502131209854215485a6216586a46194 box36647_10_gram315_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x21a0a120a083a34243828210321082a981a943a88054a321312032108095905440519041a021 box36647_10_gram315_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x21a0a120a083a34243828210321082a981a943a88054 box36647_10_gram315_run24_eq (box36647_10_gram315_run32_eq))))

def box36647_10_gram315 : Tree 11 := .close 35 0x21a0a120a083a34243828210321082a981a943a88054a321312032108095905440519041a021502131209854215485a6216586a46194a96491544251a465a265426521659564
private theorem box36647_10_gram315_checked : box36647_10_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram313_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram315_run (by decide +kernel)

def box36647_10_gram313 : Tree 11 := .split 7 0x21a66194915482a6869495646154 5 6 (161370278254329) box36647_10_gram314 box36647_10_gram315
private theorem box36647_10_gram313_checked : box36647_10_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram312_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram313_run box36647_10_gram313_left_eq box36647_10_gram313_right_eq box36647_10_gram314_checked box36647_10_gram315_checked

private def box36647_10_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram312_right.bind (run row36647Orientation.signs 8 0x526464526542425121656194915421546152425142659564))).map Grid.toRows)
private def box36647_10_gram316_run0 : Option (Grid 11) := box36647_10_gram316_run0Rows.map Grid.ofRows
private theorem box36647_10_gram316_run0_eq : (box36647_10_gram312_right.bind (run row36647Orientation.signs 8 0x526464526542425121656194915421546152425142659564)) = box36647_10_gram316_run0 := by decide +kernel

private def box36647_10_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram316_run0.bind (run row36647Orientation.signs 4 0x5264645265424251))).map Grid.toRows)
private def box36647_10_gram316_run8 : Option (Grid 11) := box36647_10_gram316_run8Rows.map Grid.ofRows
private theorem box36647_10_gram316_run8_eq : (box36647_10_gram316_run0.bind (run row36647Orientation.signs 4 0x5264645265424251)) = box36647_10_gram316_run8 := by decide +kernel

private theorem box36647_10_gram316_run : box36647_10_gram312_right.bind (run row36647Orientation.signs 12 0x526464526542425121656194915421546152425142659564) = box36647_10_gram316_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x526464526542425121656194915421546152425142659564 box36647_10_gram316_run0_eq (box36647_10_gram316_run8_eq)

def box36647_10_gram316 : Tree 11 := .close 12 0x526464526542425121656194915421546152425142659564
private theorem box36647_10_gram316_checked : box36647_10_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram312_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram316_run (by decide +kernel)

def box36647_10_gram312 : Tree 11 := .split 1 0x8154 4 6 (-161370278254331) box36647_10_gram313 box36647_10_gram316
private theorem box36647_10_gram312_checked : box36647_10_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram304_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram312_run box36647_10_gram312_left_eq box36647_10_gram312_right_eq box36647_10_gram313_checked box36647_10_gram316_checked

def box36647_10_gram304 : Tree 11 := .split 1 0x42a6 4 5 (11066392646450) box36647_10_gram305 box36647_10_gram312
private theorem box36647_10_gram304_checked : box36647_10_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram282_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram304_run box36647_10_gram304_left_eq box36647_10_gram304_right_eq box36647_10_gram305_checked box36647_10_gram312_checked

def box36647_10_gram282 : Tree 11 := .split 1 0xa451 4 6 (-173895602054987) box36647_10_gram283 box36647_10_gram304
theorem box36647_10_gram282_checked : box36647_10_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram281_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram282_run box36647_10_gram282_left_eq box36647_10_gram282_right_eq box36647_10_gram283_checked box36647_10_gram304_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram787_run : box17503_4_gram763_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram763_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram763_right

private def box17503_4_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram763_right 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram787_left : Option (Grid 11) := box17503_4_gram787_leftRows.map Grid.ofRows
private theorem box17503_4_gram787_left_eq : splitChild? row17503Orientation.signs box17503_4_gram763_right 0 0 1 8 (171556306646228) false = box17503_4_gram787_left := by decide +kernel

private def box17503_4_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram763_right 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram787_right : Option (Grid 11) := box17503_4_gram787_rightRows.map Grid.ofRows
private theorem box17503_4_gram787_right_eq : splitChild? row17503Orientation.signs box17503_4_gram763_right 0 0 1 8 (171556306646228) true = box17503_4_gram787_right := by decide +kernel

private def box17503_4_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram787_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_4_gram788_run0 : Option (Grid 11) := box17503_4_gram788_run0Rows.map Grid.ofRows
private theorem box17503_4_gram788_run0_eq : (box17503_4_gram787_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_4_gram788_run0 := by decide +kernel

private theorem box17503_4_gram788_run : box17503_4_gram787_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_4_gram788_run0 :=
  box17503_4_gram788_run0_eq

private def box17503_4_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram788_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram788_left : Option (Grid 11) := box17503_4_gram788_leftRows.map Grid.ofRows
private theorem box17503_4_gram788_left_eq : splitChild? row17503Orientation.signs box17503_4_gram788_run0 0 0 1 10 (106655564436005) false = box17503_4_gram788_left := by decide +kernel

private def box17503_4_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram788_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram788_right : Option (Grid 11) := box17503_4_gram788_rightRows.map Grid.ofRows
private theorem box17503_4_gram788_right_eq : splitChild? row17503Orientation.signs box17503_4_gram788_run0 0 0 1 10 (106655564436005) true = box17503_4_gram788_right := by decide +kernel

private def box17503_4_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram788_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a1978184a082a021a0748071a8a087918387a1a25151a8918487a384a140a1a381a081a371))).map Grid.toRows)
private def box17503_4_gram789_run0 : Option (Grid 11) := box17503_4_gram789_run0Rows.map Grid.ofRows
private theorem box17503_4_gram789_run0_eq : (box17503_4_gram788_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a1978184a082a021a0748071a8a087918387a1a25151a8918487a384a140a1a381a081a371)) = box17503_4_gram789_run0 := by decide +kernel

private def box17503_4_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram789_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a1978184a082a021a0748071a8a087918387a1a251))).map Grid.toRows)
private def box17503_4_gram789_run8 : Option (Grid 11) := box17503_4_gram789_run8Rows.map Grid.ofRows
private theorem box17503_4_gram789_run8_eq : (box17503_4_gram789_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a1978184a082a021a0748071a8a087918387a1a251)) = box17503_4_gram789_run8 := by decide +kernel

private def box17503_4_gram789_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram789_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a1978184a0))).map Grid.toRows)
private def box17503_4_gram789_run16 : Option (Grid 11) := box17503_4_gram789_run16Rows.map Grid.ofRows
private theorem box17503_4_gram789_run16_eq : (box17503_4_gram789_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a1978184a0)) = box17503_4_gram789_run16 := by decide +kernel

private def box17503_4_gram789_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram789_run16.bind (run row17503Orientation.signs 2 0x21a99276))).map Grid.toRows)
private def box17503_4_gram789_run24 : Option (Grid 11) := box17503_4_gram789_run24Rows.map Grid.ofRows
private theorem box17503_4_gram789_run24_eq : (box17503_4_gram789_run16.bind (run row17503Orientation.signs 2 0x21a99276)) = box17503_4_gram789_run24 := by decide +kernel

private theorem box17503_4_gram789_run : box17503_4_gram788_left.bind (run row17503Orientation.signs 26 0x21a99276a28572859184a97475a174a1978184a082a021a0748071a8a087918387a1a25151a8918487a384a140a1a381a081a371) = box17503_4_gram789_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a99276a28572859184a97475a174a1978184a082a021a0748071a8a087918387a1a25151a8918487a384a140a1a381a081a371 box17503_4_gram789_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a99276a28572859184a97475a174a1978184a082a021a0748071a8a087918387a1a251 box17503_4_gram789_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a99276a28572859184a97475a174a1978184a0 box17503_4_gram789_run16_eq (box17503_4_gram789_run24_eq)))

def box17503_4_gram789 : Tree 11 := .close 26 0x21a99276a28572859184a97475a174a1978184a082a021a0748071a8a087918387a1a25151a8918487a384a140a1a381a081a371
private theorem box17503_4_gram789_checked : box17503_4_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram788_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram789_run (by decide +kernel)

private def box17503_4_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram788_right.bind (run row17503Orientation.signs 8 0xa192913292a1a92121a0321021a99276a2857285a97475a174a1978182a0a28571a4745182a075a8a087918387a154a19381a25151a851a4918487a384a1a381a371))).map Grid.toRows)
private def box17503_4_gram790_run0 : Option (Grid 11) := box17503_4_gram790_run0Rows.map Grid.ofRows
private theorem box17503_4_gram790_run0_eq : (box17503_4_gram788_right.bind (run row17503Orientation.signs 8 0xa192913292a1a92121a0321021a99276a2857285a97475a174a1978182a0a28571a4745182a075a8a087918387a154a19381a25151a851a4918487a384a1a381a371)) = box17503_4_gram790_run0 := by decide +kernel

private def box17503_4_gram790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram790_run0.bind (run row17503Orientation.signs 8 0xa192913292a1a92121a0321021a99276a2857285a97475a174a1978182a0a28571a4745182a075a8a087918387a154a19381))).map Grid.toRows)
private def box17503_4_gram790_run8 : Option (Grid 11) := box17503_4_gram790_run8Rows.map Grid.ofRows
private theorem box17503_4_gram790_run8_eq : (box17503_4_gram790_run0.bind (run row17503Orientation.signs 8 0xa192913292a1a92121a0321021a99276a2857285a97475a174a1978182a0a28571a4745182a075a8a087918387a154a19381)) = box17503_4_gram790_run8 := by decide +kernel

private def box17503_4_gram790_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram790_run8.bind (run row17503Orientation.signs 8 0xa192913292a1a92121a0321021a99276a2857285a97475a174a1978182a0a28571a4))).map Grid.toRows)
private def box17503_4_gram790_run16 : Option (Grid 11) := box17503_4_gram790_run16Rows.map Grid.ofRows
private theorem box17503_4_gram790_run16_eq : (box17503_4_gram790_run8.bind (run row17503Orientation.signs 8 0xa192913292a1a92121a0321021a99276a2857285a97475a174a1978182a0a28571a4)) = box17503_4_gram790_run16 := by decide +kernel

private def box17503_4_gram790_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram790_run16.bind (run row17503Orientation.signs 8 0xa192913292a1a92121a0321021a99276a285))).map Grid.toRows)
private def box17503_4_gram790_run24 : Option (Grid 11) := box17503_4_gram790_run24Rows.map Grid.ofRows
private theorem box17503_4_gram790_run24_eq : (box17503_4_gram790_run16.bind (run row17503Orientation.signs 8 0xa192913292a1a92121a0321021a99276a285)) = box17503_4_gram790_run24 := by decide +kernel

private def box17503_4_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram790_run24.bind (run row17503Orientation.signs 1 0xa192))).map Grid.toRows)
private def box17503_4_gram790_run32 : Option (Grid 11) := box17503_4_gram790_run32Rows.map Grid.ofRows
private theorem box17503_4_gram790_run32_eq : (box17503_4_gram790_run24.bind (run row17503Orientation.signs 1 0xa192)) = box17503_4_gram790_run32 := by decide +kernel

private theorem box17503_4_gram790_run : box17503_4_gram788_right.bind (run row17503Orientation.signs 33 0xa192913292a1a92121a0321021a99276a2857285a97475a174a1978182a0a28571a4745182a075a8a087918387a154a19381a25151a851a4918487a384a1a381a371) = box17503_4_gram790_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa192913292a1a92121a0321021a99276a2857285a97475a174a1978182a0a28571a4745182a075a8a087918387a154a19381a25151a851a4918487a384a1a381a371 box17503_4_gram790_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa192913292a1a92121a0321021a99276a2857285a97475a174a1978182a0a28571a4745182a075a8a087918387a154a19381 box17503_4_gram790_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa192913292a1a92121a0321021a99276a2857285a97475a174a1978182a0a28571a4 box17503_4_gram790_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa192913292a1a92121a0321021a99276a285 box17503_4_gram790_run24_eq (box17503_4_gram790_run32_eq))))

def box17503_4_gram790 : Tree 11 := .close 33 0xa192913292a1a92121a0321021a99276a2857285a97475a174a1978182a0a28571a4745182a075a8a087918387a154a19381a25151a851a4918487a384a1a381a371
private theorem box17503_4_gram790_checked : box17503_4_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram788_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram790_run (by decide +kernel)

def box17503_4_gram788 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (106655564436005) box17503_4_gram789 box17503_4_gram790
private theorem box17503_4_gram788_checked : box17503_4_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram787_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram788_run box17503_4_gram788_left_eq box17503_4_gram788_right_eq box17503_4_gram789_checked box17503_4_gram790_checked

private def box17503_4_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram787_right.bind (run row17503Orientation.signs 7 0x918393819183438184a184318031))).map Grid.toRows)
private def box17503_4_gram791_run0 : Option (Grid 11) := box17503_4_gram791_run0Rows.map Grid.ofRows
private theorem box17503_4_gram791_run0_eq : (box17503_4_gram787_right.bind (run row17503Orientation.signs 7 0x918393819183438184a184318031)) = box17503_4_gram791_run0 := by decide +kernel

private theorem box17503_4_gram791_run : box17503_4_gram787_right.bind (run row17503Orientation.signs 7 0x918393819183438184a184318031) = box17503_4_gram791_run0 :=
  box17503_4_gram791_run0_eq

private def box17503_4_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram791_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram791_left : Option (Grid 11) := box17503_4_gram791_leftRows.map Grid.ofRows
private theorem box17503_4_gram791_left_eq : splitChild? row17503Orientation.signs box17503_4_gram791_run0 0 0 1 10 (106655564436005) false = box17503_4_gram791_left := by decide +kernel

private def box17503_4_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram791_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram791_right : Option (Grid 11) := box17503_4_gram791_rightRows.map Grid.ofRows
private theorem box17503_4_gram791_right_eq : splitChild? row17503Orientation.signs box17503_4_gram791_run0 0 0 1 10 (106655564436005) true = box17503_4_gram791_right := by decide +kernel

private def box17503_4_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram791_left.bind (run row17503Orientation.signs 8 0x64a797a474a171a4745187a575a154a151a89183a083a3819381))).map Grid.toRows)
private def box17503_4_gram792_run0 : Option (Grid 11) := box17503_4_gram792_run0Rows.map Grid.ofRows
private theorem box17503_4_gram792_run0_eq : (box17503_4_gram791_left.bind (run row17503Orientation.signs 8 0x64a797a474a171a4745187a575a154a151a89183a083a3819381)) = box17503_4_gram792_run0 := by decide +kernel

private def box17503_4_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram792_run0.bind (run row17503Orientation.signs 5 0x64a797a474a171a47451))).map Grid.toRows)
private def box17503_4_gram792_run8 : Option (Grid 11) := box17503_4_gram792_run8Rows.map Grid.ofRows
private theorem box17503_4_gram792_run8_eq : (box17503_4_gram792_run0.bind (run row17503Orientation.signs 5 0x64a797a474a171a47451)) = box17503_4_gram792_run8 := by decide +kernel

private theorem box17503_4_gram792_run : box17503_4_gram791_left.bind (run row17503Orientation.signs 13 0x64a797a474a171a4745187a575a154a151a89183a083a3819381) = box17503_4_gram792_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x64a797a474a171a4745187a575a154a151a89183a083a3819381 box17503_4_gram792_run0_eq (box17503_4_gram792_run8_eq)

private def box17503_4_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram792_run8 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram792_left : Option (Grid 11) := box17503_4_gram792_leftRows.map Grid.ofRows
private theorem box17503_4_gram792_left_eq : splitChild? row17503Orientation.signs box17503_4_gram792_run8 0 0 8 10 (-55391853107821) false = box17503_4_gram792_left := by decide +kernel

private def box17503_4_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram792_run8 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram792_right : Option (Grid 11) := box17503_4_gram792_rightRows.map Grid.ofRows
private theorem box17503_4_gram792_right_eq : splitChild? row17503Orientation.signs box17503_4_gram792_run8 0 0 8 10 (-55391853107821) true = box17503_4_gram792_right := by decide +kernel

private def box17503_4_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram792_left.bind (run row17503Orientation.signs 5 0x9276725175a1a25151a8))).map Grid.toRows)
private def box17503_4_gram793_run0 : Option (Grid 11) := box17503_4_gram793_run0Rows.map Grid.ofRows
private theorem box17503_4_gram793_run0_eq : (box17503_4_gram792_left.bind (run row17503Orientation.signs 5 0x9276725175a1a25151a8)) = box17503_4_gram793_run0 := by decide +kernel

private theorem box17503_4_gram793_run : box17503_4_gram792_left.bind (run row17503Orientation.signs 5 0x9276725175a1a25151a8) = box17503_4_gram793_run0 :=
  box17503_4_gram793_run0_eq

private def box17503_4_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram793_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram793_left : Option (Grid 11) := box17503_4_gram793_leftRows.map Grid.ofRows
private theorem box17503_4_gram793_left_eq : splitChild? row17503Orientation.signs box17503_4_gram793_run0 0 0 1 8 (183961682953278) false = box17503_4_gram793_left := by decide +kernel

private def box17503_4_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram793_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram793_right : Option (Grid 11) := box17503_4_gram793_rightRows.map Grid.ofRows
private theorem box17503_4_gram793_right_eq : splitChild? row17503Orientation.signs box17503_4_gram793_run0 0 0 1 8 (183961682953278) true = box17503_4_gram793_right := by decide +kernel

private def box17503_4_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram793_left.bind (run row17503Orientation.signs 8 0x80949062605240816571903175a850a8a0876194918487a184a1a0818031))).map Grid.toRows)
private def box17503_4_gram794_run0 : Option (Grid 11) := box17503_4_gram794_run0Rows.map Grid.ofRows
private theorem box17503_4_gram794_run0_eq : (box17503_4_gram793_left.bind (run row17503Orientation.signs 8 0x80949062605240816571903175a850a8a0876194918487a184a1a0818031)) = box17503_4_gram794_run0 := by decide +kernel

private def box17503_4_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram794_run0.bind (run row17503Orientation.signs 7 0x80949062605240816571903175a8))).map Grid.toRows)
private def box17503_4_gram794_run8 : Option (Grid 11) := box17503_4_gram794_run8Rows.map Grid.ofRows
private theorem box17503_4_gram794_run8_eq : (box17503_4_gram794_run0.bind (run row17503Orientation.signs 7 0x80949062605240816571903175a8)) = box17503_4_gram794_run8 := by decide +kernel

private theorem box17503_4_gram794_run : box17503_4_gram793_left.bind (run row17503Orientation.signs 15 0x80949062605240816571903175a850a8a0876194918487a184a1a0818031) = box17503_4_gram794_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x80949062605240816571903175a850a8a0876194918487a184a1a0818031 box17503_4_gram794_run0_eq (box17503_4_gram794_run8_eq)

def box17503_4_gram794 : Tree 11 := .close 15 0x80949062605240816571903175a850a8a0876194918487a184a1a0818031
private theorem box17503_4_gram794_checked : box17503_4_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram793_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram794_run (by decide +kernel)

private def box17503_4_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram793_right.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954397a154a19381438172514251a94182a021a053a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram795_run0 : Option (Grid 11) := box17503_4_gram795_run0Rows.map Grid.ofRows
private theorem box17503_4_gram795_run0_eq : (box17503_4_gram793_right.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954397a154a19381438172514251a94182a021a053a851a89184918384a1a3819381a0818031)) = box17503_4_gram795_run0 := by decide +kernel

private def box17503_4_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram795_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954397a154a19381438172514251a94182a021a053a8))).map Grid.toRows)
private def box17503_4_gram795_run8 : Option (Grid 11) := box17503_4_gram795_run8Rows.map Grid.ofRows
private theorem box17503_4_gram795_run8_eq : (box17503_4_gram795_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954397a154a19381438172514251a94182a021a053a8)) = box17503_4_gram795_run8 := by decide +kernel

private def box17503_4_gram795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram795_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954397a154a1))).map Grid.toRows)
private def box17503_4_gram795_run16 : Option (Grid 11) := box17503_4_gram795_run16Rows.map Grid.ofRows
private theorem box17503_4_gram795_run16_eq : (box17503_4_gram795_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954397a154a1)) = box17503_4_gram795_run16 := by decide +kernel

private def box17503_4_gram795_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram795_run16.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_4_gram795_run24 : Option (Grid 11) := box17503_4_gram795_run24Rows.map Grid.ofRows
private theorem box17503_4_gram795_run24_eq : (box17503_4_gram795_run16.bind (run row17503Orientation.signs 1 0x4298)) = box17503_4_gram795_run24 := by decide +kernel

private theorem box17503_4_gram795_run : box17503_4_gram793_right.bind (run row17503Orientation.signs 25 0x429842a772969276a2859285954397a154a19381438172514251a94182a021a053a851a89184918384a1a3819381a0818031) = box17503_4_gram795_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x429842a772969276a2859285954397a154a19381438172514251a94182a021a053a851a89184918384a1a3819381a0818031 box17503_4_gram795_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x429842a772969276a2859285954397a154a19381438172514251a94182a021a053a8 box17503_4_gram795_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x429842a772969276a2859285954397a154a1 box17503_4_gram795_run16_eq (box17503_4_gram795_run24_eq)))

def box17503_4_gram795 : Tree 11 := .close 25 0x429842a772969276a2859285954397a154a19381438172514251a94182a021a053a851a89184918384a1a3819381a0818031
private theorem box17503_4_gram795_checked : box17503_4_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram793_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram795_run (by decide +kernel)

def box17503_4_gram793 : Tree 11 := .split 5 0x9276725175a1a25151a8 1 8 (183961682953278) box17503_4_gram794 box17503_4_gram795
private theorem box17503_4_gram793_checked : box17503_4_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram792_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram793_run box17503_4_gram793_left_eq box17503_4_gram793_right_eq box17503_4_gram794_checked box17503_4_gram795_checked

private def box17503_4_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram792_right.bind (run row17503Orientation.signs 8 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a042969276a2857285918392a19381a94182a021a0a2859183938182a0918375a19381a25175a851a8a087918487a184a1a081))).map Grid.toRows)
private def box17503_4_gram796_run0 : Option (Grid 11) := box17503_4_gram796_run0Rows.map Grid.ofRows
private theorem box17503_4_gram796_run0_eq : (box17503_4_gram792_right.bind (run row17503Orientation.signs 8 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a042969276a2857285918392a19381a94182a021a0a2859183938182a0918375a19381a25175a851a8a087918487a184a1a081)) = box17503_4_gram796_run0 := by decide +kernel

private def box17503_4_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram796_run0.bind (run row17503Orientation.signs 8 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a042969276a2857285918392a19381a94182a021a0a2859183938182a0918375a19381))).map Grid.toRows)
private def box17503_4_gram796_run8 : Option (Grid 11) := box17503_4_gram796_run8Rows.map Grid.ofRows
private theorem box17503_4_gram796_run8_eq : (box17503_4_gram796_run0.bind (run row17503Orientation.signs 8 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a042969276a2857285918392a19381a94182a021a0a2859183938182a0918375a19381)) = box17503_4_gram796_run8 := by decide +kernel

private def box17503_4_gram796_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram796_run8.bind (run row17503Orientation.signs 8 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a042969276a2857285918392a19381a94182a0))).map Grid.toRows)
private def box17503_4_gram796_run16 : Option (Grid 11) := box17503_4_gram796_run16Rows.map Grid.ofRows
private theorem box17503_4_gram796_run16_eq : (box17503_4_gram796_run8.bind (run row17503Orientation.signs 8 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a042969276a2857285918392a19381a94182a0)) = box17503_4_gram796_run16 := by decide +kernel

private def box17503_4_gram796_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram796_run16.bind (run row17503Orientation.signs 8 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a04296))).map Grid.toRows)
private def box17503_4_gram796_run24 : Option (Grid 11) := box17503_4_gram796_run24Rows.map Grid.ofRows
private theorem box17503_4_gram796_run24_eq : (box17503_4_gram796_run16.bind (run row17503Orientation.signs 8 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a04296)) = box17503_4_gram796_run24 := by decide +kernel

private def box17503_4_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram796_run24.bind (run row17503Orientation.signs 8 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2))).map Grid.toRows)
private def box17503_4_gram796_run32 : Option (Grid 11) := box17503_4_gram796_run32Rows.map Grid.ofRows
private theorem box17503_4_gram796_run32_eq : (box17503_4_gram796_run24.bind (run row17503Orientation.signs 8 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2)) = box17503_4_gram796_run32 := by decide +kernel

private def box17503_4_gram796_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram796_run32.bind (run row17503Orientation.signs 8 0x934242a1a2919381a941a92121a03210))).map Grid.toRows)
private def box17503_4_gram796_run40 : Option (Grid 11) := box17503_4_gram796_run40Rows.map Grid.ofRows
private theorem box17503_4_gram796_run40_eq : (box17503_4_gram796_run32.bind (run row17503Orientation.signs 8 0x934242a1a2919381a941a92121a03210)) = box17503_4_gram796_run40 := by decide +kernel

private theorem box17503_4_gram796_run : box17503_4_gram792_right.bind (run row17503Orientation.signs 48 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a042969276a2857285918392a19381a94182a021a0a2859183938182a0918375a19381a25175a851a8a087918487a184a1a081) = box17503_4_gram796_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a042969276a2857285918392a19381a94182a021a0a2859183938182a0918375a19381a25175a851a8a087918487a184a1a081 box17503_4_gram796_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a042969276a2857285918392a19381a94182a021a0a2859183938182a0918375a19381 box17503_4_gram796_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a042969276a2857285918392a19381a94182a0 box17503_4_gram796_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a04296 box17503_4_gram796_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2 box17503_4_gram796_run32_eq (box17503_4_gram796_run40_eq)))))

def box17503_4_gram796 : Tree 11 := .close 48 0x934242a1a2919381a941a92121a0321021a942969276a28572858294a97491a2976292a142a172514251a94121a042969276a2857285918392a19381a94182a021a0a2859183938182a0918375a19381a25175a851a8a087918487a184a1a081
private theorem box17503_4_gram796_checked : box17503_4_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram792_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram796_run (by decide +kernel)

def box17503_4_gram792 : Tree 11 := .split 13 0x64a797a474a171a4745187a575a154a151a89183a083a3819381 8 10 (-55391853107821) box17503_4_gram793 box17503_4_gram796
private theorem box17503_4_gram792_checked : box17503_4_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram791_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram792_run box17503_4_gram792_left_eq box17503_4_gram792_right_eq box17503_4_gram793_checked box17503_4_gram796_checked

private def box17503_4_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram791_right.bind (run row17503Orientation.signs 8 0x918364a774a1938171a491839381745187a575a154a151a891a451a4))).map Grid.toRows)
private def box17503_4_gram797_run0 : Option (Grid 11) := box17503_4_gram797_run0Rows.map Grid.ofRows
private theorem box17503_4_gram797_run0_eq : (box17503_4_gram791_right.bind (run row17503Orientation.signs 8 0x918364a774a1938171a491839381745187a575a154a151a891a451a4)) = box17503_4_gram797_run0 := by decide +kernel

private def box17503_4_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram797_run0.bind (run row17503Orientation.signs 6 0x918364a774a1938171a49183))).map Grid.toRows)
private def box17503_4_gram797_run8 : Option (Grid 11) := box17503_4_gram797_run8Rows.map Grid.ofRows
private theorem box17503_4_gram797_run8_eq : (box17503_4_gram797_run0.bind (run row17503Orientation.signs 6 0x918364a774a1938171a49183)) = box17503_4_gram797_run8 := by decide +kernel

private theorem box17503_4_gram797_run : box17503_4_gram791_right.bind (run row17503Orientation.signs 14 0x918364a774a1938171a491839381745187a575a154a151a891a451a4) = box17503_4_gram797_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x918364a774a1938171a491839381745187a575a154a151a891a451a4 box17503_4_gram797_run0_eq (box17503_4_gram797_run8_eq)

private def box17503_4_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram797_run8 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram797_left : Option (Grid 11) := box17503_4_gram797_leftRows.map Grid.ofRows
private theorem box17503_4_gram797_left_eq : splitChild? row17503Orientation.signs box17503_4_gram797_run8 0 0 8 10 (-55391853107821) false = box17503_4_gram797_left := by decide +kernel

private def box17503_4_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram797_run8 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram797_right : Option (Grid 11) := box17503_4_gram797_rightRows.map Grid.ofRows
private theorem box17503_4_gram797_right_eq : splitChild? row17503Orientation.signs box17503_4_gram797_run8 0 0 8 10 (-55391853107821) true = box17503_4_gram797_right := by decide +kernel

private def box17503_4_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram797_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_4_gram798_run0 : Option (Grid 11) := box17503_4_gram798_run0Rows.map Grid.ofRows
private theorem box17503_4_gram798_run0_eq : (box17503_4_gram797_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_4_gram798_run0 := by decide +kernel

private theorem box17503_4_gram798_run : box17503_4_gram797_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_4_gram798_run0 :=
  box17503_4_gram798_run0_eq

private def box17503_4_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram798_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram798_left : Option (Grid 11) := box17503_4_gram798_leftRows.map Grid.ofRows
private theorem box17503_4_gram798_left_eq : splitChild? row17503Orientation.signs box17503_4_gram798_run0 0 0 1 8 (183961682953278) false = box17503_4_gram798_left := by decide +kernel

private def box17503_4_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram798_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram798_right : Option (Grid 11) := box17503_4_gram798_rightRows.map Grid.ofRows
private theorem box17503_4_gram798_right_eq : splitChild? row17503Orientation.signs box17503_4_gram798_run0 0 0 1 8 (183961682953278) true = box17503_4_gram798_right := by decide +kernel

private def box17503_4_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram798_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a28592859084918395439062605275a154a193814381408165717251a941903182a0215075a853a851a850a861949184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram799_run0 : Option (Grid 11) := box17503_4_gram799_run0Rows.map Grid.ofRows
private theorem box17503_4_gram799_run0_eq : (box17503_4_gram798_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a28592859084918395439062605275a154a193814381408165717251a941903182a0215075a853a851a850a861949184918387a184a1a3819381a0818031)) = box17503_4_gram799_run0 := by decide +kernel

private def box17503_4_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram799_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a28592859084918395439062605275a154a193814381408165717251a941903182a0215075a853a851a850a86194))).map Grid.toRows)
private def box17503_4_gram799_run8 : Option (Grid 11) := box17503_4_gram799_run8Rows.map Grid.ofRows
private theorem box17503_4_gram799_run8_eq : (box17503_4_gram799_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a28592859084918395439062605275a154a193814381408165717251a941903182a0215075a853a851a850a86194)) = box17503_4_gram799_run8 := by decide +kernel

private def box17503_4_gram799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram799_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a28592859084918395439062605275a154a193814381408165717251a941))).map Grid.toRows)
private def box17503_4_gram799_run16 : Option (Grid 11) := box17503_4_gram799_run16Rows.map Grid.ofRows
private theorem box17503_4_gram799_run16_eq : (box17503_4_gram799_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a28592859084918395439062605275a154a193814381408165717251a941)) = box17503_4_gram799_run16 := by decide +kernel

private def box17503_4_gram799_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram799_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a285928590849183954390626052))).map Grid.toRows)
private def box17503_4_gram799_run24 : Option (Grid 11) := box17503_4_gram799_run24Rows.map Grid.ofRows
private theorem box17503_4_gram799_run24_eq : (box17503_4_gram799_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a285928590849183954390626052)) = box17503_4_gram799_run24 := by decide +kernel

private def box17503_4_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram799_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0a92021a972969276a985))).map Grid.toRows)
private def box17503_4_gram799_run32 : Option (Grid 11) := box17503_4_gram799_run32Rows.map Grid.ofRows
private theorem box17503_4_gram799_run32_eq : (box17503_4_gram799_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0a92021a972969276a985)) = box17503_4_gram799_run32 := by decide +kernel

private def box17503_4_gram799_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram799_run32.bind (run row17503Orientation.signs 5 0x976297a192a1a2517251))).map Grid.toRows)
private def box17503_4_gram799_run40 : Option (Grid 11) := box17503_4_gram799_run40Rows.map Grid.ofRows
private theorem box17503_4_gram799_run40_eq : (box17503_4_gram799_run32.bind (run row17503Orientation.signs 5 0x976297a192a1a2517251)) = box17503_4_gram799_run40 := by decide +kernel

private theorem box17503_4_gram799_run : box17503_4_gram798_left.bind (run row17503Orientation.signs 45 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a28592859084918395439062605275a154a193814381408165717251a941903182a0215075a853a851a850a861949184918387a184a1a3819381a0818031) = box17503_4_gram799_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a28592859084918395439062605275a154a193814381408165717251a941903182a0215075a853a851a850a861949184918387a184a1a3819381a0818031 box17503_4_gram799_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a28592859084918395439062605275a154a193814381408165717251a941903182a0215075a853a851a850a86194 box17503_4_gram799_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a28592859084918395439062605275a154a193814381408165717251a941 box17503_4_gram799_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a285928590849183954390626052 box17503_4_gram799_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a1a2517251a941a92121a0a92021a972969276a985 box17503_4_gram799_run32_eq (box17503_4_gram799_run40_eq)))))

def box17503_4_gram799 : Tree 11 := .close 45 0x976297a192a1a2517251a941a92121a0a92021a972969276a9859785a28592859084918395439062605275a154a193814381408165717251a941903182a0215075a853a851a850a861949184918387a184a1a3819381a0818031
private theorem box17503_4_gram799_checked : box17503_4_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram798_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram799_run (by decide +kernel)

private def box17503_4_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram798_right.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a093a8a985a285954375a154a193814381a94182a053a891a851a884a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram800_run0 : Option (Grid 11) := box17503_4_gram800_run0Rows.map Grid.ofRows
private theorem box17503_4_gram800_run0_eq : (box17503_4_gram798_right.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a093a8a985a285954375a154a193814381a94182a053a891a851a884a1a381a0818031)) = box17503_4_gram800_run0 := by decide +kernel

private def box17503_4_gram800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram800_run0.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a093a8a985a285954375a154a193814381a941))).map Grid.toRows)
private def box17503_4_gram800_run8 : Option (Grid 11) := box17503_4_gram800_run8Rows.map Grid.ofRows
private theorem box17503_4_gram800_run8_eq : (box17503_4_gram800_run0.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a093a8a985a285954375a154a193814381a941)) = box17503_4_gram800_run8 := by decide +kernel

private def box17503_4_gram800_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram800_run8.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a093a8))).map Grid.toRows)
private def box17503_4_gram800_run16 : Option (Grid 11) := box17503_4_gram800_run16Rows.map Grid.ofRows
private theorem box17503_4_gram800_run16_eq : (box17503_4_gram800_run8.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a093a8)) = box17503_4_gram800_run16 := by decide +kernel

private theorem box17503_4_gram800_run : box17503_4_gram798_right.bind (run row17503Orientation.signs 24 0x9276928597a49543725182a021a093a8a985a285954375a154a193814381a94182a053a891a851a884a1a381a0818031) = box17503_4_gram800_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9276928597a49543725182a021a093a8a985a285954375a154a193814381a94182a053a891a851a884a1a381a0818031 box17503_4_gram800_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9276928597a49543725182a021a093a8a985a285954375a154a193814381a941 box17503_4_gram800_run8_eq (box17503_4_gram800_run16_eq))

def box17503_4_gram800 : Tree 11 := .close 24 0x9276928597a49543725182a021a093a8a985a285954375a154a193814381a94182a053a891a851a884a1a381a0818031
private theorem box17503_4_gram800_checked : box17503_4_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram798_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram800_run (by decide +kernel)

def box17503_4_gram798 : Tree 11 := .split 2 0xa25151a8 1 8 (183961682953278) box17503_4_gram799 box17503_4_gram800
private theorem box17503_4_gram798_checked : box17503_4_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram797_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram798_run box17503_4_gram798_left_eq box17503_4_gram798_right_eq box17503_4_gram799_checked box17503_4_gram800_checked

private def box17503_4_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram797_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_4_gram801_run0 : Option (Grid 11) := box17503_4_gram801_run0Rows.map Grid.ofRows
private theorem box17503_4_gram801_run0_eq : (box17503_4_gram797_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_4_gram801_run0 := by decide +kernel

private theorem box17503_4_gram801_run : box17503_4_gram797_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_4_gram801_run0 :=
  box17503_4_gram801_run0_eq

private def box17503_4_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram801_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram801_left : Option (Grid 11) := box17503_4_gram801_leftRows.map Grid.ofRows
private theorem box17503_4_gram801_left_eq : splitChild? row17503Orientation.signs box17503_4_gram801_run0 0 0 1 8 (183961682953278) false = box17503_4_gram801_left := by decide +kernel

private def box17503_4_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram801_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram801_right : Option (Grid 11) := box17503_4_gram801_rightRows.map Grid.ofRows
private theorem box17503_4_gram801_right_eq : splitChild? row17503Orientation.signs box17503_4_gram801_run0 0 0 1 8 (183961682953278) true = box17503_4_gram801_right := by decide +kernel

private def box17503_4_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram801_left.bind (run row17503Orientation.signs 8 0x21a72197729692769785a2859285954375a154a193814381725182a0215075a853a851a850a8a0879184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram802_run0 : Option (Grid 11) := box17503_4_gram802_run0Rows.map Grid.ofRows
private theorem box17503_4_gram802_run0_eq : (box17503_4_gram801_left.bind (run row17503Orientation.signs 8 0x21a72197729692769785a2859285954375a154a193814381725182a0215075a853a851a850a8a0879184918387a184a1a3819381a0818031)) = box17503_4_gram802_run0 := by decide +kernel

private def box17503_4_gram802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram802_run0.bind (run row17503Orientation.signs 8 0x21a72197729692769785a2859285954375a154a193814381725182a0215075a853a851a850a8a087))).map Grid.toRows)
private def box17503_4_gram802_run8 : Option (Grid 11) := box17503_4_gram802_run8Rows.map Grid.ofRows
private theorem box17503_4_gram802_run8_eq : (box17503_4_gram802_run0.bind (run row17503Orientation.signs 8 0x21a72197729692769785a2859285954375a154a193814381725182a0215075a853a851a850a8a087)) = box17503_4_gram802_run8 := by decide +kernel

private def box17503_4_gram802_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram802_run8.bind (run row17503Orientation.signs 8 0x21a72197729692769785a2859285954375a154a193814381))).map Grid.toRows)
private def box17503_4_gram802_run16 : Option (Grid 11) := box17503_4_gram802_run16Rows.map Grid.ofRows
private theorem box17503_4_gram802_run16_eq : (box17503_4_gram802_run8.bind (run row17503Orientation.signs 8 0x21a72197729692769785a2859285954375a154a193814381)) = box17503_4_gram802_run16 := by decide +kernel

private def box17503_4_gram802_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram802_run16.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_4_gram802_run24 : Option (Grid 11) := box17503_4_gram802_run24Rows.map Grid.ofRows
private theorem box17503_4_gram802_run24_eq : (box17503_4_gram802_run16.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_4_gram802_run24 := by decide +kernel

private theorem box17503_4_gram802_run : box17503_4_gram801_left.bind (run row17503Orientation.signs 28 0x21a72197729692769785a2859285954375a154a193814381725182a0215075a853a851a850a8a0879184918387a184a1a3819381a0818031) = box17503_4_gram802_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a72197729692769785a2859285954375a154a193814381725182a0215075a853a851a850a8a0879184918387a184a1a3819381a0818031 box17503_4_gram802_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a72197729692769785a2859285954375a154a193814381725182a0215075a853a851a850a8a087 box17503_4_gram802_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a72197729692769785a2859285954375a154a193814381 box17503_4_gram802_run16_eq (box17503_4_gram802_run24_eq)))

def box17503_4_gram802 : Tree 11 := .close 28 0x21a72197729692769785a2859285954375a154a193814381725182a0215075a853a851a850a8a0879184918387a184a1a3819381a0818031
private theorem box17503_4_gram802_checked : box17503_4_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram801_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram802_run (by decide +kernel)

private def box17503_4_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram801_right.bind (run row17503Orientation.signs 8 0x92769285954397a17251a94182a021a093a8a285918375a154a19381a94182a053a851a89184918384a1a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram803_run0 : Option (Grid 11) := box17503_4_gram803_run0Rows.map Grid.ofRows
private theorem box17503_4_gram803_run0_eq : (box17503_4_gram801_right.bind (run row17503Orientation.signs 8 0x92769285954397a17251a94182a021a093a8a285918375a154a19381a94182a053a851a89184918384a1a3814381a0818031)) = box17503_4_gram803_run0 := by decide +kernel

private def box17503_4_gram803_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram803_run0.bind (run row17503Orientation.signs 8 0x92769285954397a17251a94182a021a093a8a285918375a154a19381a94182a053a8))).map Grid.toRows)
private def box17503_4_gram803_run8 : Option (Grid 11) := box17503_4_gram803_run8Rows.map Grid.ofRows
private theorem box17503_4_gram803_run8_eq : (box17503_4_gram803_run0.bind (run row17503Orientation.signs 8 0x92769285954397a17251a94182a021a093a8a285918375a154a19381a94182a053a8)) = box17503_4_gram803_run8 := by decide +kernel

private def box17503_4_gram803_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram803_run8.bind (run row17503Orientation.signs 8 0x92769285954397a17251a94182a021a093a8))).map Grid.toRows)
private def box17503_4_gram803_run16 : Option (Grid 11) := box17503_4_gram803_run16Rows.map Grid.ofRows
private theorem box17503_4_gram803_run16_eq : (box17503_4_gram803_run8.bind (run row17503Orientation.signs 8 0x92769285954397a17251a94182a021a093a8)) = box17503_4_gram803_run16 := by decide +kernel

private def box17503_4_gram803_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram803_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_4_gram803_run24 : Option (Grid 11) := box17503_4_gram803_run24Rows.map Grid.ofRows
private theorem box17503_4_gram803_run24_eq : (box17503_4_gram803_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_4_gram803_run24 := by decide +kernel

private theorem box17503_4_gram803_run : box17503_4_gram801_right.bind (run row17503Orientation.signs 25 0x92769285954397a17251a94182a021a093a8a285918375a154a19381a94182a053a851a89184918384a1a3814381a0818031) = box17503_4_gram803_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x92769285954397a17251a94182a021a093a8a285918375a154a19381a94182a053a851a89184918384a1a3814381a0818031 box17503_4_gram803_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x92769285954397a17251a94182a021a093a8a285918375a154a19381a94182a053a8 box17503_4_gram803_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x92769285954397a17251a94182a021a093a8 box17503_4_gram803_run16_eq (box17503_4_gram803_run24_eq)))

def box17503_4_gram803 : Tree 11 := .close 25 0x92769285954397a17251a94182a021a093a8a285918375a154a19381a94182a053a851a89184918384a1a3814381a0818031
private theorem box17503_4_gram803_checked : box17503_4_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram801_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram803_run (by decide +kernel)

def box17503_4_gram801 : Tree 11 := .split 2 0xa25151a8 1 8 (183961682953278) box17503_4_gram802 box17503_4_gram803
private theorem box17503_4_gram801_checked : box17503_4_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram797_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram801_run box17503_4_gram801_left_eq box17503_4_gram801_right_eq box17503_4_gram802_checked box17503_4_gram803_checked

def box17503_4_gram797 : Tree 11 := .split 14 0x918364a774a1938171a491839381745187a575a154a151a891a451a4 8 10 (-55391853107821) box17503_4_gram798 box17503_4_gram801
private theorem box17503_4_gram797_checked : box17503_4_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram791_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram797_run box17503_4_gram797_left_eq box17503_4_gram797_right_eq box17503_4_gram798_checked box17503_4_gram801_checked

def box17503_4_gram791 : Tree 11 := .split 7 0x918393819183438184a184318031 1 10 (106655564436005) box17503_4_gram792 box17503_4_gram797
private theorem box17503_4_gram791_checked : box17503_4_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram787_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram791_run box17503_4_gram791_left_eq box17503_4_gram791_right_eq box17503_4_gram792_checked box17503_4_gram797_checked

def box17503_4_gram787 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram788 box17503_4_gram791
theorem box17503_4_gram787_checked : box17503_4_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram763_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram787_run box17503_4_gram787_left_eq box17503_4_gram787_right_eq box17503_4_gram788_checked box17503_4_gram791_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

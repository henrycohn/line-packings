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
private theorem box17503_4_gram876_run : box17503_4_gram875_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram875_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram875_left

private def box17503_4_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram875_left 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram876_left : Option (Grid 11) := box17503_4_gram876_leftRows.map Grid.ofRows
private theorem box17503_4_gram876_left_eq : splitChild? row17503Orientation.signs box17503_4_gram875_left 0 0 1 10 (119471492268051) false = box17503_4_gram876_left := by decide +kernel

private def box17503_4_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram875_left 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram876_right : Option (Grid 11) := box17503_4_gram876_rightRows.map Grid.ofRows
private theorem box17503_4_gram876_right_eq : splitChild? row17503Orientation.signs box17503_4_gram875_left 0 0 1 10 (119471492268051) true = box17503_4_gram876_right := by decide +kernel

private theorem box17503_4_gram877_run : box17503_4_gram876_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram876_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram876_left

private def box17503_4_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram876_left 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram877_left : Option (Grid 11) := box17503_4_gram877_leftRows.map Grid.ofRows
private theorem box17503_4_gram877_left_eq : splitChild? row17503Orientation.signs box17503_4_gram876_left 0 0 1 8 (171556306646228) false = box17503_4_gram877_left := by decide +kernel

private def box17503_4_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram876_left 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram877_right : Option (Grid 11) := box17503_4_gram877_rightRows.map Grid.ofRows
private theorem box17503_4_gram877_right_eq : splitChild? row17503Orientation.signs box17503_4_gram876_left 0 0 1 8 (171556306646228) true = box17503_4_gram877_right := by decide +kernel

private def box17503_4_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram877_left.bind (run row17503Orientation.signs 5 0xa08187a3a083a3818031))).map Grid.toRows)
private def box17503_4_gram878_run0 : Option (Grid 11) := box17503_4_gram878_run0Rows.map Grid.ofRows
private theorem box17503_4_gram878_run0_eq : (box17503_4_gram877_left.bind (run row17503Orientation.signs 5 0xa08187a3a083a3818031)) = box17503_4_gram878_run0 := by decide +kernel

private theorem box17503_4_gram878_run : box17503_4_gram877_left.bind (run row17503Orientation.signs 5 0xa08187a3a083a3818031) = box17503_4_gram878_run0 :=
  box17503_4_gram878_run0_eq

private def box17503_4_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram878_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram878_left : Option (Grid 11) := box17503_4_gram878_leftRows.map Grid.ofRows
private theorem box17503_4_gram878_left_eq : splitChild? row17503Orientation.signs box17503_4_gram878_run0 0 0 1 10 (106655564436005) false = box17503_4_gram878_left := by decide +kernel

private def box17503_4_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram878_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram878_right : Option (Grid 11) := box17503_4_gram878_rightRows.map Grid.ofRows
private theorem box17503_4_gram878_right_eq : splitChild? row17503Orientation.signs box17503_4_gram878_run0 0 0 1 10 (106655564436005) true = box17503_4_gram878_right := by decide +kernel

private def box17503_4_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram878_left.bind (run row17503Orientation.signs 8 0x927692859781957182a0a250723075a871a851a850a8a187a087918470838173807387a184a1))).map Grid.toRows)
private def box17503_4_gram879_run0 : Option (Grid 11) := box17503_4_gram879_run0Rows.map Grid.ofRows
private theorem box17503_4_gram879_run0_eq : (box17503_4_gram878_left.bind (run row17503Orientation.signs 8 0x927692859781957182a0a250723075a871a851a850a8a187a087918470838173807387a184a1)) = box17503_4_gram879_run0 := by decide +kernel

private def box17503_4_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram879_run0.bind (run row17503Orientation.signs 8 0x927692859781957182a0a250723075a871a851a850a8))).map Grid.toRows)
private def box17503_4_gram879_run8 : Option (Grid 11) := box17503_4_gram879_run8Rows.map Grid.ofRows
private theorem box17503_4_gram879_run8_eq : (box17503_4_gram879_run0.bind (run row17503Orientation.signs 8 0x927692859781957182a0a250723075a871a851a850a8)) = box17503_4_gram879_run8 := by decide +kernel

private def box17503_4_gram879_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram879_run8.bind (run row17503Orientation.signs 3 0x927692859781))).map Grid.toRows)
private def box17503_4_gram879_run16 : Option (Grid 11) := box17503_4_gram879_run16Rows.map Grid.ofRows
private theorem box17503_4_gram879_run16_eq : (box17503_4_gram879_run8.bind (run row17503Orientation.signs 3 0x927692859781)) = box17503_4_gram879_run16 := by decide +kernel

private theorem box17503_4_gram879_run : box17503_4_gram878_left.bind (run row17503Orientation.signs 19 0x927692859781957182a0a250723075a871a851a850a8a187a087918470838173807387a184a1) = box17503_4_gram879_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927692859781957182a0a250723075a871a851a850a8a187a087918470838173807387a184a1 box17503_4_gram879_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927692859781957182a0a250723075a871a851a850a8 box17503_4_gram879_run8_eq (box17503_4_gram879_run16_eq))

def box17503_4_gram879 : Tree 11 := .close 19 0x927692859781957182a0a250723075a871a851a850a8a187a087918470838173807387a184a1
private theorem box17503_4_gram879_checked : box17503_4_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram878_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram879_run (by decide +kernel)

private def box17503_4_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram878_right.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781745184a082a021a071a85187a087918387a175a154a19381a25151a851a4918487a384a140a1a371a041))).map Grid.toRows)
private def box17503_4_gram880_run0 : Option (Grid 11) := box17503_4_gram880_run0Rows.map Grid.ofRows
private theorem box17503_4_gram880_run0_eq : (box17503_4_gram878_right.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781745184a082a021a071a85187a087918387a175a154a19381a25151a851a4918487a384a140a1a371a041)) = box17503_4_gram880_run0 := by decide +kernel

private def box17503_4_gram880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram880_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781745184a082a021a071a85187a087918387a175a154a19381a251))).map Grid.toRows)
private def box17503_4_gram880_run8 : Option (Grid 11) := box17503_4_gram880_run8Rows.map Grid.ofRows
private theorem box17503_4_gram880_run8_eq : (box17503_4_gram880_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781745184a082a021a071a85187a087918387a175a154a19381a251)) = box17503_4_gram880_run8 := by decide +kernel

private def box17503_4_gram880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram880_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781745184a082a021a071a8))).map Grid.toRows)
private def box17503_4_gram880_run16 : Option (Grid 11) := box17503_4_gram880_run16Rows.map Grid.ofRows
private theorem box17503_4_gram880_run16_eq : (box17503_4_gram880_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781745184a082a021a071a8)) = box17503_4_gram880_run16 := by decide +kernel

private def box17503_4_gram880_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram880_run16.bind (run row17503Orientation.signs 6 0x21a99276a28572859184a974))).map Grid.toRows)
private def box17503_4_gram880_run24 : Option (Grid 11) := box17503_4_gram880_run24Rows.map Grid.ofRows
private theorem box17503_4_gram880_run24_eq : (box17503_4_gram880_run16.bind (run row17503Orientation.signs 6 0x21a99276a28572859184a974)) = box17503_4_gram880_run24 := by decide +kernel

private theorem box17503_4_gram880_run : box17503_4_gram878_right.bind (run row17503Orientation.signs 30 0x21a99276a28572859184a97475a174a19781745184a082a021a071a85187a087918387a175a154a19381a25151a851a4918487a384a140a1a371a041) = box17503_4_gram880_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a99276a28572859184a97475a174a19781745184a082a021a071a85187a087918387a175a154a19381a25151a851a4918487a384a140a1a371a041 box17503_4_gram880_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a99276a28572859184a97475a174a19781745184a082a021a071a85187a087918387a175a154a19381a251 box17503_4_gram880_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a99276a28572859184a97475a174a19781745184a082a021a071a8 box17503_4_gram880_run16_eq (box17503_4_gram880_run24_eq)))

def box17503_4_gram880 : Tree 11 := .close 30 0x21a99276a28572859184a97475a174a19781745184a082a021a071a85187a087918387a175a154a19381a25151a851a4918487a384a140a1a371a041
private theorem box17503_4_gram880_checked : box17503_4_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram878_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram880_run (by decide +kernel)

def box17503_4_gram878 : Tree 11 := .split 5 0xa08187a3a083a3818031 1 10 (106655564436005) box17503_4_gram879 box17503_4_gram880
private theorem box17503_4_gram878_checked : box17503_4_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram877_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram878_run box17503_4_gram878_left_eq box17503_4_gram878_right_eq box17503_4_gram879_checked box17503_4_gram880_checked

private def box17503_4_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram877_right.bind (run row17503Orientation.signs 8 0xa08151a891849183a08384a1a38184318031))).map Grid.toRows)
private def box17503_4_gram881_run0 : Option (Grid 11) := box17503_4_gram881_run0Rows.map Grid.ofRows
private theorem box17503_4_gram881_run0_eq : (box17503_4_gram877_right.bind (run row17503Orientation.signs 8 0xa08151a891849183a08384a1a38184318031)) = box17503_4_gram881_run0 := by decide +kernel

private def box17503_4_gram881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram881_run0.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_4_gram881_run8 : Option (Grid 11) := box17503_4_gram881_run8Rows.map Grid.ofRows
private theorem box17503_4_gram881_run8_eq : (box17503_4_gram881_run0.bind (run row17503Orientation.signs 1 0xa081)) = box17503_4_gram881_run8 := by decide +kernel

private theorem box17503_4_gram881_run : box17503_4_gram877_right.bind (run row17503Orientation.signs 9 0xa08151a891849183a08384a1a38184318031) = box17503_4_gram881_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa08151a891849183a08384a1a38184318031 box17503_4_gram881_run0_eq (box17503_4_gram881_run8_eq)

private def box17503_4_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram881_run8 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram881_left : Option (Grid 11) := box17503_4_gram881_leftRows.map Grid.ofRows
private theorem box17503_4_gram881_left_eq : splitChild? row17503Orientation.signs box17503_4_gram881_run8 0 0 1 10 (106655564436005) false = box17503_4_gram881_left := by decide +kernel

private def box17503_4_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram881_run8 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram881_right : Option (Grid 11) := box17503_4_gram881_rightRows.map Grid.ofRows
private theorem box17503_4_gram881_right_eq : splitChild? row17503Orientation.signs box17503_4_gram881_run8 0 0 1 10 (106655564436005) true = box17503_4_gram881_right := by decide +kernel

private def box17503_4_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram881_left.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a94171a850a864a75187a08771a4918387a175a174a193817451903175a851a8918487a3918384a154a1a3819381a081a371))).map Grid.toRows)
private def box17503_4_gram882_run0 : Option (Grid 11) := box17503_4_gram882_run0Rows.map Grid.ofRows
private theorem box17503_4_gram882_run0_eq : (box17503_4_gram881_left.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a94171a850a864a75187a08771a4918387a175a174a193817451903175a851a8918487a3918384a154a1a3819381a081a371)) = box17503_4_gram882_run0 := by decide +kernel

private def box17503_4_gram882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram882_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a94171a850a864a75187a08771a4918387a175a174a193817451903175a851a89184))).map Grid.toRows)
private def box17503_4_gram882_run8 : Option (Grid 11) := box17503_4_gram882_run8Rows.map Grid.ofRows
private theorem box17503_4_gram882_run8_eq : (box17503_4_gram882_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a94171a850a864a75187a08771a4918387a175a174a193817451903175a851a89184)) = box17503_4_gram882_run8 := by decide +kernel

private def box17503_4_gram882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram882_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a94171a850a864a75187a08771a4918387a1))).map Grid.toRows)
private def box17503_4_gram882_run16 : Option (Grid 11) := box17503_4_gram882_run16Rows.map Grid.ofRows
private theorem box17503_4_gram882_run16_eq : (box17503_4_gram882_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a94171a850a864a75187a08771a4918387a1)) = box17503_4_gram882_run16 := by decide +kernel

private def box17503_4_gram882_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram882_run16.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a941))).map Grid.toRows)
private def box17503_4_gram882_run24 : Option (Grid 11) := box17503_4_gram882_run24Rows.map Grid.ofRows
private theorem box17503_4_gram882_run24_eq : (box17503_4_gram882_run16.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a941)) = box17503_4_gram882_run24 := by decide +kernel

private def box17503_4_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram882_run24.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a1))).map Grid.toRows)
private def box17503_4_gram882_run32 : Option (Grid 11) := box17503_4_gram882_run32Rows.map Grid.ofRows
private theorem box17503_4_gram882_run32_eq : (box17503_4_gram882_run24.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a1)) = box17503_4_gram882_run32 := by decide +kernel

private def box17503_4_gram882_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram882_run32.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a16571))).map Grid.toRows)
private def box17503_4_gram882_run40 : Option (Grid 11) := box17503_4_gram882_run40Rows.map Grid.ofRows
private theorem box17503_4_gram882_run40_eq : (box17503_4_gram882_run32.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a16571)) = box17503_4_gram882_run40 := by decide +kernel

private def box17503_4_gram882_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram882_run40.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a8))).map Grid.toRows)
private def box17503_4_gram882_run48 : Option (Grid 11) := box17503_4_gram882_run48Rows.map Grid.ofRows
private theorem box17503_4_gram882_run48_eq : (box17503_4_gram882_run40.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a291a04191a0a980a94090a8)) = box17503_4_gram882_run48 := by decide +kernel

private def box17503_4_gram882_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram882_run48.bind (run row17503Orientation.signs 3 0x905295a192a1))).map Grid.toRows)
private def box17503_4_gram882_run56 : Option (Grid 11) := box17503_4_gram882_run56Rows.map Grid.ofRows
private theorem box17503_4_gram882_run56_eq : (box17503_4_gram882_run48.bind (run row17503Orientation.signs 3 0x905295a192a1)) = box17503_4_gram882_run56 := by decide +kernel

private theorem box17503_4_gram882_run : box17503_4_gram881_left.bind (run row17503Orientation.signs 59 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a94171a850a864a75187a08771a4918387a175a174a193817451903175a851a8918487a3918384a154a1a3819381a081a371) = box17503_4_gram882_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a94171a850a864a75187a08771a4918387a175a174a193817451903175a851a8918487a3918384a154a1a3819381a081a371 box17503_4_gram882_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a94171a850a864a75187a08771a4918387a175a174a193817451903175a851a89184 box17503_4_gram882_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a94171a850a864a75187a08771a4918387a1 box17503_4_gram882_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a941 box17503_4_gram882_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a1 box17503_4_gram882_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a16571 box17503_4_gram882_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x905295a192a190a150a1a291a04191a0a980a94090a8 box17503_4_gram882_run48_eq (box17503_4_gram882_run56_eq)))))))

def box17503_4_gram882 : Tree 11 := .close 59 0x905295a192a190a150a1a291a04191a0a980a94090a840989276a28572859062605275a1657182a097a8518792766194a974918397a175a174a140a197819381a2517251a94171a850a864a75187a08771a4918387a175a174a193817451903175a851a8918487a3918384a154a1a3819381a081a371
private theorem box17503_4_gram882_checked : box17503_4_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram881_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram882_run (by decide +kernel)

private def box17503_4_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram881_right.bind (run row17503Orientation.signs 8 0xa08771a4918387a193817451903187a5918375a154a1938151a851a49184918384a19381))).map Grid.toRows)
private def box17503_4_gram883_run0 : Option (Grid 11) := box17503_4_gram883_run0Rows.map Grid.ofRows
private theorem box17503_4_gram883_run0_eq : (box17503_4_gram881_right.bind (run row17503Orientation.signs 8 0xa08771a4918387a193817451903187a5918375a154a1938151a851a49184918384a19381)) = box17503_4_gram883_run0 := by decide +kernel

private def box17503_4_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram883_run0.bind (run row17503Orientation.signs 8 0xa08771a4918387a193817451903187a5918375a1))).map Grid.toRows)
private def box17503_4_gram883_run8 : Option (Grid 11) := box17503_4_gram883_run8Rows.map Grid.ofRows
private theorem box17503_4_gram883_run8_eq : (box17503_4_gram883_run0.bind (run row17503Orientation.signs 8 0xa08771a4918387a193817451903187a5918375a1)) = box17503_4_gram883_run8 := by decide +kernel

private def box17503_4_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram883_run8.bind (run row17503Orientation.signs 2 0xa08771a4))).map Grid.toRows)
private def box17503_4_gram883_run16 : Option (Grid 11) := box17503_4_gram883_run16Rows.map Grid.ofRows
private theorem box17503_4_gram883_run16_eq : (box17503_4_gram883_run8.bind (run row17503Orientation.signs 2 0xa08771a4)) = box17503_4_gram883_run16 := by decide +kernel

private theorem box17503_4_gram883_run : box17503_4_gram881_right.bind (run row17503Orientation.signs 18 0xa08771a4918387a193817451903187a5918375a154a1938151a851a49184918384a19381) = box17503_4_gram883_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa08771a4918387a193817451903187a5918375a154a1938151a851a49184918384a19381 box17503_4_gram883_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa08771a4918387a193817451903187a5918375a1 box17503_4_gram883_run8_eq (box17503_4_gram883_run16_eq))

private def box17503_4_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram883_run16 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram883_left : Option (Grid 11) := box17503_4_gram883_leftRows.map Grid.ofRows
private theorem box17503_4_gram883_left_eq : splitChild? row17503Orientation.signs box17503_4_gram883_run16 0 0 8 10 (-29759997443729) false = box17503_4_gram883_left := by decide +kernel

private def box17503_4_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram883_run16 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram883_right : Option (Grid 11) := box17503_4_gram883_rightRows.map Grid.ofRows
private theorem box17503_4_gram883_right_eq : splitChild? row17503Orientation.signs box17503_4_gram883_run16 0 0 8 10 (-29759997443729) true = box17503_4_gram883_right := by decide +kernel

private def box17503_4_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram883_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a1a25151a8a941))).map Grid.toRows)
private def box17503_4_gram884_run0 : Option (Grid 11) := box17503_4_gram884_run0Rows.map Grid.ofRows
private theorem box17503_4_gram884_run0_eq : (box17503_4_gram883_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a1a25151a8a941)) = box17503_4_gram884_run0 := by decide +kernel

private def box17503_4_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram884_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_4_gram884_run8 : Option (Grid 11) := box17503_4_gram884_run8Rows.map Grid.ofRows
private theorem box17503_4_gram884_run8_eq : (box17503_4_gram884_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_4_gram884_run8 := by decide +kernel

private def box17503_4_gram884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram884_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_4_gram884_run16 : Option (Grid 11) := box17503_4_gram884_run16Rows.map Grid.ofRows
private theorem box17503_4_gram884_run16_eq : (box17503_4_gram884_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_4_gram884_run16 := by decide +kernel

private theorem box17503_4_gram884_run : box17503_4_gram883_left.bind (run row17503Orientation.signs 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a1a25151a8a941) = box17503_4_gram884_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a1a25151a8a941 box17503_4_gram884_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_4_gram884_run8_eq (box17503_4_gram884_run16_eq))

private def box17503_4_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram884_run16 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram884_left : Option (Grid 11) := box17503_4_gram884_leftRows.map Grid.ofRows
private theorem box17503_4_gram884_left_eq : splitChild? row17503Orientation.signs box17503_4_gram884_run16 0 0 1 8 (183961682953278) false = box17503_4_gram884_left := by decide +kernel

private def box17503_4_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram884_run16 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram884_right : Option (Grid 11) := box17503_4_gram884_rightRows.map Grid.ofRows
private theorem box17503_4_gram884_right_eq : splitChild? row17503Orientation.signs box17503_4_gram884_run16 0 0 1 8 (183961682953278) true = box17503_4_gram884_right := by decide +kernel

private def box17503_4_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram884_left.bind (run row17503Orientation.signs 8 0x512021a951a850a8a0879276a2857285918487a184a192a19781a081803182a0))).map Grid.toRows)
private def box17503_4_gram885_run0 : Option (Grid 11) := box17503_4_gram885_run0Rows.map Grid.ofRows
private theorem box17503_4_gram885_run0_eq : (box17503_4_gram884_left.bind (run row17503Orientation.signs 8 0x512021a951a850a8a0879276a2857285918487a184a192a19781a081803182a0)) = box17503_4_gram885_run0 := by decide +kernel

private def box17503_4_gram885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram885_run0.bind (run row17503Orientation.signs 8 0x512021a951a850a8a0879276a2857285))).map Grid.toRows)
private def box17503_4_gram885_run8 : Option (Grid 11) := box17503_4_gram885_run8Rows.map Grid.ofRows
private theorem box17503_4_gram885_run8_eq : (box17503_4_gram885_run0.bind (run row17503Orientation.signs 8 0x512021a951a850a8a0879276a2857285)) = box17503_4_gram885_run8 := by decide +kernel

private theorem box17503_4_gram885_run : box17503_4_gram884_left.bind (run row17503Orientation.signs 16 0x512021a951a850a8a0879276a2857285918487a184a192a19781a081803182a0) = box17503_4_gram885_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x512021a951a850a8a0879276a2857285918487a184a192a19781a081803182a0 box17503_4_gram885_run0_eq (box17503_4_gram885_run8_eq)

def box17503_4_gram885 : Tree 11 := .close 16 0x512021a951a850a8a0879276a2857285918487a184a192a19781a081803182a0
private theorem box17503_4_gram885_checked : box17503_4_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram884_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram885_run (by decide +kernel)

private def box17503_4_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram884_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a051a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_4_gram886_run0 : Option (Grid 11) := box17503_4_gram886_run0Rows.map Grid.ofRows
private theorem box17503_4_gram886_run0_eq : (box17503_4_gram884_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a051a89184918384a19381a0818031)) = box17503_4_gram886_run0 := by decide +kernel

private def box17503_4_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram886_run0.bind (run row17503Orientation.signs 5 0x927697a192a17251a941))).map Grid.toRows)
private def box17503_4_gram886_run8 : Option (Grid 11) := box17503_4_gram886_run8Rows.map Grid.ofRows
private theorem box17503_4_gram886_run8_eq : (box17503_4_gram886_run0.bind (run row17503Orientation.signs 5 0x927697a192a17251a941)) = box17503_4_gram886_run8 := by decide +kernel

private theorem box17503_4_gram886_run : box17503_4_gram884_right.bind (run row17503Orientation.signs 13 0x927697a192a17251a94121a051a89184918384a19381a0818031) = box17503_4_gram886_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a17251a94121a051a89184918384a19381a0818031 box17503_4_gram886_run0_eq (box17503_4_gram886_run8_eq)

def box17503_4_gram886 : Tree 11 := .close 13 0x927697a192a17251a94121a051a89184918384a19381a0818031
private theorem box17503_4_gram886_checked : box17503_4_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram884_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram886_run (by decide +kernel)

def box17503_4_gram884 : Tree 11 := .split 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a075a1a25151a8a941 1 8 (183961682953278) box17503_4_gram885 box17503_4_gram886
private theorem box17503_4_gram884_checked : box17503_4_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram883_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram884_run box17503_4_gram884_left_eq box17503_4_gram884_right_eq box17503_4_gram885_checked box17503_4_gram886_checked

private def box17503_4_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram883_right.bind (run row17503Orientation.signs 8 0x8094905292a1a9419276918397a893a897819381a371a2517251a941958075a851a850a89184908487a184a140a1a081))).map Grid.toRows)
private def box17503_4_gram887_run0 : Option (Grid 11) := box17503_4_gram887_run0Rows.map Grid.ofRows
private theorem box17503_4_gram887_run0_eq : (box17503_4_gram883_right.bind (run row17503Orientation.signs 8 0x8094905292a1a9419276918397a893a897819381a371a2517251a941958075a851a850a89184908487a184a140a1a081)) = box17503_4_gram887_run0 := by decide +kernel

private def box17503_4_gram887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram887_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9419276918397a893a897819381a371a2517251a941958075a8))).map Grid.toRows)
private def box17503_4_gram887_run8 : Option (Grid 11) := box17503_4_gram887_run8Rows.map Grid.ofRows
private theorem box17503_4_gram887_run8_eq : (box17503_4_gram887_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9419276918397a893a897819381a371a2517251a941958075a8)) = box17503_4_gram887_run8 := by decide +kernel

private def box17503_4_gram887_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram887_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a9419276918397a893a8))).map Grid.toRows)
private def box17503_4_gram887_run16 : Option (Grid 11) := box17503_4_gram887_run16Rows.map Grid.ofRows
private theorem box17503_4_gram887_run16_eq : (box17503_4_gram887_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a9419276918397a893a8)) = box17503_4_gram887_run16 := by decide +kernel

private theorem box17503_4_gram887_run : box17503_4_gram883_right.bind (run row17503Orientation.signs 24 0x8094905292a1a9419276918397a893a897819381a371a2517251a941958075a851a850a89184908487a184a140a1a081) = box17503_4_gram887_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905292a1a9419276918397a893a897819381a371a2517251a941958075a851a850a89184908487a184a140a1a081 box17503_4_gram887_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292a1a9419276918397a893a897819381a371a2517251a941958075a8 box17503_4_gram887_run8_eq (box17503_4_gram887_run16_eq))

def box17503_4_gram887 : Tree 11 := .close 24 0x8094905292a1a9419276918397a893a897819381a371a2517251a941958075a851a850a89184908487a184a140a1a081
private theorem box17503_4_gram887_checked : box17503_4_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram883_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram887_run (by decide +kernel)

def box17503_4_gram883 : Tree 11 := .split 18 0xa08771a4918387a193817451903187a5918375a154a1938151a851a49184918384a19381 8 10 (-29759997443729) box17503_4_gram884 box17503_4_gram887
private theorem box17503_4_gram883_checked : box17503_4_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram881_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram883_run box17503_4_gram883_left_eq box17503_4_gram883_right_eq box17503_4_gram884_checked box17503_4_gram887_checked

def box17503_4_gram881 : Tree 11 := .split 9 0xa08151a891849183a08384a1a38184318031 1 10 (106655564436005) box17503_4_gram882 box17503_4_gram883
private theorem box17503_4_gram881_checked : box17503_4_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram877_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram881_run box17503_4_gram881_left_eq box17503_4_gram881_right_eq box17503_4_gram882_checked box17503_4_gram883_checked

def box17503_4_gram877 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram878 box17503_4_gram881
private theorem box17503_4_gram877_checked : box17503_4_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram876_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram877_run box17503_4_gram877_left_eq box17503_4_gram877_right_eq box17503_4_gram878_checked box17503_4_gram881_checked

private def box17503_4_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram876_right.bind (run row17503Orientation.signs 4 0x91a451a440a1a041))).map Grid.toRows)
private def box17503_4_gram888_run0 : Option (Grid 11) := box17503_4_gram888_run0Rows.map Grid.ofRows
private theorem box17503_4_gram888_run0_eq : (box17503_4_gram876_right.bind (run row17503Orientation.signs 4 0x91a451a440a1a041)) = box17503_4_gram888_run0 := by decide +kernel

private theorem box17503_4_gram888_run : box17503_4_gram876_right.bind (run row17503Orientation.signs 4 0x91a451a440a1a041) = box17503_4_gram888_run0 :=
  box17503_4_gram888_run0_eq

private def box17503_4_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram888_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram888_left : Option (Grid 11) := box17503_4_gram888_leftRows.map Grid.ofRows
private theorem box17503_4_gram888_left_eq : splitChild? row17503Orientation.signs box17503_4_gram888_run0 0 0 1 8 (171556306646228) false = box17503_4_gram888_left := by decide +kernel

private def box17503_4_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram888_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram888_right : Option (Grid 11) := box17503_4_gram888_rightRows.map Grid.ofRows
private theorem box17503_4_gram888_right_eq : splitChild? row17503Orientation.signs box17503_4_gram888_run0 0 0 1 8 (171556306646228) true = box17503_4_gram888_right := by decide +kernel

private def box17503_4_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram888_left.bind (run row17503Orientation.signs 8 0x90319381438184a1a08184a09183a083a3818031))).map Grid.toRows)
private def box17503_4_gram889_run0 : Option (Grid 11) := box17503_4_gram889_run0Rows.map Grid.ofRows
private theorem box17503_4_gram889_run0_eq : (box17503_4_gram888_left.bind (run row17503Orientation.signs 8 0x90319381438184a1a08184a09183a083a3818031)) = box17503_4_gram889_run0 := by decide +kernel

private def box17503_4_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram889_run0.bind (run row17503Orientation.signs 2 0x90319381))).map Grid.toRows)
private def box17503_4_gram889_run8 : Option (Grid 11) := box17503_4_gram889_run8Rows.map Grid.ofRows
private theorem box17503_4_gram889_run8_eq : (box17503_4_gram889_run0.bind (run row17503Orientation.signs 2 0x90319381)) = box17503_4_gram889_run8 := by decide +kernel

private theorem box17503_4_gram889_run : box17503_4_gram888_left.bind (run row17503Orientation.signs 10 0x90319381438184a1a08184a09183a083a3818031) = box17503_4_gram889_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90319381438184a1a08184a09183a083a3818031 box17503_4_gram889_run0_eq (box17503_4_gram889_run8_eq)

private def box17503_4_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram889_run8 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram889_left : Option (Grid 11) := box17503_4_gram889_leftRows.map Grid.ofRows
private theorem box17503_4_gram889_left_eq : splitChild? row17503Orientation.signs box17503_4_gram889_run8 0 0 1 10 (132287420100097) false = box17503_4_gram889_left := by decide +kernel

private def box17503_4_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram889_run8 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram889_right : Option (Grid 11) := box17503_4_gram889_rightRows.map Grid.ofRows
private theorem box17503_4_gram889_right_eq : splitChild? row17503Orientation.signs box17503_4_gram889_run8 0 0 1 10 (132287420100097) true = box17503_4_gram889_right := by decide +kernel

private def box17503_4_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram889_left.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285728582a0a28575a140a19781a94182a050a8a087a28571a4918387a19381745182a087a5918375a154a1a25175a851a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_4_gram890_run0 : Option (Grid 11) := box17503_4_gram890_run0Rows.map Grid.ofRows
private theorem box17503_4_gram890_run0_eq : (box17503_4_gram889_left.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285728582a0a28575a140a19781a94182a050a8a087a28571a4918387a19381745182a087a5918375a154a1a25175a851a8918487a384a1a381a081a371)) = box17503_4_gram890_run0 := by decide +kernel

private def box17503_4_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram890_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285728582a0a28575a140a19781a94182a050a8a087a28571a4918387a19381745182a087a5918375a154a1a251))).map Grid.toRows)
private def box17503_4_gram890_run8 : Option (Grid 11) := box17503_4_gram890_run8Rows.map Grid.ofRows
private theorem box17503_4_gram890_run8_eq : (box17503_4_gram890_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285728582a0a28575a140a19781a94182a050a8a087a28571a4918387a19381745182a087a5918375a154a1a251)) = box17503_4_gram890_run8 := by decide +kernel

private def box17503_4_gram890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram890_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285728582a0a28575a140a19781a94182a050a8a087a28571a4918387a1))).map Grid.toRows)
private def box17503_4_gram890_run16 : Option (Grid 11) := box17503_4_gram890_run16Rows.map Grid.ofRows
private theorem box17503_4_gram890_run16_eq : (box17503_4_gram890_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285728582a0a28575a140a19781a94182a050a8a087a28571a4918387a1)) = box17503_4_gram890_run16 := by decide +kernel

private def box17503_4_gram890_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram890_run16.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285728582a0a28575a140a19781))).map Grid.toRows)
private def box17503_4_gram890_run24 : Option (Grid 11) := box17503_4_gram890_run24Rows.map Grid.ofRows
private theorem box17503_4_gram890_run24_eq : (box17503_4_gram890_run16.bind (run row17503Orientation.signs 8 0x8094905292a1a92121a09276a285728582a0a28575a140a19781)) = box17503_4_gram890_run24 := by decide +kernel

private def box17503_4_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram890_run24.bind (run row17503Orientation.signs 5 0x8094905292a1a92121a0))).map Grid.toRows)
private def box17503_4_gram890_run32 : Option (Grid 11) := box17503_4_gram890_run32Rows.map Grid.ofRows
private theorem box17503_4_gram890_run32_eq : (box17503_4_gram890_run24.bind (run row17503Orientation.signs 5 0x8094905292a1a92121a0)) = box17503_4_gram890_run32 := by decide +kernel

private theorem box17503_4_gram890_run : box17503_4_gram889_left.bind (run row17503Orientation.signs 37 0x8094905292a1a92121a09276a285728582a0a28575a140a19781a94182a050a8a087a28571a4918387a19381745182a087a5918375a154a1a25175a851a8918487a384a1a381a081a371) = box17503_4_gram890_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8094905292a1a92121a09276a285728582a0a28575a140a19781a94182a050a8a087a28571a4918387a19381745182a087a5918375a154a1a25175a851a8918487a384a1a381a081a371 box17503_4_gram890_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8094905292a1a92121a09276a285728582a0a28575a140a19781a94182a050a8a087a28571a4918387a19381745182a087a5918375a154a1a251 box17503_4_gram890_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905292a1a92121a09276a285728582a0a28575a140a19781a94182a050a8a087a28571a4918387a1 box17503_4_gram890_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a92121a09276a285728582a0a28575a140a19781 box17503_4_gram890_run24_eq (box17503_4_gram890_run32_eq))))

def box17503_4_gram890 : Tree 11 := .close 37 0x8094905292a1a92121a09276a285728582a0a28575a140a19781a94182a050a8a087a28571a4918387a19381745182a087a5918375a154a1a25175a851a8918487a384a1a381a081a371
private theorem box17503_4_gram890_checked : box17503_4_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram889_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram890_run (by decide +kernel)

private def box17503_4_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram889_right.bind (run row17503Orientation.signs 8 0xa9419183938182a09183a25151a851a4918484a1a371a041))).map Grid.toRows)
private def box17503_4_gram891_run0 : Option (Grid 11) := box17503_4_gram891_run0Rows.map Grid.ofRows
private theorem box17503_4_gram891_run0_eq : (box17503_4_gram889_right.bind (run row17503Orientation.signs 8 0xa9419183938182a09183a25151a851a4918484a1a371a041)) = box17503_4_gram891_run0 := by decide +kernel

private def box17503_4_gram891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram891_run0.bind (run row17503Orientation.signs 4 0xa9419183938182a0))).map Grid.toRows)
private def box17503_4_gram891_run8 : Option (Grid 11) := box17503_4_gram891_run8Rows.map Grid.ofRows
private theorem box17503_4_gram891_run8_eq : (box17503_4_gram891_run0.bind (run row17503Orientation.signs 4 0xa9419183938182a0)) = box17503_4_gram891_run8 := by decide +kernel

private theorem box17503_4_gram891_run : box17503_4_gram889_right.bind (run row17503Orientation.signs 12 0xa9419183938182a09183a25151a851a4918484a1a371a041) = box17503_4_gram891_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa9419183938182a09183a25151a851a4918484a1a371a041 box17503_4_gram891_run0_eq (box17503_4_gram891_run8_eq)

private def box17503_4_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram891_run8 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram891_left : Option (Grid 11) := box17503_4_gram891_leftRows.map Grid.ofRows
private theorem box17503_4_gram891_left_eq : splitChild? row17503Orientation.signs box17503_4_gram891_run8 0 0 8 10 (-29759997443729) false = box17503_4_gram891_left := by decide +kernel

private def box17503_4_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram891_run8 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram891_right : Option (Grid 11) := box17503_4_gram891_rightRows.map Grid.ofRows
private theorem box17503_4_gram891_right_eq : splitChild? row17503Orientation.signs box17503_4_gram891_run8 0 0 8 10 (-29759997443729) true = box17503_4_gram891_right := by decide +kernel

private def box17503_4_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram891_left.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a28587a174a17451425182a087a5a28575a154a182a075a853a851a8a28587a3a381))).map Grid.toRows)
private def box17503_4_gram892_run0 : Option (Grid 11) := box17503_4_gram892_run0Rows.map Grid.ofRows
private theorem box17503_4_gram892_run0_eq : (box17503_4_gram891_left.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a28587a174a17451425182a087a5a28575a154a182a075a853a851a8a28587a3a381)) = box17503_4_gram892_run0 := by decide +kernel

private def box17503_4_gram892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram892_run0.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a28587a174a17451425182a087a5a28575a1))).map Grid.toRows)
private def box17503_4_gram892_run8 : Option (Grid 11) := box17503_4_gram892_run8Rows.map Grid.ofRows
private theorem box17503_4_gram892_run8_eq : (box17503_4_gram892_run0.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a28582a0a28587a174a17451425182a087a5a28575a1)) = box17503_4_gram892_run8 := by decide +kernel

private def box17503_4_gram892_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram892_run8.bind (run row17503Orientation.signs 7 0x725121a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_4_gram892_run16 : Option (Grid 11) := box17503_4_gram892_run16Rows.map Grid.ofRows
private theorem box17503_4_gram892_run16_eq : (box17503_4_gram892_run8.bind (run row17503Orientation.signs 7 0x725121a0a28582a0a28582a0a285)) = box17503_4_gram892_run16 := by decide +kernel

private theorem box17503_4_gram892_run : box17503_4_gram891_left.bind (run row17503Orientation.signs 23 0x725121a0a28582a0a28582a0a28587a174a17451425182a087a5a28575a154a182a075a853a851a8a28587a3a381) = box17503_4_gram892_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x725121a0a28582a0a28582a0a28587a174a17451425182a087a5a28575a154a182a075a853a851a8a28587a3a381 box17503_4_gram892_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x725121a0a28582a0a28582a0a28587a174a17451425182a087a5a28575a1 box17503_4_gram892_run8_eq (box17503_4_gram892_run16_eq))

private def box17503_4_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram892_run16 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram892_left : Option (Grid 11) := box17503_4_gram892_leftRows.map Grid.ofRows
private theorem box17503_4_gram892_left_eq : splitChild? row17503Orientation.signs box17503_4_gram892_run16 0 0 1 8 (159150930339178) false = box17503_4_gram892_left := by decide +kernel

private def box17503_4_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram892_run16 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram892_right : Option (Grid 11) := box17503_4_gram892_rightRows.map Grid.ofRows
private theorem box17503_4_gram892_right_eq : splitChild? row17503Orientation.signs box17503_4_gram892_run16 0 0 1 8 (159150930339178) true = box17503_4_gram892_right := by decide +kernel

private def box17503_4_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram892_left.bind (run row17503Orientation.signs 8 0x205442935092958293729762905254a19381908140817251923184a082a021a0324075a893a851a850a8429882a742a7729692769285918490849183954387a184a19781a38193814381a08140818031))).map Grid.toRows)
private def box17503_4_gram893_run0 : Option (Grid 11) := box17503_4_gram893_run0Rows.map Grid.ofRows
private theorem box17503_4_gram893_run0_eq : (box17503_4_gram892_left.bind (run row17503Orientation.signs 8 0x205442935092958293729762905254a19381908140817251923184a082a021a0324075a893a851a850a8429882a742a7729692769285918490849183954387a184a19781a38193814381a08140818031)) = box17503_4_gram893_run0 := by decide +kernel

private def box17503_4_gram893_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram893_run0.bind (run row17503Orientation.signs 8 0x205442935092958293729762905254a19381908140817251923184a082a021a0324075a893a851a850a8429882a742a7729692769285918490849183954387a1))).map Grid.toRows)
private def box17503_4_gram893_run8 : Option (Grid 11) := box17503_4_gram893_run8Rows.map Grid.ofRows
private theorem box17503_4_gram893_run8_eq : (box17503_4_gram893_run0.bind (run row17503Orientation.signs 8 0x205442935092958293729762905254a19381908140817251923184a082a021a0324075a893a851a850a8429882a742a7729692769285918490849183954387a1)) = box17503_4_gram893_run8 := by decide +kernel

private def box17503_4_gram893_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram893_run8.bind (run row17503Orientation.signs 8 0x205442935092958293729762905254a19381908140817251923184a082a021a0324075a893a851a850a8429882a742a7))).map Grid.toRows)
private def box17503_4_gram893_run16 : Option (Grid 11) := box17503_4_gram893_run16Rows.map Grid.ofRows
private theorem box17503_4_gram893_run16_eq : (box17503_4_gram893_run8.bind (run row17503Orientation.signs 8 0x205442935092958293729762905254a19381908140817251923184a082a021a0324075a893a851a850a8429882a742a7)) = box17503_4_gram893_run16 := by decide +kernel

private def box17503_4_gram893_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram893_run16.bind (run row17503Orientation.signs 8 0x205442935092958293729762905254a19381908140817251923184a082a021a0))).map Grid.toRows)
private def box17503_4_gram893_run24 : Option (Grid 11) := box17503_4_gram893_run24Rows.map Grid.ofRows
private theorem box17503_4_gram893_run24_eq : (box17503_4_gram893_run16.bind (run row17503Orientation.signs 8 0x205442935092958293729762905254a19381908140817251923184a082a021a0)) = box17503_4_gram893_run24 := by decide +kernel

private def box17503_4_gram893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram893_run24.bind (run row17503Orientation.signs 8 0x205442935092958293729762905254a1))).map Grid.toRows)
private def box17503_4_gram893_run32 : Option (Grid 11) := box17503_4_gram893_run32Rows.map Grid.ofRows
private theorem box17503_4_gram893_run32_eq : (box17503_4_gram893_run24.bind (run row17503Orientation.signs 8 0x205442935092958293729762905254a1)) = box17503_4_gram893_run32 := by decide +kernel

private theorem box17503_4_gram893_run : box17503_4_gram892_left.bind (run row17503Orientation.signs 40 0x205442935092958293729762905254a19381908140817251923184a082a021a0324075a893a851a850a8429882a742a7729692769285918490849183954387a184a19781a38193814381a08140818031) = box17503_4_gram893_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x205442935092958293729762905254a19381908140817251923184a082a021a0324075a893a851a850a8429882a742a7729692769285918490849183954387a184a19781a38193814381a08140818031 box17503_4_gram893_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x205442935092958293729762905254a19381908140817251923184a082a021a0324075a893a851a850a8429882a742a7729692769285918490849183954387a1 box17503_4_gram893_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x205442935092958293729762905254a19381908140817251923184a082a021a0324075a893a851a850a8429882a742a7 box17503_4_gram893_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x205442935092958293729762905254a19381908140817251923184a082a021a0 box17503_4_gram893_run24_eq (box17503_4_gram893_run32_eq))))

def box17503_4_gram893 : Tree 11 := .close 40 0x205442935092958293729762905254a19381908140817251923184a082a021a0324075a893a851a850a8429882a742a7729692769285918490849183954387a184a19781a38193814381a08140818031
private theorem box17503_4_gram893_checked : box17503_4_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram892_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram893_run (by decide +kernel)

private def box17503_4_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram892_right.bind (run row17503Orientation.signs 8 0x9276928597a49543a98254a19381725182a021a051a8928595434381a0818031))).map Grid.toRows)
private def box17503_4_gram894_run0 : Option (Grid 11) := box17503_4_gram894_run0Rows.map Grid.ofRows
private theorem box17503_4_gram894_run0_eq : (box17503_4_gram892_right.bind (run row17503Orientation.signs 8 0x9276928597a49543a98254a19381725182a021a051a8928595434381a0818031)) = box17503_4_gram894_run0 := by decide +kernel

private def box17503_4_gram894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram894_run0.bind (run row17503Orientation.signs 8 0x9276928597a49543a98254a193817251))).map Grid.toRows)
private def box17503_4_gram894_run8 : Option (Grid 11) := box17503_4_gram894_run8Rows.map Grid.ofRows
private theorem box17503_4_gram894_run8_eq : (box17503_4_gram894_run0.bind (run row17503Orientation.signs 8 0x9276928597a49543a98254a193817251)) = box17503_4_gram894_run8 := by decide +kernel

private theorem box17503_4_gram894_run : box17503_4_gram892_right.bind (run row17503Orientation.signs 16 0x9276928597a49543a98254a19381725182a021a051a8928595434381a0818031) = box17503_4_gram894_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9276928597a49543a98254a19381725182a021a051a8928595434381a0818031 box17503_4_gram894_run0_eq (box17503_4_gram894_run8_eq)

def box17503_4_gram894 : Tree 11 := .close 16 0x9276928597a49543a98254a19381725182a021a051a8928595434381a0818031
private theorem box17503_4_gram894_checked : box17503_4_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram892_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram894_run (by decide +kernel)

def box17503_4_gram892 : Tree 11 := .split 23 0x725121a0a28582a0a28582a0a28587a174a17451425182a087a5a28575a154a182a075a853a851a8a28587a3a381 1 8 (159150930339178) box17503_4_gram893 box17503_4_gram894
private theorem box17503_4_gram892_checked : box17503_4_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram891_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram892_run box17503_4_gram892_left_eq box17503_4_gram892_right_eq box17503_4_gram893_checked box17503_4_gram894_checked

private def box17503_4_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram891_right.bind (run row17503Orientation.signs 8 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a075a893a8a28587a14251a94182a087a59183954375a154a1a25175a893a853a851a84398918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_4_gram895_run0 : Option (Grid 11) := box17503_4_gram895_run0Rows.map Grid.ofRows
private theorem box17503_4_gram895_run0_eq : (box17503_4_gram891_right.bind (run row17503Orientation.signs 8 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a075a893a8a28587a14251a94182a087a59183954375a154a1a25175a893a853a851a84398918487a384a140a1a381a081)) = box17503_4_gram895_run0 := by decide +kernel

private def box17503_4_gram895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram895_run0.bind (run row17503Orientation.signs 8 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a075a893a8a28587a14251a94182a087a59183954375a154a1a25175a893a853a8))).map Grid.toRows)
private def box17503_4_gram895_run8 : Option (Grid 11) := box17503_4_gram895_run8Rows.map Grid.ofRows
private theorem box17503_4_gram895_run8_eq : (box17503_4_gram895_run0.bind (run row17503Orientation.signs 8 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a075a893a8a28587a14251a94182a087a59183954375a154a1a25175a893a853a8)) = box17503_4_gram895_run8 := by decide +kernel

private def box17503_4_gram895_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram895_run8.bind (run row17503Orientation.signs 8 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a075a893a8a28587a14251a94182a087a5))).map Grid.toRows)
private def box17503_4_gram895_run16 : Option (Grid 11) := box17503_4_gram895_run16Rows.map Grid.ofRows
private theorem box17503_4_gram895_run16_eq : (box17503_4_gram895_run8.bind (run row17503Orientation.signs 8 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a075a893a8a28587a14251a94182a087a5)) = box17503_4_gram895_run16 := by decide +kernel

private def box17503_4_gram895_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram895_run16.bind (run row17503Orientation.signs 8 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a0))).map Grid.toRows)
private def box17503_4_gram895_run24 : Option (Grid 11) := box17503_4_gram895_run24Rows.map Grid.ofRows
private theorem box17503_4_gram895_run24_eq : (box17503_4_gram895_run16.bind (run row17503Orientation.signs 8 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a0)) = box17503_4_gram895_run24 := by decide +kernel

private def box17503_4_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram895_run24.bind (run row17503Orientation.signs 8 0x21a44293924321a0324093a842989276a285))).map Grid.toRows)
private def box17503_4_gram895_run32 : Option (Grid 11) := box17503_4_gram895_run32Rows.map Grid.ofRows
private theorem box17503_4_gram895_run32_eq : (box17503_4_gram895_run24.bind (run row17503Orientation.signs 8 0x21a44293924321a0324093a842989276a285)) = box17503_4_gram895_run32 := by decide +kernel

private def box17503_4_gram895_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram895_run32.bind (run row17503Orientation.signs 1 0x21a4))).map Grid.toRows)
private def box17503_4_gram895_run40 : Option (Grid 11) := box17503_4_gram895_run40Rows.map Grid.ofRows
private theorem box17503_4_gram895_run40_eq : (box17503_4_gram895_run32.bind (run row17503Orientation.signs 1 0x21a4)) = box17503_4_gram895_run40 := by decide +kernel

private theorem box17503_4_gram895_run : box17503_4_gram891_right.bind (run row17503Orientation.signs 41 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a075a893a8a28587a14251a94182a087a59183954375a154a1a25175a893a853a851a84398918487a384a140a1a381a081) = box17503_4_gram895_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a075a893a8a28587a14251a94182a087a59183954375a154a1a25175a893a853a851a84398918487a384a140a1a381a081 box17503_4_gram895_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a075a893a8a28587a14251a94182a087a59183954375a154a1a25175a893a853a8 box17503_4_gram895_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a075a893a8a28587a14251a94182a087a5 box17503_4_gram895_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a0 box17503_4_gram895_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x21a44293924321a0324093a842989276a285 box17503_4_gram895_run32_eq (box17503_4_gram895_run40_eq)))))

def box17503_4_gram895 : Tree 11 := .close 41 0x21a44293924321a0324093a842989276a285928572859781a94182a0a285918382a075a893a8a28587a14251a94182a087a59183954375a154a1a25175a893a853a851a84398918487a384a140a1a381a081
private theorem box17503_4_gram895_checked : box17503_4_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram891_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram895_run (by decide +kernel)

def box17503_4_gram891 : Tree 11 := .split 12 0xa9419183938182a09183a25151a851a4918484a1a371a041 8 10 (-29759997443729) box17503_4_gram892 box17503_4_gram895
private theorem box17503_4_gram891_checked : box17503_4_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram889_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram891_run box17503_4_gram891_left_eq box17503_4_gram891_right_eq box17503_4_gram892_checked box17503_4_gram895_checked

def box17503_4_gram889 : Tree 11 := .split 10 0x90319381438184a1a08184a09183a083a3818031 1 10 (132287420100097) box17503_4_gram890 box17503_4_gram891
private theorem box17503_4_gram889_checked : box17503_4_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram888_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram889_run box17503_4_gram889_left_eq box17503_4_gram889_right_eq box17503_4_gram890_checked box17503_4_gram891_checked

private def box17503_4_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram888_right.bind (run row17503Orientation.signs 4 0x9183938191838431))).map Grid.toRows)
private def box17503_4_gram896_run0 : Option (Grid 11) := box17503_4_gram896_run0Rows.map Grid.ofRows
private theorem box17503_4_gram896_run0_eq : (box17503_4_gram888_right.bind (run row17503Orientation.signs 4 0x9183938191838431)) = box17503_4_gram896_run0 := by decide +kernel

private theorem box17503_4_gram896_run : box17503_4_gram888_right.bind (run row17503Orientation.signs 4 0x9183938191838431) = box17503_4_gram896_run0 :=
  box17503_4_gram896_run0_eq

private def box17503_4_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram896_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram896_left : Option (Grid 11) := box17503_4_gram896_leftRows.map Grid.ofRows
private theorem box17503_4_gram896_left_eq : splitChild? row17503Orientation.signs box17503_4_gram896_run0 0 0 1 10 (132287420100097) false = box17503_4_gram896_left := by decide +kernel

private def box17503_4_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram896_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram896_right : Option (Grid 11) := box17503_4_gram896_rightRows.map Grid.ofRows
private theorem box17503_4_gram896_right_eq : splitChild? row17503Orientation.signs box17503_4_gram896_run0 0 0 1 10 (132287420100097) true = box17503_4_gram896_right := by decide +kernel

private def box17503_4_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram896_left.bind (run row17503Orientation.signs 4 0xa941918393819031))).map Grid.toRows)
private def box17503_4_gram897_run0 : Option (Grid 11) := box17503_4_gram897_run0Rows.map Grid.ofRows
private theorem box17503_4_gram897_run0_eq : (box17503_4_gram896_left.bind (run row17503Orientation.signs 4 0xa941918393819031)) = box17503_4_gram897_run0 := by decide +kernel

private theorem box17503_4_gram897_run : box17503_4_gram896_left.bind (run row17503Orientation.signs 4 0xa941918393819031) = box17503_4_gram897_run0 :=
  box17503_4_gram897_run0_eq

private def box17503_4_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram897_run0 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram897_left : Option (Grid 11) := box17503_4_gram897_leftRows.map Grid.ofRows
private theorem box17503_4_gram897_left_eq : splitChild? row17503Orientation.signs box17503_4_gram897_run0 0 0 8 10 (-29759997443729) false = box17503_4_gram897_left := by decide +kernel

private def box17503_4_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram897_run0 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram897_right : Option (Grid 11) := box17503_4_gram897_rightRows.map Grid.ofRows
private theorem box17503_4_gram897_right_eq : splitChild? row17503Orientation.signs box17503_4_gram897_run0 0 0 8 10 (-29759997443729) true = box17503_4_gram897_right := by decide +kernel

private def box17503_4_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram897_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8))).map Grid.toRows)
private def box17503_4_gram898_run0 : Option (Grid 11) := box17503_4_gram898_run0Rows.map Grid.ofRows
private theorem box17503_4_gram898_run0_eq : (box17503_4_gram897_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8)) = box17503_4_gram898_run0 := by decide +kernel

private theorem box17503_4_gram898_run : box17503_4_gram897_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8) = box17503_4_gram898_run0 :=
  box17503_4_gram898_run0_eq

private def box17503_4_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram898_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram898_left : Option (Grid 11) := box17503_4_gram898_leftRows.map Grid.ofRows
private theorem box17503_4_gram898_left_eq : splitChild? row17503Orientation.signs box17503_4_gram898_run0 0 0 1 8 (183961682953278) false = box17503_4_gram898_left := by decide +kernel

private def box17503_4_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram898_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram898_right : Option (Grid 11) := box17503_4_gram898_rightRows.map Grid.ofRows
private theorem box17503_4_gram898_right_eq : splitChild? row17503Orientation.signs box17503_4_gram898_run0 0 0 1 8 (183961682953278) true = box17503_4_gram898_right := by decide +kernel

private def box17503_4_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram898_left.bind (run row17503Orientation.signs 8 0x905290a89276954397a154a192a197814381a2517251a941215075a893a853a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram899_run0 : Option (Grid 11) := box17503_4_gram899_run0Rows.map Grid.ofRows
private theorem box17503_4_gram899_run0_eq : (box17503_4_gram898_left.bind (run row17503Orientation.signs 8 0x905290a89276954397a154a192a197814381a2517251a941215075a893a853a851a850a89184918387a184a1a3819381a0818031)) = box17503_4_gram899_run0 := by decide +kernel

private def box17503_4_gram899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram899_run0.bind (run row17503Orientation.signs 8 0x905290a89276954397a154a192a197814381a2517251a941215075a893a853a851a850a8))).map Grid.toRows)
private def box17503_4_gram899_run8 : Option (Grid 11) := box17503_4_gram899_run8Rows.map Grid.ofRows
private theorem box17503_4_gram899_run8_eq : (box17503_4_gram899_run0.bind (run row17503Orientation.signs 8 0x905290a89276954397a154a192a197814381a2517251a941215075a893a853a851a850a8)) = box17503_4_gram899_run8 := by decide +kernel

private def box17503_4_gram899_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram899_run8.bind (run row17503Orientation.signs 8 0x905290a89276954397a154a192a197814381a251))).map Grid.toRows)
private def box17503_4_gram899_run16 : Option (Grid 11) := box17503_4_gram899_run16Rows.map Grid.ofRows
private theorem box17503_4_gram899_run16_eq : (box17503_4_gram899_run8.bind (run row17503Orientation.signs 8 0x905290a89276954397a154a192a197814381a251)) = box17503_4_gram899_run16 := by decide +kernel

private def box17503_4_gram899_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram899_run16.bind (run row17503Orientation.signs 2 0x905290a8))).map Grid.toRows)
private def box17503_4_gram899_run24 : Option (Grid 11) := box17503_4_gram899_run24Rows.map Grid.ofRows
private theorem box17503_4_gram899_run24_eq : (box17503_4_gram899_run16.bind (run row17503Orientation.signs 2 0x905290a8)) = box17503_4_gram899_run24 := by decide +kernel

private theorem box17503_4_gram899_run : box17503_4_gram898_left.bind (run row17503Orientation.signs 26 0x905290a89276954397a154a192a197814381a2517251a941215075a893a853a851a850a89184918387a184a1a3819381a0818031) = box17503_4_gram899_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905290a89276954397a154a192a197814381a2517251a941215075a893a853a851a850a89184918387a184a1a3819381a0818031 box17503_4_gram899_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905290a89276954397a154a192a197814381a2517251a941215075a893a853a851a850a8 box17503_4_gram899_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905290a89276954397a154a192a197814381a251 box17503_4_gram899_run16_eq (box17503_4_gram899_run24_eq)))

def box17503_4_gram899 : Tree 11 := .close 26 0x905290a89276954397a154a192a197814381a2517251a941215075a893a853a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_4_gram899_checked : box17503_4_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram898_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram899_run (by decide +kernel)

private def box17503_4_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram898_right.bind (run row17503Orientation.signs 8 0x9276928582a097a895a8a28595437251a94182a093a8918354a14381a251a941215093a853a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram900_run0 : Option (Grid 11) := box17503_4_gram900_run0Rows.map Grid.ofRows
private theorem box17503_4_gram900_run0_eq : (box17503_4_gram898_right.bind (run row17503Orientation.signs 8 0x9276928582a097a895a8a28595437251a94182a093a8918354a14381a251a941215093a853a851a850a89184918384a1a3819381a0818031)) = box17503_4_gram900_run0 := by decide +kernel

private def box17503_4_gram900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram900_run0.bind (run row17503Orientation.signs 8 0x9276928582a097a895a8a28595437251a94182a093a8918354a14381a251a941215093a853a851a8))).map Grid.toRows)
private def box17503_4_gram900_run8 : Option (Grid 11) := box17503_4_gram900_run8Rows.map Grid.ofRows
private theorem box17503_4_gram900_run8_eq : (box17503_4_gram900_run0.bind (run row17503Orientation.signs 8 0x9276928582a097a895a8a28595437251a94182a093a8918354a14381a251a941215093a853a851a8)) = box17503_4_gram900_run8 := by decide +kernel

private def box17503_4_gram900_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram900_run8.bind (run row17503Orientation.signs 8 0x9276928582a097a895a8a28595437251a94182a093a89183))).map Grid.toRows)
private def box17503_4_gram900_run16 : Option (Grid 11) := box17503_4_gram900_run16Rows.map Grid.ofRows
private theorem box17503_4_gram900_run16_eq : (box17503_4_gram900_run8.bind (run row17503Orientation.signs 8 0x9276928582a097a895a8a28595437251a94182a093a89183)) = box17503_4_gram900_run16 := by decide +kernel

private def box17503_4_gram900_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram900_run16.bind (run row17503Orientation.signs 4 0x9276928582a097a8))).map Grid.toRows)
private def box17503_4_gram900_run24 : Option (Grid 11) := box17503_4_gram900_run24Rows.map Grid.ofRows
private theorem box17503_4_gram900_run24_eq : (box17503_4_gram900_run16.bind (run row17503Orientation.signs 4 0x9276928582a097a8)) = box17503_4_gram900_run24 := by decide +kernel

private theorem box17503_4_gram900_run : box17503_4_gram898_right.bind (run row17503Orientation.signs 28 0x9276928582a097a895a8a28595437251a94182a093a8918354a14381a251a941215093a853a851a850a89184918384a1a3819381a0818031) = box17503_4_gram900_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9276928582a097a895a8a28595437251a94182a093a8918354a14381a251a941215093a853a851a850a89184918384a1a3819381a0818031 box17503_4_gram900_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9276928582a097a895a8a28595437251a94182a093a8918354a14381a251a941215093a853a851a8 box17503_4_gram900_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9276928582a097a895a8a28595437251a94182a093a89183 box17503_4_gram900_run16_eq (box17503_4_gram900_run24_eq)))

def box17503_4_gram900 : Tree 11 := .close 28 0x9276928582a097a895a8a28595437251a94182a093a8918354a14381a251a941215093a853a851a850a89184918384a1a3819381a0818031
private theorem box17503_4_gram900_checked : box17503_4_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram898_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram900_run (by decide +kernel)

def box17503_4_gram898 : Tree 11 := .split 4 0x87a187a575a151a8 1 8 (183961682953278) box17503_4_gram899 box17503_4_gram900
private theorem box17503_4_gram898_checked : box17503_4_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram897_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram898_run box17503_4_gram898_left_eq box17503_4_gram898_right_eq box17503_4_gram899_checked box17503_4_gram900_checked

private def box17503_4_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram897_right.bind (run row17503Orientation.signs 8 0x918397a893a8a941918393a887a1a3717251a94187a5918375a1938151a8918484a1a381))).map Grid.toRows)
private def box17503_4_gram901_run0 : Option (Grid 11) := box17503_4_gram901_run0Rows.map Grid.ofRows
private theorem box17503_4_gram901_run0_eq : (box17503_4_gram897_right.bind (run row17503Orientation.signs 8 0x918397a893a8a941918393a887a1a3717251a94187a5918375a1938151a8918484a1a381)) = box17503_4_gram901_run0 := by decide +kernel

private def box17503_4_gram901_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram901_run0.bind (run row17503Orientation.signs 8 0x918397a893a8a941918393a887a1a3717251a941))).map Grid.toRows)
private def box17503_4_gram901_run8 : Option (Grid 11) := box17503_4_gram901_run8Rows.map Grid.ofRows
private theorem box17503_4_gram901_run8_eq : (box17503_4_gram901_run0.bind (run row17503Orientation.signs 8 0x918397a893a8a941918393a887a1a3717251a941)) = box17503_4_gram901_run8 := by decide +kernel

private def box17503_4_gram901_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram901_run8.bind (run row17503Orientation.signs 2 0x918397a8))).map Grid.toRows)
private def box17503_4_gram901_run16 : Option (Grid 11) := box17503_4_gram901_run16Rows.map Grid.ofRows
private theorem box17503_4_gram901_run16_eq : (box17503_4_gram901_run8.bind (run row17503Orientation.signs 2 0x918397a8)) = box17503_4_gram901_run16 := by decide +kernel

private theorem box17503_4_gram901_run : box17503_4_gram897_right.bind (run row17503Orientation.signs 18 0x918397a893a8a941918393a887a1a3717251a94187a5918375a1938151a8918484a1a381) = box17503_4_gram901_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x918397a893a8a941918393a887a1a3717251a94187a5918375a1938151a8918484a1a381 box17503_4_gram901_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x918397a893a8a941918393a887a1a3717251a941 box17503_4_gram901_run8_eq (box17503_4_gram901_run16_eq))

private def box17503_4_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram901_run16 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram901_left : Option (Grid 11) := box17503_4_gram901_leftRows.map Grid.ofRows
private theorem box17503_4_gram901_left_eq : splitChild? row17503Orientation.signs box17503_4_gram901_run16 0 0 1 8 (183961682953278) false = box17503_4_gram901_left := by decide +kernel

private def box17503_4_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram901_run16 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram901_right : Option (Grid 11) := box17503_4_gram901_rightRows.map Grid.ofRows
private theorem box17503_4_gram901_right_eq : splitChild? row17503Orientation.signs box17503_4_gram901_run16 0 0 1 8 (183961682953278) true = box17503_4_gram901_right := by decide +kernel

private def box17503_4_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram901_left.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941215051a890a850a8a0879276918487a184a1a0818031))).map Grid.toRows)
private def box17503_4_gram902_run0 : Option (Grid 11) := box17503_4_gram902_run0Rows.map Grid.ofRows
private theorem box17503_4_gram902_run0_eq : (box17503_4_gram901_left.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941215051a890a850a8a0879276918487a184a1a0818031)) = box17503_4_gram902_run0 := by decide +kernel

private def box17503_4_gram902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram902_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941215051a890a8))).map Grid.toRows)
private def box17503_4_gram902_run8 : Option (Grid 11) := box17503_4_gram902_run8Rows.map Grid.ofRows
private theorem box17503_4_gram902_run8_eq : (box17503_4_gram902_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941215051a890a8)) = box17503_4_gram902_run8 := by decide +kernel

private theorem box17503_4_gram902_run : box17503_4_gram901_left.bind (run row17503Orientation.signs 16 0x905295a192a1a251a941215051a890a850a8a0879276918487a184a1a0818031) = box17503_4_gram902_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905295a192a1a251a941215051a890a850a8a0879276918487a184a1a0818031 box17503_4_gram902_run0_eq (box17503_4_gram902_run8_eq)

def box17503_4_gram902 : Tree 11 := .close 16 0x905295a192a1a251a941215051a890a850a8a0879276918487a184a1a0818031
private theorem box17503_4_gram902_checked : box17503_4_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram901_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram902_run (by decide +kernel)

private def box17503_4_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram901_right.bind (run row17503Orientation.signs 8 0x809484934093905295a192a14381a251a941403193a851a890a850a84398927691848493918384a1a3814381a081a9418031))).map Grid.toRows)
private def box17503_4_gram903_run0 : Option (Grid 11) := box17503_4_gram903_run0Rows.map Grid.ofRows
private theorem box17503_4_gram903_run0_eq : (box17503_4_gram901_right.bind (run row17503Orientation.signs 8 0x809484934093905295a192a14381a251a941403193a851a890a850a84398927691848493918384a1a3814381a081a9418031)) = box17503_4_gram903_run0 := by decide +kernel

private def box17503_4_gram903_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram903_run0.bind (run row17503Orientation.signs 8 0x809484934093905295a192a14381a251a941403193a851a890a850a8439892769184))).map Grid.toRows)
private def box17503_4_gram903_run8 : Option (Grid 11) := box17503_4_gram903_run8Rows.map Grid.ofRows
private theorem box17503_4_gram903_run8_eq : (box17503_4_gram903_run0.bind (run row17503Orientation.signs 8 0x809484934093905295a192a14381a251a941403193a851a890a850a8439892769184)) = box17503_4_gram903_run8 := by decide +kernel

private def box17503_4_gram903_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram903_run8.bind (run row17503Orientation.signs 8 0x809484934093905295a192a14381a251a941))).map Grid.toRows)
private def box17503_4_gram903_run16 : Option (Grid 11) := box17503_4_gram903_run16Rows.map Grid.ofRows
private theorem box17503_4_gram903_run16_eq : (box17503_4_gram903_run8.bind (run row17503Orientation.signs 8 0x809484934093905295a192a14381a251a941)) = box17503_4_gram903_run16 := by decide +kernel

private def box17503_4_gram903_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram903_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_4_gram903_run24 : Option (Grid 11) := box17503_4_gram903_run24Rows.map Grid.ofRows
private theorem box17503_4_gram903_run24_eq : (box17503_4_gram903_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_4_gram903_run24 := by decide +kernel

private theorem box17503_4_gram903_run : box17503_4_gram901_right.bind (run row17503Orientation.signs 25 0x809484934093905295a192a14381a251a941403193a851a890a850a84398927691848493918384a1a3814381a081a9418031) = box17503_4_gram903_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809484934093905295a192a14381a251a941403193a851a890a850a84398927691848493918384a1a3814381a081a9418031 box17503_4_gram903_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809484934093905295a192a14381a251a941403193a851a890a850a8439892769184 box17503_4_gram903_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809484934093905295a192a14381a251a941 box17503_4_gram903_run16_eq (box17503_4_gram903_run24_eq)))

def box17503_4_gram903 : Tree 11 := .close 25 0x809484934093905295a192a14381a251a941403193a851a890a850a84398927691848493918384a1a3814381a081a9418031
private theorem box17503_4_gram903_checked : box17503_4_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram901_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram903_run (by decide +kernel)

def box17503_4_gram901 : Tree 11 := .split 18 0x918397a893a8a941918393a887a1a3717251a94187a5918375a1938151a8918484a1a381 1 8 (183961682953278) box17503_4_gram902 box17503_4_gram903
private theorem box17503_4_gram901_checked : box17503_4_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram897_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram901_run box17503_4_gram901_left_eq box17503_4_gram901_right_eq box17503_4_gram902_checked box17503_4_gram903_checked

def box17503_4_gram897 : Tree 11 := .split 4 0xa941918393819031 8 10 (-29759997443729) box17503_4_gram898 box17503_4_gram901
private theorem box17503_4_gram897_checked : box17503_4_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram896_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram897_run box17503_4_gram897_left_eq box17503_4_gram897_right_eq box17503_4_gram898_checked box17503_4_gram901_checked

private def box17503_4_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram896_right.bind (run row17503Orientation.signs 4 0x91a451a49381a371))).map Grid.toRows)
private def box17503_4_gram904_run0 : Option (Grid 11) := box17503_4_gram904_run0Rows.map Grid.ofRows
private theorem box17503_4_gram904_run0_eq : (box17503_4_gram896_right.bind (run row17503Orientation.signs 4 0x91a451a49381a371)) = box17503_4_gram904_run0 := by decide +kernel

private theorem box17503_4_gram904_run : box17503_4_gram896_right.bind (run row17503Orientation.signs 4 0x91a451a49381a371) = box17503_4_gram904_run0 :=
  box17503_4_gram904_run0_eq

private def box17503_4_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram904_run0 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram904_left : Option (Grid 11) := box17503_4_gram904_leftRows.map Grid.ofRows
private theorem box17503_4_gram904_left_eq : splitChild? row17503Orientation.signs box17503_4_gram904_run0 0 0 8 10 (-29759997443729) false = box17503_4_gram904_left := by decide +kernel

private def box17503_4_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram904_run0 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram904_right : Option (Grid 11) := box17503_4_gram904_rightRows.map Grid.ofRows
private theorem box17503_4_gram904_right_eq : splitChild? row17503Orientation.signs box17503_4_gram904_run0 0 0 8 10 (-29759997443729) true = box17503_4_gram904_right := by decide +kernel

private def box17503_4_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram904_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183a25193a851a8a381a941))).map Grid.toRows)
private def box17503_4_gram905_run0 : Option (Grid 11) := box17503_4_gram905_run0Rows.map Grid.ofRows
private theorem box17503_4_gram905_run0_eq : (box17503_4_gram904_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183a25193a851a8a381a941)) = box17503_4_gram905_run0 := by decide +kernel

private def box17503_4_gram905_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram905_run0.bind (run row17503Orientation.signs 4 0x918393a8a9419183))).map Grid.toRows)
private def box17503_4_gram905_run8 : Option (Grid 11) := box17503_4_gram905_run8Rows.map Grid.ofRows
private theorem box17503_4_gram905_run8_eq : (box17503_4_gram905_run0.bind (run row17503Orientation.signs 4 0x918393a8a9419183)) = box17503_4_gram905_run8 := by decide +kernel

private theorem box17503_4_gram905_run : box17503_4_gram904_left.bind (run row17503Orientation.signs 12 0x918393a8a941918393a8a9419183a25193a851a8a381a941) = box17503_4_gram905_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x918393a8a941918393a8a9419183a25193a851a8a381a941 box17503_4_gram905_run0_eq (box17503_4_gram905_run8_eq)

private def box17503_4_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram905_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram905_left : Option (Grid 11) := box17503_4_gram905_leftRows.map Grid.ofRows
private theorem box17503_4_gram905_left_eq : splitChild? row17503Orientation.signs box17503_4_gram905_run8 0 0 1 8 (183961682953278) false = box17503_4_gram905_left := by decide +kernel

private def box17503_4_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram905_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram905_right : Option (Grid 11) := box17503_4_gram905_rightRows.map Grid.ofRows
private theorem box17503_4_gram905_right_eq : splitChild? row17503Orientation.signs box17503_4_gram905_run8 0 0 1 8 (183961682953278) true = box17503_4_gram905_right := by decide +kernel

private def box17503_4_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram905_left.bind (run row17503Orientation.signs 8 0xa0414098905295a89285954354a14381a94182a093a853a851a850a8918484a1a381a08190318031))).map Grid.toRows)
private def box17503_4_gram906_run0 : Option (Grid 11) := box17503_4_gram906_run0Rows.map Grid.ofRows
private theorem box17503_4_gram906_run0_eq : (box17503_4_gram905_left.bind (run row17503Orientation.signs 8 0xa0414098905295a89285954354a14381a94182a093a853a851a850a8918484a1a381a08190318031)) = box17503_4_gram906_run0 := by decide +kernel

private def box17503_4_gram906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram906_run0.bind (run row17503Orientation.signs 8 0xa0414098905295a89285954354a14381a94182a093a853a8))).map Grid.toRows)
private def box17503_4_gram906_run8 : Option (Grid 11) := box17503_4_gram906_run8Rows.map Grid.ofRows
private theorem box17503_4_gram906_run8_eq : (box17503_4_gram906_run0.bind (run row17503Orientation.signs 8 0xa0414098905295a89285954354a14381a94182a093a853a8)) = box17503_4_gram906_run8 := by decide +kernel

private def box17503_4_gram906_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram906_run8.bind (run row17503Orientation.signs 4 0xa0414098905295a8))).map Grid.toRows)
private def box17503_4_gram906_run16 : Option (Grid 11) := box17503_4_gram906_run16Rows.map Grid.ofRows
private theorem box17503_4_gram906_run16_eq : (box17503_4_gram906_run8.bind (run row17503Orientation.signs 4 0xa0414098905295a8)) = box17503_4_gram906_run16 := by decide +kernel

private theorem box17503_4_gram906_run : box17503_4_gram905_left.bind (run row17503Orientation.signs 20 0xa0414098905295a89285954354a14381a94182a093a853a851a850a8918484a1a381a08190318031) = box17503_4_gram906_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa0414098905295a89285954354a14381a94182a093a853a851a850a8918484a1a381a08190318031 box17503_4_gram906_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa0414098905295a89285954354a14381a94182a093a853a8 box17503_4_gram906_run8_eq (box17503_4_gram906_run16_eq))

def box17503_4_gram906 : Tree 11 := .close 20 0xa0414098905295a89285954354a14381a94182a093a853a851a850a8918484a1a381a08190318031
private theorem box17503_4_gram906_checked : box17503_4_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram905_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram906_run (by decide +kernel)

private def box17503_4_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram905_right.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a850a8918384a150a140a1a381a081a94190318031))).map Grid.toRows)
private def box17503_4_gram907_run0 : Option (Grid 11) := box17503_4_gram907_run0Rows.map Grid.ofRows
private theorem box17503_4_gram907_run0_eq : (box17503_4_gram905_right.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a850a8918384a150a140a1a381a081a94190318031)) = box17503_4_gram907_run0 := by decide +kernel

private def box17503_4_gram907_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram907_run0.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a850a89183))).map Grid.toRows)
private def box17503_4_gram907_run8 : Option (Grid 11) := box17503_4_gram907_run8Rows.map Grid.ofRows
private theorem box17503_4_gram907_run8_eq : (box17503_4_gram907_run0.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a850a89183)) = box17503_4_gram907_run8 := by decide +kernel

private def box17503_4_gram907_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram907_run8.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a095a893a892859183954354a14381a251))).map Grid.toRows)
private def box17503_4_gram907_run16 : Option (Grid 11) := box17503_4_gram907_run16Rows.map Grid.ofRows
private theorem box17503_4_gram907_run16_eq : (box17503_4_gram907_run8.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a095a893a892859183954354a14381a251)) = box17503_4_gram907_run16 := by decide +kernel

private def box17503_4_gram907_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram907_run16.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a0))).map Grid.toRows)
private def box17503_4_gram907_run24 : Option (Grid 11) := box17503_4_gram907_run24Rows.map Grid.ofRows
private theorem box17503_4_gram907_run24_eq : (box17503_4_gram907_run16.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a0)) = box17503_4_gram907_run24 := by decide +kernel

private def box17503_4_gram907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram907_run24.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a8))).map Grid.toRows)
private def box17503_4_gram907_run32 : Option (Grid 11) := box17503_4_gram907_run32Rows.map Grid.ofRows
private theorem box17503_4_gram907_run32_eq : (box17503_4_gram907_run24.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a8)) = box17503_4_gram907_run32 := by decide +kernel

private def box17503_4_gram907_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram907_run32.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184))).map Grid.toRows)
private def box17503_4_gram907_run40 : Option (Grid 11) := box17503_4_gram907_run40Rows.map Grid.ofRows
private theorem box17503_4_gram907_run40_eq : (box17503_4_gram907_run32.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184)) = box17503_4_gram907_run40 := by decide +kernel

private def box17503_4_gram907_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram907_run40.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8))).map Grid.toRows)
private def box17503_4_gram907_run48 : Option (Grid 11) := box17503_4_gram907_run48Rows.map Grid.ofRows
private theorem box17503_4_gram907_run48_eq : (box17503_4_gram907_run40.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8)) = box17503_4_gram907_run48 := by decide +kernel

private def box17503_4_gram907_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram907_run48.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041))).map Grid.toRows)
private def box17503_4_gram907_run56 : Option (Grid 11) := box17503_4_gram907_run56Rows.map Grid.ofRows
private theorem box17503_4_gram907_run56_eq : (box17503_4_gram907_run48.bind (run row17503Orientation.signs 8 0x9052504292a150a1a2514251a941a041)) = box17503_4_gram907_run56 := by decide +kernel

private theorem box17503_4_gram907_run : box17503_4_gram905_right.bind (run row17503Orientation.signs 64 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a850a8918384a150a140a1a381a081a94190318031) = box17503_4_gram907_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a850a8918384a150a140a1a381a081a94190318031 box17503_4_gram907_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a850a89183 box17503_4_gram907_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a095a893a892859183954354a14381a251 box17503_4_gram907_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a0 box17503_4_gram907_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a8 box17503_4_gram907_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184 box17503_4_gram907_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8 box17503_4_gram907_run48_eq (box17503_4_gram907_run56_eq)))))))

def box17503_4_gram907 : Tree 11 := .close 64 0x9052504292a150a1a2514251a941a041904121a0a98091409130952090a850a8a2984298a09840988295a28592859184a943905240a14381a04182a0849095a84098a2859285849390439052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a850a8918384a150a140a1a381a081a94190318031
private theorem box17503_4_gram907_checked : box17503_4_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram905_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram907_run (by decide +kernel)

def box17503_4_gram905 : Tree 11 := .split 12 0x918393a8a941918393a8a9419183a25193a851a8a381a941 1 8 (183961682953278) box17503_4_gram906 box17503_4_gram907
private theorem box17503_4_gram905_checked : box17503_4_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram904_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram905_run box17503_4_gram905_left_eq box17503_4_gram905_right_eq box17503_4_gram906_checked box17503_4_gram907_checked

private def box17503_4_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram904_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a381a9419031))).map Grid.toRows)
private def box17503_4_gram908_run0 : Option (Grid 11) := box17503_4_gram908_run0Rows.map Grid.ofRows
private theorem box17503_4_gram908_run0_eq : (box17503_4_gram904_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a381a9419031)) = box17503_4_gram908_run0 := by decide +kernel

private theorem box17503_4_gram908_run : box17503_4_gram904_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a381a9419031) = box17503_4_gram908_run0 :=
  box17503_4_gram908_run0_eq

private def box17503_4_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram908_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram908_left : Option (Grid 11) := box17503_4_gram908_leftRows.map Grid.ofRows
private theorem box17503_4_gram908_left_eq : splitChild? row17503Orientation.signs box17503_4_gram908_run0 0 0 1 8 (183961682953278) false = box17503_4_gram908_left := by decide +kernel

private def box17503_4_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram908_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram908_right : Option (Grid 11) := box17503_4_gram908_rightRows.map Grid.ofRows
private theorem box17503_4_gram908_right_eq : splitChild? row17503Orientation.signs box17503_4_gram908_run0 0 0 1 8 (183961682953278) true = box17503_4_gram908_right := by decide +kernel

private def box17503_4_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram908_left.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a2989276a28592857251a94182a097a891a89183954387a175a154a1a251a941215093a853a851a850a8918487a384a1a3814381a081a9418031))).map Grid.toRows)
private def box17503_4_gram909_run0 : Option (Grid 11) := box17503_4_gram909_run0Rows.map Grid.ofRows
private theorem box17503_4_gram909_run0_eq : (box17503_4_gram908_left.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a2989276a28592857251a94182a097a891a89183954387a175a154a1a251a941215093a853a851a850a8918487a384a1a3814381a081a9418031)) = box17503_4_gram909_run0 := by decide +kernel

private def box17503_4_gram909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram909_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a2989276a28592857251a94182a097a891a89183954387a175a154a1a251a941215093a853a851a850a8))).map Grid.toRows)
private def box17503_4_gram909_run8 : Option (Grid 11) := box17503_4_gram909_run8Rows.map Grid.ofRows
private theorem box17503_4_gram909_run8_eq : (box17503_4_gram909_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a2989276a28592857251a94182a097a891a89183954387a175a154a1a251a941215093a853a851a850a8)) = box17503_4_gram909_run8 := by decide +kernel

private def box17503_4_gram909_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram909_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a2989276a28592857251a94182a097a891a89183954387a175a1))).map Grid.toRows)
private def box17503_4_gram909_run16 : Option (Grid 11) := box17503_4_gram909_run16Rows.map Grid.ofRows
private theorem box17503_4_gram909_run16_eq : (box17503_4_gram909_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a2989276a28592857251a94182a097a891a89183954387a175a1)) = box17503_4_gram909_run16 := by decide +kernel

private def box17503_4_gram909_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram909_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a2989276a28592857251))).map Grid.toRows)
private def box17503_4_gram909_run24 : Option (Grid 11) := box17503_4_gram909_run24Rows.map Grid.ofRows
private theorem box17503_4_gram909_run24_eq : (box17503_4_gram909_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a891a8a2989276a28592857251)) = box17503_4_gram909_run24 := by decide +kernel

private def box17503_4_gram909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram909_run24.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_4_gram909_run32 : Option (Grid 11) := box17503_4_gram909_run32Rows.map Grid.ofRows
private theorem box17503_4_gram909_run32_eq : (box17503_4_gram909_run24.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_4_gram909_run32 := by decide +kernel

private theorem box17503_4_gram909_run : box17503_4_gram908_left.bind (run row17503Orientation.signs 34 0x312032a921a993a891a8a2989276a28592857251a94182a097a891a89183954387a175a154a1a251a941215093a853a851a850a8918487a384a1a3814381a081a9418031) = box17503_4_gram909_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x312032a921a993a891a8a2989276a28592857251a94182a097a891a89183954387a175a154a1a251a941215093a853a851a850a8918487a384a1a3814381a081a9418031 box17503_4_gram909_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a921a993a891a8a2989276a28592857251a94182a097a891a89183954387a175a154a1a251a941215093a853a851a850a8 box17503_4_gram909_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a993a891a8a2989276a28592857251a94182a097a891a89183954387a175a1 box17503_4_gram909_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a993a891a8a2989276a28592857251 box17503_4_gram909_run24_eq (box17503_4_gram909_run32_eq))))

def box17503_4_gram909 : Tree 11 := .close 34 0x312032a921a993a891a8a2989276a28592857251a94182a097a891a89183954387a175a154a1a251a941215093a853a851a850a8918487a384a1a3814381a081a9418031
private theorem box17503_4_gram909_checked : box17503_4_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram908_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram909_run (by decide +kernel)

private def box17503_4_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram908_right.bind (run row17503Orientation.signs 8 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493918395434381a94182a093a891a88493918354a14381a251a94193a853a851a89184918384a1a381a0815081a9418031))).map Grid.toRows)
private def box17503_4_gram910_run0 : Option (Grid 11) := box17503_4_gram910_run0Rows.map Grid.ofRows
private theorem box17503_4_gram910_run0_eq : (box17503_4_gram908_right.bind (run row17503Orientation.signs 8 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493918395434381a94182a093a891a88493918354a14381a251a94193a853a851a89184918384a1a381a0815081a9418031)) = box17503_4_gram910_run0 := by decide +kernel

private def box17503_4_gram910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram910_run0.bind (run row17503Orientation.signs 8 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493918395434381a94182a093a891a88493918354a14381a251a94193a853a851a8))).map Grid.toRows)
private def box17503_4_gram910_run8 : Option (Grid 11) := box17503_4_gram910_run8Rows.map Grid.ofRows
private theorem box17503_4_gram910_run8_eq : (box17503_4_gram910_run0.bind (run row17503Orientation.signs 8 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493918395434381a94182a093a891a88493918354a14381a251a94193a853a851a8)) = box17503_4_gram910_run8 := by decide +kernel

private def box17503_4_gram910_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram910_run8.bind (run row17503Orientation.signs 8 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493918395434381a94182a093a891a88493))).map Grid.toRows)
private def box17503_4_gram910_run16 : Option (Grid 11) := box17503_4_gram910_run16Rows.map Grid.ofRows
private theorem box17503_4_gram910_run16_eq : (box17503_4_gram910_run8.bind (run row17503Orientation.signs 8 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493918395434381a94182a093a891a88493)) = box17503_4_gram910_run16 := by decide +kernel

private def box17503_4_gram910_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram910_run16.bind (run row17503Orientation.signs 8 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493))).map Grid.toRows)
private def box17503_4_gram910_run24 : Option (Grid 11) := box17503_4_gram910_run24Rows.map Grid.ofRows
private theorem box17503_4_gram910_run24_eq : (box17503_4_gram910_run16.bind (run row17503Orientation.signs 8 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493)) = box17503_4_gram910_run24 := by decide +kernel

private def box17503_4_gram910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram910_run24.bind (run row17503Orientation.signs 6 0x905295a892a890a850a8a285))).map Grid.toRows)
private def box17503_4_gram910_run32 : Option (Grid 11) := box17503_4_gram910_run32Rows.map Grid.ofRows
private theorem box17503_4_gram910_run32_eq : (box17503_4_gram910_run24.bind (run row17503Orientation.signs 6 0x905295a892a890a850a8a285)) = box17503_4_gram910_run32 := by decide +kernel

private theorem box17503_4_gram910_run : box17503_4_gram908_right.bind (run row17503Orientation.signs 38 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493918395434381a94182a093a891a88493918354a14381a251a94193a853a851a89184918384a1a381a0815081a9418031) = box17503_4_gram910_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493918395434381a94182a093a891a88493918354a14381a251a94193a853a851a89184918384a1a381a0815081a9418031 box17503_4_gram910_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493918395434381a94182a093a891a88493918354a14381a251a94193a853a851a8 box17503_4_gram910_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493918395434381a94182a093a891a88493 box17503_4_gram910_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493 box17503_4_gram910_run24_eq (box17503_4_gram910_run32_eq))))

def box17503_4_gram910 : Tree 11 := .close 38 0x905295a892a890a850a8a28595434381a94182a091a8a28592858493918395434381a94182a093a891a88493918354a14381a251a94193a853a851a89184918384a1a381a0815081a9418031
private theorem box17503_4_gram910_checked : box17503_4_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram908_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram910_run (by decide +kernel)

def box17503_4_gram908 : Tree 11 := .split 8 0x918393a8a941918393a8a381a9419031 1 8 (183961682953278) box17503_4_gram909 box17503_4_gram910
private theorem box17503_4_gram908_checked : box17503_4_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram904_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram908_run box17503_4_gram908_left_eq box17503_4_gram908_right_eq box17503_4_gram909_checked box17503_4_gram910_checked

def box17503_4_gram904 : Tree 11 := .split 4 0x91a451a49381a371 8 10 (-29759997443729) box17503_4_gram905 box17503_4_gram908
private theorem box17503_4_gram904_checked : box17503_4_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram896_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram904_run box17503_4_gram904_left_eq box17503_4_gram904_right_eq box17503_4_gram905_checked box17503_4_gram908_checked

def box17503_4_gram896 : Tree 11 := .split 4 0x9183938191838431 1 10 (132287420100097) box17503_4_gram897 box17503_4_gram904
private theorem box17503_4_gram896_checked : box17503_4_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram888_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram896_run box17503_4_gram896_left_eq box17503_4_gram896_right_eq box17503_4_gram897_checked box17503_4_gram904_checked

def box17503_4_gram888 : Tree 11 := .split 4 0x91a451a440a1a041 1 8 (171556306646228) box17503_4_gram889 box17503_4_gram896
private theorem box17503_4_gram888_checked : box17503_4_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram876_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram888_run box17503_4_gram888_left_eq box17503_4_gram888_right_eq box17503_4_gram889_checked box17503_4_gram896_checked

def box17503_4_gram876 : Tree 11 := .split 0 0x0 1 10 (119471492268051) box17503_4_gram877 box17503_4_gram888
theorem box17503_4_gram876_checked : box17503_4_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram875_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram876_run box17503_4_gram876_left_eq box17503_4_gram876_right_eq box17503_4_gram877_checked box17503_4_gram888_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

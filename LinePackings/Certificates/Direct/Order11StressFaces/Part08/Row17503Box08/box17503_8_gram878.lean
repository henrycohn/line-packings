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
private theorem box17503_8_gram878_run : box17503_8_gram877_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram877_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram877_left

private def box17503_8_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram877_left 0 0 8 10 (-46612339976207) false).map Grid.toRows)
private def box17503_8_gram878_left : Option (Grid 11) := box17503_8_gram878_leftRows.map Grid.ofRows
private theorem box17503_8_gram878_left_eq : splitChild? row17503Orientation.signs box17503_8_gram877_left 0 0 8 10 (-46612339976207) false = box17503_8_gram878_left := by decide +kernel

private def box17503_8_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram877_left 0 0 8 10 (-46612339976207) true).map Grid.toRows)
private def box17503_8_gram878_right : Option (Grid 11) := box17503_8_gram878_rightRows.map Grid.ofRows
private theorem box17503_8_gram878_right_eq : splitChild? row17503Orientation.signs box17503_8_gram877_left 0 0 8 10 (-46612339976207) true = box17503_8_gram878_right := by decide +kernel

private theorem box17503_8_gram879_run : box17503_8_gram878_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram878_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram878_left

private def box17503_8_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram878_left 0 0 1 8 (51238083071855) false).map Grid.toRows)
private def box17503_8_gram879_left : Option (Grid 11) := box17503_8_gram879_leftRows.map Grid.ofRows
private theorem box17503_8_gram879_left_eq : splitChild? row17503Orientation.signs box17503_8_gram878_left 0 0 1 8 (51238083071855) false = box17503_8_gram879_left := by decide +kernel

private def box17503_8_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram878_left 0 0 1 8 (51238083071855) true).map Grid.toRows)
private def box17503_8_gram879_right : Option (Grid 11) := box17503_8_gram879_rightRows.map Grid.ofRows
private theorem box17503_8_gram879_right_eq : splitChild? row17503Orientation.signs box17503_8_gram878_left 0 0 1 8 (51238083071855) true = box17503_8_gram879_right := by decide +kernel

private def box17503_8_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram879_left.bind (run row17503Orientation.signs 8 0x8041403184a04310a0414031a18043104381a081a071403184a143817081))).map Grid.toRows)
private def box17503_8_gram880_run0 : Option (Grid 11) := box17503_8_gram880_run0Rows.map Grid.ofRows
private theorem box17503_8_gram880_run0_eq : (box17503_8_gram879_left.bind (run row17503Orientation.signs 8 0x8041403184a04310a0414031a18043104381a081a071403184a143817081)) = box17503_8_gram880_run0 := by decide +kernel

private def box17503_8_gram880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram880_run0.bind (run row17503Orientation.signs 7 0x8041403184a04310a0414031a180))).map Grid.toRows)
private def box17503_8_gram880_run8 : Option (Grid 11) := box17503_8_gram880_run8Rows.map Grid.ofRows
private theorem box17503_8_gram880_run8_eq : (box17503_8_gram880_run0.bind (run row17503Orientation.signs 7 0x8041403184a04310a0414031a180)) = box17503_8_gram880_run8 := by decide +kernel

private theorem box17503_8_gram880_run : box17503_8_gram879_left.bind (run row17503Orientation.signs 15 0x8041403184a04310a0414031a18043104381a081a071403184a143817081) = box17503_8_gram880_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8041403184a04310a0414031a18043104381a081a071403184a143817081 box17503_8_gram880_run0_eq (box17503_8_gram880_run8_eq)

def box17503_8_gram880 : Tree 11 := .close 15 0x8041403184a04310a0414031a18043104381a081a071403184a143817081
private theorem box17503_8_gram880_checked : box17503_8_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram879_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram880_run (by decide +kernel)

private def box17503_8_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram879_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram881_run0 : Option (Grid 11) := box17503_8_gram881_run0Rows.map Grid.ofRows
private theorem box17503_8_gram881_run0_eq : (box17503_8_gram879_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram881_run0 := by decide +kernel

private theorem box17503_8_gram881_run : box17503_8_gram879_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram881_run0 :=
  box17503_8_gram881_run0_eq

private def box17503_8_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram881_run0 0 0 1 10 (122349429750258) false).map Grid.toRows)
private def box17503_8_gram881_left : Option (Grid 11) := box17503_8_gram881_leftRows.map Grid.ofRows
private theorem box17503_8_gram881_left_eq : splitChild? row17503Orientation.signs box17503_8_gram881_run0 0 0 1 10 (122349429750258) false = box17503_8_gram881_left := by decide +kernel

private def box17503_8_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram881_run0 0 0 1 10 (122349429750258) true).map Grid.toRows)
private def box17503_8_gram881_right : Option (Grid 11) := box17503_8_gram881_rightRows.map Grid.ofRows
private theorem box17503_8_gram881_right_eq : splitChild? row17503Orientation.signs box17503_8_gram881_run0 0 0 1 10 (122349429750258) true = box17503_8_gram881_right := by decide +kernel

private def box17503_8_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram881_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a1a28582a12130321021a0a21040a1a081a04140814031438184a1))).map Grid.toRows)
private def box17503_8_gram882_run0 : Option (Grid 11) := box17503_8_gram882_run0Rows.map Grid.ofRows
private theorem box17503_8_gram882_run0_eq : (box17503_8_gram881_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a1a28582a12130321021a0a21040a1a081a04140814031438184a1)) = box17503_8_gram882_run0 := by decide +kernel

private def box17503_8_gram882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram882_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a1a28582a12130321021a0))).map Grid.toRows)
private def box17503_8_gram882_run8 : Option (Grid 11) := box17503_8_gram882_run8Rows.map Grid.ofRows
private theorem box17503_8_gram882_run8_eq : (box17503_8_gram882_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a1a28582a12130321021a0)) = box17503_8_gram882_run8 := by decide +kernel

private def box17503_8_gram882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram882_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_8_gram882_run16 : Option (Grid 11) := box17503_8_gram882_run16Rows.map Grid.ofRows
private theorem box17503_8_gram882_run16_eq : (box17503_8_gram882_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_8_gram882_run16 := by decide +kernel

private theorem box17503_8_gram882_run : box17503_8_gram881_left.bind (run row17503Orientation.signs 19 0xa28582a0a28582a0a28582a1a28582a12130321021a0a21040a1a081a04140814031438184a1) = box17503_8_gram882_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a1a28582a12130321021a0a21040a1a081a04140814031438184a1 box17503_8_gram882_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a1a28582a12130321021a0 box17503_8_gram882_run8_eq (box17503_8_gram882_run16_eq))

private def box17503_8_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram882_run16 0 0 8 10 (-71858036567558) false).map Grid.toRows)
private def box17503_8_gram882_left : Option (Grid 11) := box17503_8_gram882_leftRows.map Grid.ofRows
private theorem box17503_8_gram882_left_eq : splitChild? row17503Orientation.signs box17503_8_gram882_run16 0 0 8 10 (-71858036567558) false = box17503_8_gram882_left := by decide +kernel

private def box17503_8_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram882_run16 0 0 8 10 (-71858036567558) true).map Grid.toRows)
private def box17503_8_gram882_right : Option (Grid 11) := box17503_8_gram882_rightRows.map Grid.ofRows
private theorem box17503_8_gram882_right_eq : splitChild? row17503Orientation.signs box17503_8_gram882_run16 0 0 8 10 (-71858036567558) true = box17503_8_gram882_right := by decide +kernel

private def box17503_8_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram882_left.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276a28591a492a172a1a98184a082a021303210a28591844081904184a082a042a02130321021a8a2859184408184a082a0))).map Grid.toRows)
private def box17503_8_gram883_run0 : Option (Grid 11) := box17503_8_gram883_run0Rows.map Grid.ofRows
private theorem box17503_8_gram883_run0_eq : (box17503_8_gram882_left.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276a28591a492a172a1a98184a082a021303210a28591844081904184a082a042a02130321021a8a2859184408184a082a0)) = box17503_8_gram883_run0 := by decide +kernel

private def box17503_8_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram883_run0.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276a28591a492a172a1a98184a082a021303210a28591844081904184a082a042a0))).map Grid.toRows)
private def box17503_8_gram883_run8 : Option (Grid 11) := box17503_8_gram883_run8Rows.map Grid.ofRows
private theorem box17503_8_gram883_run8_eq : (box17503_8_gram883_run0.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276a28591a492a172a1a98184a082a021303210a28591844081904184a082a042a0)) = box17503_8_gram883_run8 := by decide +kernel

private def box17503_8_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram883_run8.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276a28591a492a172a1a98184a082a02130))).map Grid.toRows)
private def box17503_8_gram883_run16 : Option (Grid 11) := box17503_8_gram883_run16Rows.map Grid.ofRows
private theorem box17503_8_gram883_run16_eq : (box17503_8_gram883_run8.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276a28591a492a172a1a98184a082a02130)) = box17503_8_gram883_run16 := by decide +kernel

private def box17503_8_gram883_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram883_run16.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276))).map Grid.toRows)
private def box17503_8_gram883_run24 : Option (Grid 11) := box17503_8_gram883_run24Rows.map Grid.ofRows
private theorem box17503_8_gram883_run24_eq : (box17503_8_gram883_run16.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276)) = box17503_8_gram883_run24 := by decide +kernel

private def box17503_8_gram883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram883_run24.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a4))).map Grid.toRows)
private def box17503_8_gram883_run32 : Option (Grid 11) := box17503_8_gram883_run32Rows.map Grid.ofRows
private theorem box17503_8_gram883_run32_eq : (box17503_8_gram883_run24.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a4)) = box17503_8_gram883_run32 := by decide +kernel

private def box17503_8_gram883_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram883_run32.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1))).map Grid.toRows)
private def box17503_8_gram883_run40 : Option (Grid 11) := box17503_8_gram883_run40Rows.map Grid.ofRows
private theorem box17503_8_gram883_run40_eq : (box17503_8_gram883_run32.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1)) = box17503_8_gram883_run40 := by decide +kernel

private def box17503_8_gram883_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram883_run40.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a9203210))).map Grid.toRows)
private def box17503_8_gram883_run48 : Option (Grid 11) := box17503_8_gram883_run48Rows.map Grid.ofRows
private theorem box17503_8_gram883_run48_eq : (box17503_8_gram883_run40.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a9203210)) = box17503_8_gram883_run48 := by decide +kernel

private def box17503_8_gram883_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram883_run48.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062))).map Grid.toRows)
private def box17503_8_gram883_run56 : Option (Grid 11) := box17503_8_gram883_run56Rows.map Grid.ofRows
private theorem box17503_8_gram883_run56_eq : (box17503_8_gram883_run48.bind (run row17503Orientation.signs 8 0xa9219180a940213032102198927692a491a49062)) = box17503_8_gram883_run56 := by decide +kernel

private def box17503_8_gram883_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram883_run56.bind (run row17503Orientation.signs 2 0xa9219180))).map Grid.toRows)
private def box17503_8_gram883_run64 : Option (Grid 11) := box17503_8_gram883_run64Rows.map Grid.ofRows
private theorem box17503_8_gram883_run64_eq : (box17503_8_gram883_run56.bind (run row17503Orientation.signs 2 0xa9219180)) = box17503_8_gram883_run64 := by decide +kernel

private theorem box17503_8_gram883_run : box17503_8_gram882_left.bind (run row17503Orientation.signs 66 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276a28591a492a172a1a98184a082a021303210a28591844081904184a082a042a02130321021a8a2859184408184a082a0) = box17503_8_gram883_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276a28591a492a172a1a98184a082a021303210a28591844081904184a082a042a02130321021a8a2859184408184a082a0 box17503_8_gram883_run0_eq (run_from_eq row17503Orientation.signs 8 50 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276a28591a492a172a1a98184a082a021303210a28591844081904184a082a042a0 box17503_8_gram883_run8_eq (run_from_eq row17503Orientation.signs 8 42 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276a28591a492a172a1a98184a082a02130 box17503_8_gram883_run16_eq (run_from_eq row17503Orientation.signs 8 34 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276 box17503_8_gram883_run24_eq (run_from_eq row17503Orientation.signs 8 26 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a4 box17503_8_gram883_run32_eq (run_from_eq row17503Orientation.signs 8 18 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1 box17503_8_gram883_run40_eq (run_from_eq row17503Orientation.signs 8 10 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a9203210 box17503_8_gram883_run48_eq (run_from_eq row17503Orientation.signs 8 2 0xa9219180a940213032102198927692a491a49062 box17503_8_gram883_run56_eq (box17503_8_gram883_run64_eq))))))))

def box17503_8_gram883 : Tree 11 := .close 66 0xa9219180a940213032102198927692a491a49062603292a172a142a1a9802130a92032104298927691a421a49062603292a172a1a98190812130321042989276a28591a421a472a1a98182a02130321042989276a28591a492a172a1a98184a082a021303210a28591844081904184a082a042a02130321021a8a2859184408184a082a0
private theorem box17503_8_gram883_checked : box17503_8_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram882_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram883_run (by decide +kernel)

private def box17503_8_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram882_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_8_gram884_run0 : Option (Grid 11) := box17503_8_gram884_run0Rows.map Grid.ofRows
private theorem box17503_8_gram884_run0_eq : (box17503_8_gram882_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_8_gram884_run0 := by decide +kernel

private theorem box17503_8_gram884_run : box17503_8_gram882_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_8_gram884_run0 :=
  box17503_8_gram884_run0_eq

def box17503_8_gram884 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_8_gram884_checked : box17503_8_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram882_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram884_run (by decide +kernel)

def box17503_8_gram882 : Tree 11 := .split 19 0xa28582a0a28582a0a28582a1a28582a12130321021a0a21040a1a081a04140814031438184a1 8 10 (-71858036567558) box17503_8_gram883 box17503_8_gram884
private theorem box17503_8_gram882_checked : box17503_8_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram881_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram882_run box17503_8_gram882_left_eq box17503_8_gram882_right_eq box17503_8_gram883_checked box17503_8_gram884_checked

private def box17503_8_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram881_right.bind (run row17503Orientation.signs 2 0x91a4a041))).map Grid.toRows)
private def box17503_8_gram885_run0 : Option (Grid 11) := box17503_8_gram885_run0Rows.map Grid.ofRows
private theorem box17503_8_gram885_run0_eq : (box17503_8_gram881_right.bind (run row17503Orientation.signs 2 0x91a4a041)) = box17503_8_gram885_run0 := by decide +kernel

private theorem box17503_8_gram885_run : box17503_8_gram881_right.bind (run row17503Orientation.signs 2 0x91a4a041) = box17503_8_gram885_run0 :=
  box17503_8_gram885_run0_eq

private def box17503_8_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram885_run0 0 0 8 10 (-71858036567558) false).map Grid.toRows)
private def box17503_8_gram885_left : Option (Grid 11) := box17503_8_gram885_leftRows.map Grid.ofRows
private theorem box17503_8_gram885_left_eq : splitChild? row17503Orientation.signs box17503_8_gram885_run0 0 0 8 10 (-71858036567558) false = box17503_8_gram885_left := by decide +kernel

private def box17503_8_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram885_run0 0 0 8 10 (-71858036567558) true).map Grid.toRows)
private def box17503_8_gram885_right : Option (Grid 11) := box17503_8_gram885_rightRows.map Grid.ofRows
private theorem box17503_8_gram885_right_eq : splitChild? row17503Orientation.signs box17503_8_gram885_run0 0 0 8 10 (-71858036567558) true = box17503_8_gram885_right := by decide +kernel

private theorem box17503_8_gram886_run : box17503_8_gram885_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram885_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram885_left

private def box17503_8_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram885_left 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram886_left : Option (Grid 11) := box17503_8_gram886_leftRows.map Grid.ofRows
private theorem box17503_8_gram886_left_eq : splitChild? row17503Orientation.signs box17503_8_gram885_left 0 0 1 8 (75712822480597) false = box17503_8_gram886_left := by decide +kernel

private def box17503_8_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram885_left 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram886_right : Option (Grid 11) := box17503_8_gram886_rightRows.map Grid.ofRows
private theorem box17503_8_gram886_right_eq : splitChild? row17503Orientation.signs box17503_8_gram885_left 0 0 1 8 (75712822480597) true = box17503_8_gram886_right := by decide +kernel

private def box17503_8_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram886_left.bind (run row17503Orientation.signs 8 0x9052908180419231403184a032a021a0958050a8a285938491849084438140819041804184a082a0a250a310431050a850a240a1a081))).map Grid.toRows)
private def box17503_8_gram887_run0 : Option (Grid 11) := box17503_8_gram887_run0Rows.map Grid.ofRows
private theorem box17503_8_gram887_run0_eq : (box17503_8_gram886_left.bind (run row17503Orientation.signs 8 0x9052908180419231403184a032a021a0958050a8a285938491849084438140819041804184a082a0a250a310431050a850a240a1a081)) = box17503_8_gram887_run0 := by decide +kernel

private def box17503_8_gram887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram887_run0.bind (run row17503Orientation.signs 8 0x9052908180419231403184a032a021a0958050a8a285938491849084438140819041804184a0))).map Grid.toRows)
private def box17503_8_gram887_run8 : Option (Grid 11) := box17503_8_gram887_run8Rows.map Grid.ofRows
private theorem box17503_8_gram887_run8_eq : (box17503_8_gram887_run0.bind (run row17503Orientation.signs 8 0x9052908180419231403184a032a021a0958050a8a285938491849084438140819041804184a0)) = box17503_8_gram887_run8 := by decide +kernel

private def box17503_8_gram887_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram887_run8.bind (run row17503Orientation.signs 8 0x9052908180419231403184a032a021a0958050a8a285))).map Grid.toRows)
private def box17503_8_gram887_run16 : Option (Grid 11) := box17503_8_gram887_run16Rows.map Grid.ofRows
private theorem box17503_8_gram887_run16_eq : (box17503_8_gram887_run8.bind (run row17503Orientation.signs 8 0x9052908180419231403184a032a021a0958050a8a285)) = box17503_8_gram887_run16 := by decide +kernel

private def box17503_8_gram887_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram887_run16.bind (run row17503Orientation.signs 3 0x905290818041))).map Grid.toRows)
private def box17503_8_gram887_run24 : Option (Grid 11) := box17503_8_gram887_run24Rows.map Grid.ofRows
private theorem box17503_8_gram887_run24_eq : (box17503_8_gram887_run16.bind (run row17503Orientation.signs 3 0x905290818041)) = box17503_8_gram887_run24 := by decide +kernel

private theorem box17503_8_gram887_run : box17503_8_gram886_left.bind (run row17503Orientation.signs 27 0x9052908180419231403184a032a021a0958050a8a285938491849084438140819041804184a082a0a250a310431050a850a240a1a081) = box17503_8_gram887_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9052908180419231403184a032a021a0958050a8a285938491849084438140819041804184a082a0a250a310431050a850a240a1a081 box17503_8_gram887_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9052908180419231403184a032a021a0958050a8a285938491849084438140819041804184a0 box17503_8_gram887_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9052908180419231403184a032a021a0958050a8a285 box17503_8_gram887_run16_eq (box17503_8_gram887_run24_eq)))

def box17503_8_gram887 : Tree 11 := .close 27 0x9052908180419231403184a032a021a0958050a8a285938491849084438140819041804184a082a0a250a310431050a850a240a1a081
private theorem box17503_8_gram887_checked : box17503_8_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram886_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram887_run (by decide +kernel)

private def box17503_8_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram886_right.bind (run row17503Orientation.signs 8 0x9084408184a051a8519891844081904184a051a050a840a1a0818031))).map Grid.toRows)
private def box17503_8_gram888_run0 : Option (Grid 11) := box17503_8_gram888_run0Rows.map Grid.ofRows
private theorem box17503_8_gram888_run0_eq : (box17503_8_gram886_right.bind (run row17503Orientation.signs 8 0x9084408184a051a8519891844081904184a051a050a840a1a0818031)) = box17503_8_gram888_run0 := by decide +kernel

private def box17503_8_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram888_run0.bind (run row17503Orientation.signs 6 0x9084408184a051a851989184))).map Grid.toRows)
private def box17503_8_gram888_run8 : Option (Grid 11) := box17503_8_gram888_run8Rows.map Grid.ofRows
private theorem box17503_8_gram888_run8_eq : (box17503_8_gram888_run0.bind (run row17503Orientation.signs 6 0x9084408184a051a851989184)) = box17503_8_gram888_run8 := by decide +kernel

private theorem box17503_8_gram888_run : box17503_8_gram886_right.bind (run row17503Orientation.signs 14 0x9084408184a051a8519891844081904184a051a050a840a1a0818031) = box17503_8_gram888_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9084408184a051a8519891844081904184a051a050a840a1a0818031 box17503_8_gram888_run0_eq (box17503_8_gram888_run8_eq)

private def box17503_8_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram888_run8 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram888_left : Option (Grid 11) := box17503_8_gram888_leftRows.map Grid.ofRows
private theorem box17503_8_gram888_left_eq : splitChild? row17503Orientation.signs box17503_8_gram888_run8 0 0 1 10 (134972278045933) false = box17503_8_gram888_left := by decide +kernel

private def box17503_8_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram888_run8 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram888_right : Option (Grid 11) := box17503_8_gram888_rightRows.map Grid.ofRows
private theorem box17503_8_gram888_right_eq : splitChild? row17503Orientation.signs box17503_8_gram888_run8 0 0 1 10 (134972278045933) true = box17503_8_gram888_right := by decide +kernel

private def box17503_8_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram888_left.bind (run row17503Orientation.signs 8 0x72a172919781873192a021a021a9a0877296a285928597a49184718387a174a1a98184a082a021a09580a2507430431070a8918487a350a2a381a081a251))).map Grid.toRows)
private def box17503_8_gram889_run0 : Option (Grid 11) := box17503_8_gram889_run0Rows.map Grid.ofRows
private theorem box17503_8_gram889_run0_eq : (box17503_8_gram888_left.bind (run row17503Orientation.signs 8 0x72a172919781873192a021a021a9a0877296a285928597a49184718387a174a1a98184a082a021a09580a2507430431070a8918487a350a2a381a081a251)) = box17503_8_gram889_run0 := by decide +kernel

private def box17503_8_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram889_run0.bind (run row17503Orientation.signs 8 0x72a172919781873192a021a021a9a0877296a285928597a49184718387a174a1a98184a082a021a09580a2507430))).map Grid.toRows)
private def box17503_8_gram889_run8 : Option (Grid 11) := box17503_8_gram889_run8Rows.map Grid.ofRows
private theorem box17503_8_gram889_run8_eq : (box17503_8_gram889_run0.bind (run row17503Orientation.signs 8 0x72a172919781873192a021a021a9a0877296a285928597a49184718387a174a1a98184a082a021a09580a2507430)) = box17503_8_gram889_run8 := by decide +kernel

private def box17503_8_gram889_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram889_run8.bind (run row17503Orientation.signs 8 0x72a172919781873192a021a021a9a0877296a285928597a49184718387a1))).map Grid.toRows)
private def box17503_8_gram889_run16 : Option (Grid 11) := box17503_8_gram889_run16Rows.map Grid.ofRows
private theorem box17503_8_gram889_run16_eq : (box17503_8_gram889_run8.bind (run row17503Orientation.signs 8 0x72a172919781873192a021a021a9a0877296a285928597a49184718387a1)) = box17503_8_gram889_run16 := by decide +kernel

private def box17503_8_gram889_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram889_run16.bind (run row17503Orientation.signs 7 0x72a172919781873192a021a021a9))).map Grid.toRows)
private def box17503_8_gram889_run24 : Option (Grid 11) := box17503_8_gram889_run24Rows.map Grid.ofRows
private theorem box17503_8_gram889_run24_eq : (box17503_8_gram889_run16.bind (run row17503Orientation.signs 7 0x72a172919781873192a021a021a9)) = box17503_8_gram889_run24 := by decide +kernel

private theorem box17503_8_gram889_run : box17503_8_gram888_left.bind (run row17503Orientation.signs 31 0x72a172919781873192a021a021a9a0877296a285928597a49184718387a174a1a98184a082a021a09580a2507430431070a8918487a350a2a381a081a251) = box17503_8_gram889_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x72a172919781873192a021a021a9a0877296a285928597a49184718387a174a1a98184a082a021a09580a2507430431070a8918487a350a2a381a081a251 box17503_8_gram889_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x72a172919781873192a021a021a9a0877296a285928597a49184718387a174a1a98184a082a021a09580a2507430 box17503_8_gram889_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x72a172919781873192a021a021a9a0877296a285928597a49184718387a1 box17503_8_gram889_run16_eq (box17503_8_gram889_run24_eq)))

def box17503_8_gram889 : Tree 11 := .close 31 0x72a172919781873192a021a021a9a0877296a285928597a49184718387a174a1a98184a082a021a09580a2507430431070a8918487a350a2a381a081a251
private theorem box17503_8_gram889_checked : box17503_8_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram888_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram889_run (by decide +kernel)

private def box17503_8_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram888_right.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a285a34182a0a25050a8918493814381a041))).map Grid.toRows)
private def box17503_8_gram890_run0 : Option (Grid 11) := box17503_8_gram890_run0Rows.map Grid.ofRows
private theorem box17503_8_gram890_run0_eq : (box17503_8_gram888_right.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a285a34182a0a25050a8918493814381a041)) = box17503_8_gram890_run0 := by decide +kernel

private def box17503_8_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram890_run0.bind (run row17503Orientation.signs 6 0x9052923132a021a09580a285))).map Grid.toRows)
private def box17503_8_gram890_run8 : Option (Grid 11) := box17503_8_gram890_run8Rows.map Grid.ofRows
private theorem box17503_8_gram890_run8_eq : (box17503_8_gram890_run0.bind (run row17503Orientation.signs 6 0x9052923132a021a09580a285)) = box17503_8_gram890_run8 := by decide +kernel

private theorem box17503_8_gram890_run : box17503_8_gram888_right.bind (run row17503Orientation.signs 14 0x9052923132a021a09580a285a34182a0a25050a8918493814381a041) = box17503_8_gram890_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9052923132a021a09580a285a34182a0a25050a8918493814381a041 box17503_8_gram890_run0_eq (box17503_8_gram890_run8_eq)

def box17503_8_gram890 : Tree 11 := .close 14 0x9052923132a021a09580a285a34182a0a25050a8918493814381a041
private theorem box17503_8_gram890_checked : box17503_8_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram888_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram890_run (by decide +kernel)

def box17503_8_gram888 : Tree 11 := .split 14 0x9084408184a051a8519891844081904184a051a050a840a1a0818031 1 10 (134972278045933) box17503_8_gram889 box17503_8_gram890
private theorem box17503_8_gram888_checked : box17503_8_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram886_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram888_run box17503_8_gram888_left_eq box17503_8_gram888_right_eq box17503_8_gram889_checked box17503_8_gram890_checked

def box17503_8_gram886 : Tree 11 := .split 0 0x0 1 8 (75712822480597) box17503_8_gram887 box17503_8_gram888
private theorem box17503_8_gram886_checked : box17503_8_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram885_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram886_run box17503_8_gram886_left_eq box17503_8_gram886_right_eq box17503_8_gram887_checked box17503_8_gram888_checked

private def box17503_8_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram885_right.bind (run row17503Orientation.signs 8 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381a34190418041403184a082a081a0a25021304310321050a891a4a9814381a081803184a081a021a091a440a1a981a081))).map Grid.toRows)
private def box17503_8_gram891_run0 : Option (Grid 11) := box17503_8_gram891_run0Rows.map Grid.ofRows
private theorem box17503_8_gram891_run0_eq : (box17503_8_gram885_right.bind (run row17503Orientation.signs 8 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381a34190418041403184a082a081a0a25021304310321050a891a4a9814381a081803184a081a021a091a440a1a981a081)) = box17503_8_gram891_run0 := by decide +kernel

private def box17503_8_gram891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram891_run0.bind (run row17503Orientation.signs 8 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381a34190418041403184a082a081a0a25021304310321050a891a4a9814381a081))).map Grid.toRows)
private def box17503_8_gram891_run8 : Option (Grid 11) := box17503_8_gram891_run8Rows.map Grid.ofRows
private theorem box17503_8_gram891_run8_eq : (box17503_8_gram891_run0.bind (run row17503Orientation.signs 8 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381a34190418041403184a082a081a0a25021304310321050a891a4a9814381a081)) = box17503_8_gram891_run8 := by decide +kernel

private def box17503_8_gram891_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram891_run8.bind (run row17503Orientation.signs 8 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381a34190418041403184a082a081a0a250))).map Grid.toRows)
private def box17503_8_gram891_run16 : Option (Grid 11) := box17503_8_gram891_run16Rows.map Grid.ofRows
private theorem box17503_8_gram891_run16_eq : (box17503_8_gram891_run8.bind (run row17503Orientation.signs 8 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381a34190418041403184a082a081a0a250)) = box17503_8_gram891_run16 := by decide +kernel

private def box17503_8_gram891_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram891_run16.bind (run row17503Orientation.signs 8 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381))).map Grid.toRows)
private def box17503_8_gram891_run24 : Option (Grid 11) := box17503_8_gram891_run24Rows.map Grid.ofRows
private theorem box17503_8_gram891_run24_eq : (box17503_8_gram891_run16.bind (run row17503Orientation.signs 8 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381)) = box17503_8_gram891_run24 := by decide +kernel

private def box17503_8_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram891_run24.bind (run row17503Orientation.signs 8 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a09580))).map Grid.toRows)
private def box17503_8_gram891_run32 : Option (Grid 11) := box17503_8_gram891_run32Rows.map Grid.ofRows
private theorem box17503_8_gram891_run32_eq : (box17503_8_gram891_run24.bind (run row17503Orientation.signs 8 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a09580)) = box17503_8_gram891_run32 := by decide +kernel

private def box17503_8_gram891_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram891_run32.bind (run row17503Orientation.signs 8 0x908490a28041403184a092a0a9404310a2859052a9814381))).map Grid.toRows)
private def box17503_8_gram891_run40 : Option (Grid 11) := box17503_8_gram891_run40Rows.map Grid.ofRows
private theorem box17503_8_gram891_run40_eq : (box17503_8_gram891_run32.bind (run row17503Orientation.signs 8 0x908490a28041403184a092a0a9404310a2859052a9814381)) = box17503_8_gram891_run40 := by decide +kernel

private def box17503_8_gram891_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram891_run40.bind (run row17503Orientation.signs 4 0x908490a280414031))).map Grid.toRows)
private def box17503_8_gram891_run48 : Option (Grid 11) := box17503_8_gram891_run48Rows.map Grid.ofRows
private theorem box17503_8_gram891_run48_eq : (box17503_8_gram891_run40.bind (run row17503Orientation.signs 4 0x908490a280414031)) = box17503_8_gram891_run48 := by decide +kernel

private theorem box17503_8_gram891_run : box17503_8_gram885_right.bind (run row17503Orientation.signs 52 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381a34190418041403184a082a081a0a25021304310321050a891a4a9814381a081803184a081a021a091a440a1a981a081) = box17503_8_gram891_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381a34190418041403184a082a081a0a25021304310321050a891a4a9814381a081803184a081a021a091a440a1a981a081 box17503_8_gram891_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381a34190418041403184a082a081a0a25021304310321050a891a4a9814381a081 box17503_8_gram891_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381a34190418041403184a082a081a0a250 box17503_8_gram891_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381 box17503_8_gram891_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a09580 box17503_8_gram891_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x908490a28041403184a092a0a9404310a2859052a9814381 box17503_8_gram891_run40_eq (box17503_8_gram891_run48_eq))))))

def box17503_8_gram891 : Tree 11 := .close 52 0x908490a28041403184a092a0a9404310a2859052a981438180419231403184a082a032a021a0958021304310321050a8a285908493814381a34190418041403184a082a081a0a25021304310321050a891a4a9814381a081803184a081a021a091a440a1a981a081
private theorem box17503_8_gram891_checked : box17503_8_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram885_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram891_run (by decide +kernel)

def box17503_8_gram885 : Tree 11 := .split 2 0x91a4a041 8 10 (-71858036567558) box17503_8_gram886 box17503_8_gram891
private theorem box17503_8_gram885_checked : box17503_8_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram881_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram885_run box17503_8_gram885_left_eq box17503_8_gram885_right_eq box17503_8_gram886_checked box17503_8_gram891_checked

def box17503_8_gram881 : Tree 11 := .split 1 0x8031 1 10 (122349429750258) box17503_8_gram882 box17503_8_gram885
private theorem box17503_8_gram881_checked : box17503_8_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram879_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram881_run box17503_8_gram881_left_eq box17503_8_gram881_right_eq box17503_8_gram882_checked box17503_8_gram885_checked

def box17503_8_gram879 : Tree 11 := .split 0 0x0 1 8 (51238083071855) box17503_8_gram880 box17503_8_gram881
private theorem box17503_8_gram879_checked : box17503_8_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram878_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram879_run box17503_8_gram879_left_eq box17503_8_gram879_right_eq box17503_8_gram880_checked box17503_8_gram881_checked

private def box17503_8_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram878_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_8_gram892_run0 : Option (Grid 11) := box17503_8_gram892_run0Rows.map Grid.ofRows
private theorem box17503_8_gram892_run0_eq : (box17503_8_gram878_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_8_gram892_run0 := by decide +kernel

private theorem box17503_8_gram892_run : box17503_8_gram878_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_8_gram892_run0 :=
  box17503_8_gram892_run0_eq

private def box17503_8_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram892_run0 0 0 1 8 (51238083071855) false).map Grid.toRows)
private def box17503_8_gram892_left : Option (Grid 11) := box17503_8_gram892_leftRows.map Grid.ofRows
private theorem box17503_8_gram892_left_eq : splitChild? row17503Orientation.signs box17503_8_gram892_run0 0 0 1 8 (51238083071855) false = box17503_8_gram892_left := by decide +kernel

private def box17503_8_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram892_run0 0 0 1 8 (51238083071855) true).map Grid.toRows)
private def box17503_8_gram892_right : Option (Grid 11) := box17503_8_gram892_rightRows.map Grid.ofRows
private theorem box17503_8_gram892_right_eq : splitChild? row17503Orientation.signs box17503_8_gram892_run0 0 0 1 8 (51238083071855) true = box17503_8_gram892_right := by decide +kernel

private def box17503_8_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram892_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081))).map Grid.toRows)
private def box17503_8_gram893_run0 : Option (Grid 11) := box17503_8_gram893_run0Rows.map Grid.ofRows
private theorem box17503_8_gram893_run0_eq : (box17503_8_gram892_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081)) = box17503_8_gram893_run0 := by decide +kernel

private theorem box17503_8_gram893_run : box17503_8_gram892_left.bind (run row17503Orientation.signs 7 0x8041403184a0431040a14381a081) = box17503_8_gram893_run0 :=
  box17503_8_gram893_run0_eq

def box17503_8_gram893 : Tree 11 := .close 7 0x8041403184a0431040a14381a081
private theorem box17503_8_gram893_checked : box17503_8_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram892_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram893_run (by decide +kernel)

private def box17503_8_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram892_right.bind (run row17503Orientation.signs 8 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031a18021304310a210321091844381a041403184a021a0a1804381a041403184a0a180431040a14381a081a08384a18031))).map Grid.toRows)
private def box17503_8_gram894_run0 : Option (Grid 11) := box17503_8_gram894_run0Rows.map Grid.ofRows
private theorem box17503_8_gram894_run0_eq : (box17503_8_gram892_right.bind (run row17503Orientation.signs 8 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031a18021304310a210321091844381a041403184a021a0a1804381a041403184a0a180431040a14381a081a08384a18031)) = box17503_8_gram894_run0 := by decide +kernel

private def box17503_8_gram894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram894_run0.bind (run row17503Orientation.signs 8 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031a18021304310a210321091844381a041403184a021a0a1804381a041403184a0))).map Grid.toRows)
private def box17503_8_gram894_run8 : Option (Grid 11) := box17503_8_gram894_run8Rows.map Grid.ofRows
private theorem box17503_8_gram894_run8_eq : (box17503_8_gram894_run0.bind (run row17503Orientation.signs 8 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031a18021304310a210321091844381a041403184a021a0a1804381a041403184a0)) = box17503_8_gram894_run8 := by decide +kernel

private def box17503_8_gram894_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram894_run8.bind (run row17503Orientation.signs 8 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031a18021304310a210321091844381a041))).map Grid.toRows)
private def box17503_8_gram894_run16 : Option (Grid 11) := box17503_8_gram894_run16Rows.map Grid.ofRows
private theorem box17503_8_gram894_run16_eq : (box17503_8_gram894_run8.bind (run row17503Orientation.signs 8 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031a18021304310a210321091844381a041)) = box17503_8_gram894_run16 := by decide +kernel

private def box17503_8_gram894_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram894_run16.bind (run row17503Orientation.signs 8 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031))).map Grid.toRows)
private def box17503_8_gram894_run24 : Option (Grid 11) := box17503_8_gram894_run24Rows.map Grid.ofRows
private theorem box17503_8_gram894_run24_eq : (box17503_8_gram894_run16.bind (run row17503Orientation.signs 8 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031)) = box17503_8_gram894_run24 := by decide +kernel

private def box17503_8_gram894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram894_run24.bind (run row17503Orientation.signs 8 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a041804184314031))).map Grid.toRows)
private def box17503_8_gram894_run32 : Option (Grid 11) := box17503_8_gram894_run32Rows.map Grid.ofRows
private theorem box17503_8_gram894_run32_eq : (box17503_8_gram894_run24.bind (run row17503Orientation.signs 8 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a041804184314031)) = box17503_8_gram894_run32 := by decide +kernel

private def box17503_8_gram894_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram894_run32.bind (run row17503Orientation.signs 8 0x932121303210219891a493848143923184a021a0a18021304310))).map Grid.toRows)
private def box17503_8_gram894_run40 : Option (Grid 11) := box17503_8_gram894_run40Rows.map Grid.ofRows
private theorem box17503_8_gram894_run40_eq : (box17503_8_gram894_run32.bind (run row17503Orientation.signs 8 0x932121303210219891a493848143923184a021a0a18021304310)) = box17503_8_gram894_run40 := by decide +kernel

private def box17503_8_gram894_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram894_run40.bind (run row17503Orientation.signs 5 0x932121303210219891a4))).map Grid.toRows)
private def box17503_8_gram894_run48 : Option (Grid 11) := box17503_8_gram894_run48Rows.map Grid.ofRows
private theorem box17503_8_gram894_run48_eq : (box17503_8_gram894_run40.bind (run row17503Orientation.signs 5 0x932121303210219891a4)) = box17503_8_gram894_run48 := by decide +kernel

private theorem box17503_8_gram894_run : box17503_8_gram892_right.bind (run row17503Orientation.signs 53 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031a18021304310a210321091844381a041403184a021a0a1804381a041403184a0a180431040a14381a081a08384a18031) = box17503_8_gram894_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031a18021304310a210321091844381a041403184a021a0a1804381a041403184a0a180431040a14381a081a08384a18031 box17503_8_gram894_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031a18021304310a210321091844381a041403184a021a0a1804381a041403184a0 box17503_8_gram894_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031a18021304310a210321091844381a041 box17503_8_gram894_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031 box17503_8_gram894_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a041804184314031 box17503_8_gram894_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x932121303210219891a493848143923184a021a0a18021304310 box17503_8_gram894_run40_eq (box17503_8_gram894_run48_eq))))))

def box17503_8_gram894 : Tree 11 := .close 53 0x932121303210219891a493848143923184a021a0a18021304310321091a493844381a04180418431403184a021a0a180431082a1a981a0414031a18021304310a210321091844381a041403184a021a0a1804381a041403184a0a180431040a14381a081a08384a18031
private theorem box17503_8_gram894_checked : box17503_8_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram892_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram894_run (by decide +kernel)

def box17503_8_gram892 : Tree 11 := .split 1 0x84a1 1 8 (51238083071855) box17503_8_gram893 box17503_8_gram894
private theorem box17503_8_gram892_checked : box17503_8_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram878_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram892_run box17503_8_gram892_left_eq box17503_8_gram892_right_eq box17503_8_gram893_checked box17503_8_gram894_checked

def box17503_8_gram878 : Tree 11 := .split 0 0x0 8 10 (-46612339976207) box17503_8_gram879 box17503_8_gram892
theorem box17503_8_gram878_checked : box17503_8_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram877_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram878_run box17503_8_gram878_left_eq box17503_8_gram878_right_eq box17503_8_gram879_checked box17503_8_gram892_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

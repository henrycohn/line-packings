module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box12.Bounds

/-! # Gram checks for row 30327 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30327_12_gram50_run : box30327_12_gram24_right.bind (run row30327Orientation.signs 0 0x0) = box30327_12_gram24_right :=
  run_from_zero row30327Orientation.signs 0 box30327_12_gram24_right

private def box30327_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram24_right 0 0 0 8 (163089952817594) false).map Grid.toRows)
private def box30327_12_gram50_left : Option (Grid 12) := box30327_12_gram50_leftRows.map Grid.ofRows
private theorem box30327_12_gram50_left_eq : splitChild? row30327Orientation.signs box30327_12_gram24_right 0 0 0 8 (163089952817594) false = box30327_12_gram50_left := by decide +kernel

private def box30327_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram24_right 0 0 0 8 (163089952817594) true).map Grid.toRows)
private def box30327_12_gram50_right : Option (Grid 12) := box30327_12_gram50_rightRows.map Grid.ofRows
private theorem box30327_12_gram50_right_eq : splitChild? row30327Orientation.signs box30327_12_gram24_right 0 0 0 8 (163089952817594) true = box30327_12_gram50_right := by decide +kernel

private theorem box30327_12_gram51_run : box30327_12_gram50_left.bind (run row30327Orientation.signs 0 0x0) = box30327_12_gram50_left :=
  run_from_zero row30327Orientation.signs 0 box30327_12_gram50_left

private def box30327_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram50_left 0 0 0 5 (185840251373117) false).map Grid.toRows)
private def box30327_12_gram51_left : Option (Grid 12) := box30327_12_gram51_leftRows.map Grid.ofRows
private theorem box30327_12_gram51_left_eq : splitChild? row30327Orientation.signs box30327_12_gram50_left 0 0 0 5 (185840251373117) false = box30327_12_gram51_left := by decide +kernel

private def box30327_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram50_left 0 0 0 5 (185840251373117) true).map Grid.toRows)
private def box30327_12_gram51_right : Option (Grid 12) := box30327_12_gram51_rightRows.map Grid.ofRows
private theorem box30327_12_gram51_right_eq : splitChild? row30327Orientation.signs box30327_12_gram50_left 0 0 0 5 (185840251373117) true = box30327_12_gram51_right := by decide +kernel

private def box30327_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram51_left.bind (run row30327Orientation.signs 9 0x42a664a260a25410421040a6a08560522150))).map Grid.toRows)
private def box30327_12_gram52_run0 : Option (Grid 12) := box30327_12_gram52_run0Rows.map Grid.ofRows
private theorem box30327_12_gram52_run0_eq : (box30327_12_gram51_left.bind (run row30327Orientation.signs 9 0x42a664a260a25410421040a6a08560522150)) = box30327_12_gram52_run0 := by decide +kernel

private theorem box30327_12_gram52_run : box30327_12_gram51_left.bind (run row30327Orientation.signs 9 0x42a664a260a25410421040a6a08560522150) = box30327_12_gram52_run0 :=
  box30327_12_gram52_run0_eq

private def box30327_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram52_run0 0 0 0 8 (140339654262071) false).map Grid.toRows)
private def box30327_12_gram52_left : Option (Grid 12) := box30327_12_gram52_leftRows.map Grid.ofRows
private theorem box30327_12_gram52_left_eq : splitChild? row30327Orientation.signs box30327_12_gram52_run0 0 0 0 8 (140339654262071) false = box30327_12_gram52_left := by decide +kernel

private def box30327_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram52_run0 0 0 0 8 (140339654262071) true).map Grid.toRows)
private def box30327_12_gram52_right : Option (Grid 12) := box30327_12_gram52_rightRows.map Grid.ofRows
private theorem box30327_12_gram52_right_eq : splitChild? row30327Orientation.signs box30327_12_gram52_run0 0 0 0 8 (140339654262071) true = box30327_12_gram52_right := by decide +kernel

private def box30327_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram52_left.bind (run row30327Orientation.signs 32 0xa640a4b8649740a67496b485769464a260a2a4824051a6b076b0b7a0b4a074a042a08250541074a942a640a6b085a08570b364a260a2a982a482a082b052a05280524051428082505410421092b642a640a6a2b582b5b28564a260a2a482a08280524051825082104210b2a840a6a0855482405181508210))).map Grid.toRows)
private def box30327_12_gram53_run0 : Option (Grid 12) := box30327_12_gram53_run0Rows.map Grid.ofRows
private theorem box30327_12_gram53_run0_eq : (box30327_12_gram52_left.bind (run row30327Orientation.signs 32 0xa640a4b8649740a67496b485769464a260a2a4824051a6b076b0b7a0b4a074a042a08250541074a942a640a6b085a08570b364a260a2a982a482a082b052a05280524051428082505410421092b642a640a6a2b582b5b28564a260a2a482a08280524051825082104210b2a840a6a0855482405181508210)) = box30327_12_gram53_run0 := by decide +kernel

private def box30327_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram53_run0.bind (run row30327Orientation.signs 28 0xa640a4b8649740a67496b485769464a260a2a4824051a6b076b0b7a0b4a074a042a08250541074a942a640a6b085a08570b364a260a2a982))).map Grid.toRows)
private def box30327_12_gram53_run32 : Option (Grid 12) := box30327_12_gram53_run32Rows.map Grid.ofRows
private theorem box30327_12_gram53_run32_eq : (box30327_12_gram53_run0.bind (run row30327Orientation.signs 28 0xa640a4b8649740a67496b485769464a260a2a4824051a6b076b0b7a0b4a074a042a08250541074a942a640a6b085a08570b364a260a2a982)) = box30327_12_gram53_run32 := by decide +kernel

private theorem box30327_12_gram53_run : box30327_12_gram52_left.bind (run row30327Orientation.signs 60 0xa640a4b8649740a67496b485769464a260a2a4824051a6b076b0b7a0b4a074a042a08250541074a942a640a6b085a08570b364a260a2a982a482a082b052a05280524051428082505410421092b642a640a6a2b582b5b28564a260a2a482a08280524051825082104210b2a840a6a0855482405181508210) = box30327_12_gram53_run32 :=
  run_from_eq row30327Orientation.signs 32 28 0xa640a4b8649740a67496b485769464a260a2a4824051a6b076b0b7a0b4a074a042a08250541074a942a640a6b085a08570b364a260a2a982a482a082b052a05280524051428082505410421092b642a640a6a2b582b5b28564a260a2a482a08280524051825082104210b2a840a6a0855482405181508210 box30327_12_gram53_run0_eq (box30327_12_gram53_run32_eq)

def box30327_12_gram53 : Tree 12 := .close 60 0xa640a4b8649740a67496b485769464a260a2a4824051a6b076b0b7a0b4a074a042a08250541074a942a640a6b085a08570b364a260a2a982a482a082b052a05280524051428082505410421092b642a640a6a2b582b5b28564a260a2a482a08280524051825082104210b2a840a6a0855482405181508210
private theorem box30327_12_gram53_checked : box30327_12_gram53.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram53_run (by decide +kernel)

private def box30327_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram52_right.bind (run row30327Orientation.signs 3 0x405154104085))).map Grid.toRows)
private def box30327_12_gram54_run0 : Option (Grid 12) := box30327_12_gram54_run0Rows.map Grid.ofRows
private theorem box30327_12_gram54_run0_eq : (box30327_12_gram52_right.bind (run row30327Orientation.signs 3 0x405154104085)) = box30327_12_gram54_run0 := by decide +kernel

private theorem box30327_12_gram54_run : box30327_12_gram52_right.bind (run row30327Orientation.signs 3 0x405154104085) = box30327_12_gram54_run0 :=
  box30327_12_gram54_run0_eq

private def box30327_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram54_run0 0 0 0 5 (174465102095355) false).map Grid.toRows)
private def box30327_12_gram54_left : Option (Grid 12) := box30327_12_gram54_leftRows.map Grid.ofRows
private theorem box30327_12_gram54_left_eq : splitChild? row30327Orientation.signs box30327_12_gram54_run0 0 0 0 5 (174465102095355) false = box30327_12_gram54_left := by decide +kernel

private def box30327_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram54_run0 0 0 0 5 (174465102095355) true).map Grid.toRows)
private def box30327_12_gram54_right : Option (Grid 12) := box30327_12_gram54_rightRows.map Grid.ofRows
private theorem box30327_12_gram54_right_eq : splitChild? row30327Orientation.signs box30327_12_gram54_run0 0 0 0 5 (174465102095355) true = box30327_12_gram54_right := by decide +kernel

private def box30327_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram54_left.bind (run row30327Orientation.signs 32 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3a08364a260a2405240519041a6b076b074a0534054104210a4b8b3a893a742a67496b485a38543857694b964a96464a260a291824052984281424051a6b076b074a05410421074a9a4b853a892b642a640a6a3b5b485b964a96470b364a260a2a982b052a05240515380534054104210a4b892b642a640a6a2b5b485a4854385b285986486a264a260a2a0524051b4a043808250815081405410421040a6a2b582b5b285b2a4825464a260a2a0514210b485b085a085a154a152405121505410))).map Grid.toRows)
private def box30327_12_gram55_run0 : Option (Grid 12) := box30327_12_gram55_run0Rows.map Grid.ofRows
private theorem box30327_12_gram55_run0_eq : (box30327_12_gram54_left.bind (run row30327Orientation.signs 32 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3a08364a260a2405240519041a6b076b074a0534054104210a4b8b3a893a742a67496b485a38543857694b964a96464a260a291824052984281424051a6b076b074a05410421074a9a4b853a892b642a640a6a3b5b485b964a96470b364a260a2a982b052a05240515380534054104210a4b892b642a640a6a2b5b485a4854385b285986486a264a260a2a0524051b4a043808250815081405410421040a6a2b582b5b285b2a4825464a260a2a0514210b485b085a085a154a152405121505410)) = box30327_12_gram55_run0 := by decide +kernel

private def box30327_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram55_run0.bind (run row30327Orientation.signs 32 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3a08364a260a2405240519041a6b076b074a0534054104210a4b8b3a893a742a67496b485a38543857694b964a96464a260a291824052984281424051a6b076b074a05410421074a9a4b853a892b642a640a6a3b5b485b964a96470b364a260a2a982b052a05240515380534054104210a4b892b642a640a6a2b5b485a4854385))).map Grid.toRows)
private def box30327_12_gram55_run32 : Option (Grid 12) := box30327_12_gram55_run32Rows.map Grid.ofRows
private theorem box30327_12_gram55_run32_eq : (box30327_12_gram55_run0.bind (run row30327Orientation.signs 32 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3a08364a260a2405240519041a6b076b074a0534054104210a4b8b3a893a742a67496b485a38543857694b964a96464a260a291824052984281424051a6b076b074a05410421074a9a4b853a892b642a640a6a3b5b485b964a96470b364a260a2a982b052a05240515380534054104210a4b892b642a640a6a2b5b485a4854385)) = box30327_12_gram55_run32 := by decide +kernel

private def box30327_12_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram55_run32.bind (run row30327Orientation.signs 32 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3a08364a260a2405240519041a6b076b074a0534054104210a4b8b3a893a742a67496b485a38543857694b964a96464a260a291824052984281424051a6b076b0))).map Grid.toRows)
private def box30327_12_gram55_run64 : Option (Grid 12) := box30327_12_gram55_run64Rows.map Grid.ofRows
private theorem box30327_12_gram55_run64_eq : (box30327_12_gram55_run32.bind (run row30327Orientation.signs 32 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3a08364a260a2405240519041a6b076b074a0534054104210a4b8b3a893a742a67496b485a38543857694b964a96464a260a291824052984281424051a6b076b0)) = box30327_12_gram55_run64 := by decide +kernel

private def box30327_12_gram55_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram55_run64.bind (run row30327Orientation.signs 32 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3))).map Grid.toRows)
private def box30327_12_gram55_run96 : Option (Grid 12) := box30327_12_gram55_run96Rows.map Grid.ofRows
private theorem box30327_12_gram55_run96_eq : (box30327_12_gram55_run64.bind (run row30327Orientation.signs 32 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3)) = box30327_12_gram55_run96 := by decide +kernel

private def box30327_12_gram55_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram55_run96.bind (run row30327Orientation.signs 8 0xa076a09595a490a460a4a694a074a054))).map Grid.toRows)
private def box30327_12_gram55_run128 : Option (Grid 12) := box30327_12_gram55_run128Rows.map Grid.ofRows
private theorem box30327_12_gram55_run128_eq : (box30327_12_gram55_run96.bind (run row30327Orientation.signs 8 0xa076a09595a490a460a4a694a074a054)) = box30327_12_gram55_run128 := by decide +kernel

private theorem box30327_12_gram55_run : box30327_12_gram54_left.bind (run row30327Orientation.signs 136 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3a08364a260a2405240519041a6b076b074a0534054104210a4b8b3a893a742a67496b485a38543857694b964a96464a260a291824052984281424051a6b076b074a05410421074a9a4b853a892b642a640a6a3b5b485b964a96470b364a260a2a982b052a05240515380534054104210a4b892b642a640a6a2b5b485a4854385b285986486a264a260a2a0524051b4a043808250815081405410421040a6a2b582b5b285b2a4825464a260a2a0514210b485b085a085a154a152405121505410) = box30327_12_gram55_run128 :=
  run_from_eq row30327Orientation.signs 32 104 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3a08364a260a2405240519041a6b076b074a0534054104210a4b8b3a893a742a67496b485a38543857694b964a96464a260a291824052984281424051a6b076b074a05410421074a9a4b853a892b642a640a6a3b5b485b964a96470b364a260a2a982b052a05240515380534054104210a4b892b642a640a6a2b5b485a4854385b285986486a264a260a2a0524051b4a043808250815081405410421040a6a2b582b5b285b2a4825464a260a2a0514210b485b085a085a154a152405121505410 box30327_12_gram55_run0_eq (run_from_eq row30327Orientation.signs 32 72 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3a08364a260a2405240519041a6b076b074a0534054104210a4b8b3a893a742a67496b485a38543857694b964a96464a260a291824052984281424051a6b076b074a05410421074a9a4b853a892b642a640a6a3b5b485b964a96470b364a260a2a982b052a05240515380534054104210a4b892b642a640a6a2b5b485a4854385 box30327_12_gram55_run32_eq (run_from_eq row30327Orientation.signs 32 40 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3a08364a260a2405240519041a6b076b074a0534054104210a4b8b3a893a742a67496b485a38543857694b964a96464a260a291824052984281424051a6b076b0 box30327_12_gram55_run64_eq (run_from_eq row30327Orientation.signs 32 8 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3 box30327_12_gram55_run96_eq (box30327_12_gram55_run128_eq))))

def box30327_12_gram55 : Tree 12 := .close 136 0xa076a09595a490a460a4a694a074a05495b390b370b360a2b05240524051a6b076b0b790a6907690a970b9605410a4b8b3a893a774969076a2b5b485a385b28595a460a47694a9648254a05490b370b3a08364a260a2405240519041a6b076b074a0534054104210a4b8b3a893a742a67496b485a38543857694b964a96464a260a291824052984281424051a6b076b074a05410421074a9a4b853a892b642a640a6a3b5b485b964a96470b364a260a2a982b052a05240515380534054104210a4b892b642a640a6a2b5b485a4854385b285986486a264a260a2a0524051b4a043808250815081405410421040a6a2b582b5b285b2a4825464a260a2a0514210b485b085a085a154a152405121505410
private theorem box30327_12_gram55_checked : box30327_12_gram55.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram55_run (by decide +kernel)

private def box30327_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram54_right.bind (run row30327Orientation.signs 25 0x5041542042a64052405164a05410a4b842a640a6b485a485a05464a260a24051b4a054104210b085a0854085405121505410))).map Grid.toRows)
private def box30327_12_gram56_run0 : Option (Grid 12) := box30327_12_gram56_run0Rows.map Grid.ofRows
private theorem box30327_12_gram56_run0_eq : (box30327_12_gram54_right.bind (run row30327Orientation.signs 25 0x5041542042a64052405164a05410a4b842a640a6b485a485a05464a260a24051b4a054104210b085a0854085405121505410)) = box30327_12_gram56_run0 := by decide +kernel

private theorem box30327_12_gram56_run : box30327_12_gram54_right.bind (run row30327Orientation.signs 25 0x5041542042a64052405164a05410a4b842a640a6b485a485a05464a260a24051b4a054104210b085a0854085405121505410) = box30327_12_gram56_run0 :=
  box30327_12_gram56_run0_eq

def box30327_12_gram56 : Tree 12 := .close 25 0x5041542042a64052405164a05410a4b842a640a6b485a485a05464a260a24051b4a054104210b085a0854085405121505410
private theorem box30327_12_gram56_checked : box30327_12_gram56.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram56_run (by decide +kernel)

def box30327_12_gram54 : Tree 12 := .split 3 0x405154104085 0 5 (174465102095355) box30327_12_gram55 box30327_12_gram56
private theorem box30327_12_gram54_checked : box30327_12_gram54.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram54_run box30327_12_gram54_left_eq box30327_12_gram54_right_eq box30327_12_gram55_checked box30327_12_gram56_checked

def box30327_12_gram52 : Tree 12 := .split 9 0x42a664a260a25410421040a6a08560522150 0 8 (140339654262071) box30327_12_gram53 box30327_12_gram54
private theorem box30327_12_gram52_checked : box30327_12_gram52.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram52_run box30327_12_gram52_left_eq box30327_12_gram52_right_eq box30327_12_gram53_checked box30327_12_gram54_checked

private def box30327_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram51_right.bind (run row30327Orientation.signs 25 0x40515410421042a621a5a15464a240515410421042a621a5a15464a240515410405154104051541042104085405154802150))).map Grid.toRows)
private def box30327_12_gram57_run0 : Option (Grid 12) := box30327_12_gram57_run0Rows.map Grid.ofRows
private theorem box30327_12_gram57_run0_eq : (box30327_12_gram51_right.bind (run row30327Orientation.signs 25 0x40515410421042a621a5a15464a240515410421042a621a5a15464a240515410405154104051541042104085405154802150)) = box30327_12_gram57_run0 := by decide +kernel

private theorem box30327_12_gram57_run : box30327_12_gram51_right.bind (run row30327Orientation.signs 25 0x40515410421042a621a5a15464a240515410421042a621a5a15464a240515410405154104051541042104085405154802150) = box30327_12_gram57_run0 :=
  box30327_12_gram57_run0_eq

private def box30327_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram57_run0 0 0 0 8 (140339654262071) false).map Grid.toRows)
private def box30327_12_gram57_left : Option (Grid 12) := box30327_12_gram57_leftRows.map Grid.ofRows
private theorem box30327_12_gram57_left_eq : splitChild? row30327Orientation.signs box30327_12_gram57_run0 0 0 0 8 (140339654262071) false = box30327_12_gram57_left := by decide +kernel

private def box30327_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram57_run0 0 0 0 8 (140339654262071) true).map Grid.toRows)
private def box30327_12_gram57_right : Option (Grid 12) := box30327_12_gram57_rightRows.map Grid.ofRows
private theorem box30327_12_gram57_right_eq : splitChild? row30327Orientation.signs box30327_12_gram57_run0 0 0 0 8 (140339654262071) true = box30327_12_gram57_right := by decide +kernel

private def box30327_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram57_left.bind (run row30327Orientation.signs 32 0xa4b842a621a5b485a485a15464a240a2a05240515410421042a6a2b5b4a521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421021a540a240515410421042a6a2b521a5b2858254a15464a240a254104210b2a842a621a5a2548254a15464a240a240515410421021a5a15440a240515410421040a2a085))).map Grid.toRows)
private def box30327_12_gram58_run0 : Option (Grid 12) := box30327_12_gram58_run0Rows.map Grid.ofRows
private theorem box30327_12_gram58_run0_eq : (box30327_12_gram57_left.bind (run row30327Orientation.signs 32 0xa4b842a621a5b485a485a15464a240a2a05240515410421042a6a2b5b4a521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421021a540a240515410421042a6a2b521a5b2858254a15464a240a254104210b2a842a621a5a2548254a15464a240a240515410421021a5a15440a240515410421040a2a085)) = box30327_12_gram58_run0 := by decide +kernel

private def box30327_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram58_run0.bind (run row30327Orientation.signs 32 0xa4b842a621a5b485a485a15464a240a2a05240515410421042a6a2b5b4a521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421021a540a2))).map Grid.toRows)
private def box30327_12_gram58_run32 : Option (Grid 12) := box30327_12_gram58_run32Rows.map Grid.ofRows
private theorem box30327_12_gram58_run32_eq : (box30327_12_gram58_run0.bind (run row30327Orientation.signs 32 0xa4b842a621a5b485a485a15464a240a2a05240515410421042a6a2b5b4a521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421021a540a2)) = box30327_12_gram58_run32 := by decide +kernel

private def box30327_12_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram58_run32.bind (run row30327Orientation.signs 32 0xa4b842a621a5b485a485a15464a240a2a05240515410421042a6a2b5b4a521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15440a2a05240515410421042a6a2b521a5a485))).map Grid.toRows)
private def box30327_12_gram58_run64 : Option (Grid 12) := box30327_12_gram58_run64Rows.map Grid.ofRows
private theorem box30327_12_gram58_run64_eq : (box30327_12_gram58_run32.bind (run row30327Orientation.signs 32 0xa4b842a621a5b485a485a15464a240a2a05240515410421042a6a2b5b4a521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15440a2a05240515410421042a6a2b521a5a485)) = box30327_12_gram58_run64 := by decide +kernel

private def box30327_12_gram58_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram58_run64.bind (run row30327Orientation.signs 10 0xa4b842a621a5b485a485a15464a240a2a0524051))).map Grid.toRows)
private def box30327_12_gram58_run96 : Option (Grid 12) := box30327_12_gram58_run96Rows.map Grid.ofRows
private theorem box30327_12_gram58_run96_eq : (box30327_12_gram58_run64.bind (run row30327Orientation.signs 10 0xa4b842a621a5b485a485a15464a240a2a0524051)) = box30327_12_gram58_run96 := by decide +kernel

private theorem box30327_12_gram58_run : box30327_12_gram57_left.bind (run row30327Orientation.signs 106 0xa4b842a621a5b485a485a15464a240a2a05240515410421042a6a2b5b4a521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421021a540a240515410421042a6a2b521a5b2858254a15464a240a254104210b2a842a621a5a2548254a15464a240a240515410421021a5a15440a240515410421040a2a085) = box30327_12_gram58_run96 :=
  run_from_eq row30327Orientation.signs 32 74 0xa4b842a621a5b485a485a15464a240a2a05240515410421042a6a2b5b4a521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421021a540a240515410421042a6a2b521a5b2858254a15464a240a254104210b2a842a621a5a2548254a15464a240a240515410421021a5a15440a240515410421040a2a085 box30327_12_gram58_run0_eq (run_from_eq row30327Orientation.signs 32 42 0xa4b842a621a5b485a485a15464a240a2a05240515410421042a6a2b5b4a521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421021a540a2 box30327_12_gram58_run32_eq (run_from_eq row30327Orientation.signs 32 10 0xa4b842a621a5b485a485a15464a240a2a05240515410421042a6a2b5b4a521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15440a2a05240515410421042a6a2b521a5a485 box30327_12_gram58_run64_eq (box30327_12_gram58_run96_eq)))

private def box30327_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram58_run96 0 0 0 5 (197215400650878) false).map Grid.toRows)
private def box30327_12_gram58_left : Option (Grid 12) := box30327_12_gram58_leftRows.map Grid.ofRows
private theorem box30327_12_gram58_left_eq : splitChild? row30327Orientation.signs box30327_12_gram58_run96 0 0 0 5 (197215400650878) false = box30327_12_gram58_left := by decide +kernel

private def box30327_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram58_run96 0 0 0 5 (197215400650878) true).map Grid.toRows)
private def box30327_12_gram58_right : Option (Grid 12) := box30327_12_gram58_rightRows.map Grid.ofRows
private theorem box30327_12_gram58_right_eq : splitChild? row30327Orientation.signs box30327_12_gram58_run96 0 0 0 5 (197215400650878) true = box30327_12_gram58_right := by decide +kernel

private def box30327_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram58_left.bind (run row30327Orientation.signs 8 0x5420541042a640a660a2a05240515410))).map Grid.toRows)
private def box30327_12_gram59_run0 : Option (Grid 12) := box30327_12_gram59_run0Rows.map Grid.ofRows
private theorem box30327_12_gram59_run0_eq : (box30327_12_gram58_left.bind (run row30327Orientation.signs 8 0x5420541042a640a660a2a05240515410)) = box30327_12_gram59_run0 := by decide +kernel

private theorem box30327_12_gram59_run : box30327_12_gram58_left.bind (run row30327Orientation.signs 8 0x5420541042a640a660a2a05240515410) = box30327_12_gram59_run0 :=
  box30327_12_gram59_run0_eq

def box30327_12_gram59 : Tree 12 := .close 8 0x5420541042a640a660a2a05240515410
private theorem box30327_12_gram59_checked : box30327_12_gram59.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box30327_12_gram59_run (by decide +kernel)

private def box30327_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram58_right.bind (run row30327Orientation.signs 3 0x504154204210))).map Grid.toRows)
private def box30327_12_gram60_run0 : Option (Grid 12) := box30327_12_gram60_run0Rows.map Grid.ofRows
private theorem box30327_12_gram60_run0_eq : (box30327_12_gram58_right.bind (run row30327Orientation.signs 3 0x504154204210)) = box30327_12_gram60_run0 := by decide +kernel

private theorem box30327_12_gram60_run : box30327_12_gram58_right.bind (run row30327Orientation.signs 3 0x504154204210) = box30327_12_gram60_run0 :=
  box30327_12_gram60_run0_eq

def box30327_12_gram60 : Tree 12 := .close 3 0x504154204210
private theorem box30327_12_gram60_checked : box30327_12_gram60.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram60_run (by decide +kernel)

def box30327_12_gram58 : Tree 12 := .split 106 0xa4b842a621a5b485a485a15464a240a2a05240515410421042a6a2b5b4a521a5a485b2858254a15464a240a2a05240515410421042a6a2b521a5a485b2858254a15440a2a05240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421021a540a240515410421042a6a2b521a5b2858254a15464a240a254104210b2a842a621a5a2548254a15464a240a240515410421021a5a15440a240515410421040a2a085 0 5 (197215400650878) box30327_12_gram59 box30327_12_gram60
private theorem box30327_12_gram58_checked : box30327_12_gram58.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram58_run box30327_12_gram58_left_eq box30327_12_gram58_right_eq box30327_12_gram59_checked box30327_12_gram60_checked

private def box30327_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram57_right.bind (run row30327Orientation.signs 5 0x50415420408540515480))).map Grid.toRows)
private def box30327_12_gram61_run0 : Option (Grid 12) := box30327_12_gram61_run0Rows.map Grid.ofRows
private theorem box30327_12_gram61_run0_eq : (box30327_12_gram57_right.bind (run row30327Orientation.signs 5 0x50415420408540515480)) = box30327_12_gram61_run0 := by decide +kernel

private theorem box30327_12_gram61_run : box30327_12_gram57_right.bind (run row30327Orientation.signs 5 0x50415420408540515480) = box30327_12_gram61_run0 :=
  box30327_12_gram61_run0_eq

def box30327_12_gram61 : Tree 12 := .close 5 0x50415420408540515480
private theorem box30327_12_gram61_checked : box30327_12_gram61.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram61_run (by decide +kernel)

def box30327_12_gram57 : Tree 12 := .split 25 0x40515410421042a621a5a15464a240515410421042a621a5a15464a240515410405154104051541042104085405154802150 0 8 (140339654262071) box30327_12_gram58 box30327_12_gram61
private theorem box30327_12_gram57_checked : box30327_12_gram57.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram57_run box30327_12_gram57_left_eq box30327_12_gram57_right_eq box30327_12_gram58_checked box30327_12_gram61_checked

def box30327_12_gram51 : Tree 12 := .split 0 0x0 0 5 (185840251373117) box30327_12_gram52 box30327_12_gram57
private theorem box30327_12_gram51_checked : box30327_12_gram51.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box30327_12_gram51_run box30327_12_gram51_left_eq box30327_12_gram51_right_eq box30327_12_gram52_checked box30327_12_gram57_checked

private def box30327_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram50_right.bind (run row30327Orientation.signs 32 0x769464a2a6b076b0b7a074a074967694a08464a260a2b05276a074a0421074a9a4b842a6a2b5b485a485b285a085b2a4a2548254a054805470b364a260a24051b4a042502150541042a6b485b085a08540515041541042104085))).map Grid.toRows)
private def box30327_12_gram62_run0 : Option (Grid 12) := box30327_12_gram62_run0Rows.map Grid.ofRows
private theorem box30327_12_gram62_run0_eq : (box30327_12_gram50_right.bind (run row30327Orientation.signs 32 0x769464a2a6b076b0b7a074a074967694a08464a260a2b05276a074a0421074a9a4b842a6a2b5b485a485b285a085b2a4a2548254a054805470b364a260a24051b4a042502150541042a6b485b085a08540515041541042104085)) = box30327_12_gram62_run0 := by decide +kernel

private def box30327_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram62_run0.bind (run row30327Orientation.signs 13 0x769464a2a6b076b0b7a074a074967694a08464a260a2b05276a0))).map Grid.toRows)
private def box30327_12_gram62_run32 : Option (Grid 12) := box30327_12_gram62_run32Rows.map Grid.ofRows
private theorem box30327_12_gram62_run32_eq : (box30327_12_gram62_run0.bind (run row30327Orientation.signs 13 0x769464a2a6b076b0b7a074a074967694a08464a260a2b05276a0)) = box30327_12_gram62_run32 := by decide +kernel

private theorem box30327_12_gram62_run : box30327_12_gram50_right.bind (run row30327Orientation.signs 45 0x769464a2a6b076b0b7a074a074967694a08464a260a2b05276a074a0421074a9a4b842a6a2b5b485a485b285a085b2a4a2548254a054805470b364a260a24051b4a042502150541042a6b485b085a08540515041541042104085) = box30327_12_gram62_run32 :=
  run_from_eq row30327Orientation.signs 32 13 0x769464a2a6b076b0b7a074a074967694a08464a260a2b05276a074a0421074a9a4b842a6a2b5b485a485b285a085b2a4a2548254a054805470b364a260a24051b4a042502150541042a6b485b085a08540515041541042104085 box30327_12_gram62_run0_eq (box30327_12_gram62_run32_eq)

def box30327_12_gram62 : Tree 12 := .close 45 0x769464a2a6b076b0b7a074a074967694a08464a260a2b05276a074a0421074a9a4b842a6a2b5b485a485b285a085b2a4a2548254a054805470b364a260a24051b4a042502150541042a6b485b085a08540515041541042104085
private theorem box30327_12_gram62_checked : box30327_12_gram62.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box30327_12_gram62_run (by decide +kernel)

def box30327_12_gram50 : Tree 12 := .split 0 0x0 0 8 (163089952817594) box30327_12_gram51 box30327_12_gram62
theorem box30327_12_gram50_checked : box30327_12_gram50.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram50_run box30327_12_gram50_left_eq box30327_12_gram50_right_eq box30327_12_gram51_checked box30327_12_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11387 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11387_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11387Pattern row11387Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11387_5_start : Option (Grid 12) := box11387_5_startRows.map Grid.ofRows
private theorem box11387_5_start_eq : (some (angleStart row11387Pattern row11387Cuts (205635062673177, 206004498580110))) = box11387_5_start := by decide +kernel

private def box11387_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_start.bind (run row11387Orientation.signs 15 0x213096b83276b263b37276323276763264a832769384a184a76276323270))).map Grid.toRows)
private def box11387_5_gram0_run0 : Option (Grid 12) := box11387_5_gram0_run0Rows.map Grid.ofRows
private theorem box11387_5_gram0_run0_eq : (box11387_5_start.bind (run row11387Orientation.signs 15 0x213096b83276b263b37276323276763264a832769384a184a76276323270)) = box11387_5_gram0_run0 := by decide +kernel

private theorem box11387_5_gram0_run : box11387_5_start.bind (run row11387Orientation.signs 15 0x213096b83276b263b37276323276763264a832769384a184a76276323270) = box11387_5_gram0_run0 :=
  box11387_5_gram0_run0_eq

private def box11387_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram0_run0 0 0 0 5 (111011129671358) false).map Grid.toRows)
private def box11387_5_gram0_left : Option (Grid 12) := box11387_5_gram0_leftRows.map Grid.ofRows
private theorem box11387_5_gram0_left_eq : splitChild? row11387Orientation.signs box11387_5_gram0_run0 0 0 0 5 (111011129671358) false = box11387_5_gram0_left := by decide +kernel

private def box11387_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram0_run0 0 0 0 5 (111011129671358) true).map Grid.toRows)
private def box11387_5_gram0_right : Option (Grid 12) := box11387_5_gram0_rightRows.map Grid.ofRows
private theorem box11387_5_gram0_right_eq : splitChild? row11387Orientation.signs box11387_5_gram0_run0 0 0 0 5 (111011129671358) true = box11387_5_gram0_right := by decide +kernel

private def box11387_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram0_left.bind (run row11387Orientation.signs 7 0x98a696b898a696b898a696b898a6))).map Grid.toRows)
private def box11387_5_gram1_run0 : Option (Grid 12) := box11387_5_gram1_run0Rows.map Grid.ofRows
private theorem box11387_5_gram1_run0_eq : (box11387_5_gram0_left.bind (run row11387Orientation.signs 7 0x98a696b898a696b898a696b898a6)) = box11387_5_gram1_run0 := by decide +kernel

private theorem box11387_5_gram1_run : box11387_5_gram0_left.bind (run row11387Orientation.signs 7 0x98a696b898a696b898a696b898a6) = box11387_5_gram1_run0 :=
  box11387_5_gram1_run0_eq

private def box11387_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram1_run0 0 0 3 5 (-111519089476331) false).map Grid.toRows)
private def box11387_5_gram1_left : Option (Grid 12) := box11387_5_gram1_leftRows.map Grid.ofRows
private theorem box11387_5_gram1_left_eq : splitChild? row11387Orientation.signs box11387_5_gram1_run0 0 0 3 5 (-111519089476331) false = box11387_5_gram1_left := by decide +kernel

private def box11387_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram1_run0 0 0 3 5 (-111519089476331) true).map Grid.toRows)
private def box11387_5_gram1_right : Option (Grid 12) := box11387_5_gram1_rightRows.map Grid.ofRows
private theorem box11387_5_gram1_right_eq : splitChild? row11387Orientation.signs box11387_5_gram1_run0 0 0 3 5 (-111519089476331) true = box11387_5_gram1_right := by decide +kernel

private def box11387_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram1_left.bind (run row11387Orientation.signs 30 0xa152513232414031214021304320a384324140312130432032414031402121304320a452645265323241403121304320324140314320403143204253))).map Grid.toRows)
private def box11387_5_gram2_run0 : Option (Grid 12) := box11387_5_gram2_run0Rows.map Grid.ofRows
private theorem box11387_5_gram2_run0_eq : (box11387_5_gram1_left.bind (run row11387Orientation.signs 30 0xa152513232414031214021304320a384324140312130432032414031402121304320a452645265323241403121304320324140314320403143204253)) = box11387_5_gram2_run0 := by decide +kernel

private theorem box11387_5_gram2_run : box11387_5_gram1_left.bind (run row11387Orientation.signs 30 0xa152513232414031214021304320a384324140312130432032414031402121304320a452645265323241403121304320324140314320403143204253) = box11387_5_gram2_run0 :=
  box11387_5_gram2_run0_eq

private def box11387_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram2_run0 0 0 0 5 (64997341954522) false).map Grid.toRows)
private def box11387_5_gram2_left : Option (Grid 12) := box11387_5_gram2_leftRows.map Grid.ofRows
private theorem box11387_5_gram2_left_eq : splitChild? row11387Orientation.signs box11387_5_gram2_run0 0 0 0 5 (64997341954522) false = box11387_5_gram2_left := by decide +kernel

private def box11387_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram2_run0 0 0 0 5 (64997341954522) true).map Grid.toRows)
private def box11387_5_gram2_right : Option (Grid 12) := box11387_5_gram2_rightRows.map Grid.ofRows
private theorem box11387_5_gram2_right_eq : splitChild? row11387Orientation.signs box11387_5_gram2_run0 0 0 0 5 (64997341954522) true = box11387_5_gram2_right := by decide +kernel

private def box11387_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram2_left.bind (run row11387Orientation.signs 32 0x61a881436432436140314210643243614031421061a881638143643261327032436140314021213051204210321061a8814364324361403121304210321064324361403121304210321061a881638143643261324361403121304210321061a881638143643261324361403121304210321061a8816381436432436140314210a1526432613243614031213043204210321061a8816381436432613240312130432042103210403121304320321087536152215021305310))).map Grid.toRows)
private def box11387_5_gram3_run0 : Option (Grid 12) := box11387_5_gram3_run0Rows.map Grid.ofRows
private theorem box11387_5_gram3_run0_eq : (box11387_5_gram2_left.bind (run row11387Orientation.signs 32 0x61a881436432436140314210643243614031421061a881638143643261327032436140314021213051204210321061a8814364324361403121304210321064324361403121304210321061a881638143643261324361403121304210321061a881638143643261324361403121304210321061a8816381436432436140314210a1526432613243614031213043204210321061a8816381436432613240312130432042103210403121304320321087536152215021305310)) = box11387_5_gram3_run0 := by decide +kernel

private def box11387_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram3_run0.bind (run row11387Orientation.signs 32 0x61a881436432436140314210643243614031421061a881638143643261327032436140314021213051204210321061a8814364324361403121304210321064324361403121304210321061a881638143643261324361403121304210321061a881638143643261324361403121304210321061a881638143))).map Grid.toRows)
private def box11387_5_gram3_run32 : Option (Grid 12) := box11387_5_gram3_run32Rows.map Grid.ofRows
private theorem box11387_5_gram3_run32_eq : (box11387_5_gram3_run0.bind (run row11387Orientation.signs 32 0x61a881436432436140314210643243614031421061a881638143643261327032436140314021213051204210321061a8814364324361403121304210321064324361403121304210321061a881638143643261324361403121304210321061a881638143643261324361403121304210321061a881638143)) = box11387_5_gram3_run32 := by decide +kernel

private def box11387_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram3_run32.bind (run row11387Orientation.signs 28 0x61a881436432436140314210643243614031421061a881638143643261327032436140314021213051204210321061a88143643243614031))).map Grid.toRows)
private def box11387_5_gram3_run64 : Option (Grid 12) := box11387_5_gram3_run64Rows.map Grid.ofRows
private theorem box11387_5_gram3_run64_eq : (box11387_5_gram3_run32.bind (run row11387Orientation.signs 28 0x61a881436432436140314210643243614031421061a881638143643261327032436140314021213051204210321061a88143643243614031)) = box11387_5_gram3_run64 := by decide +kernel

private theorem box11387_5_gram3_run : box11387_5_gram2_left.bind (run row11387Orientation.signs 92 0x61a881436432436140314210643243614031421061a881638143643261327032436140314021213051204210321061a8814364324361403121304210321064324361403121304210321061a881638143643261324361403121304210321061a881638143643261324361403121304210321061a8816381436432436140314210a1526432613243614031213043204210321061a8816381436432613240312130432042103210403121304320321087536152215021305310) = box11387_5_gram3_run64 :=
  run_from_eq row11387Orientation.signs 32 60 0x61a881436432436140314210643243614031421061a881638143643261327032436140314021213051204210321061a8814364324361403121304210321064324361403121304210321061a881638143643261324361403121304210321061a881638143643261324361403121304210321061a8816381436432436140314210a1526432613243614031213043204210321061a8816381436432613240312130432042103210403121304320321087536152215021305310 box11387_5_gram3_run0_eq (run_from_eq row11387Orientation.signs 32 28 0x61a881436432436140314210643243614031421061a881638143643261327032436140314021213051204210321061a8814364324361403121304210321064324361403121304210321061a881638143643261324361403121304210321061a881638143643261324361403121304210321061a881638143 box11387_5_gram3_run32_eq (box11387_5_gram3_run64_eq))

private def box11387_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram3_run64 0 0 3 5 (-142387694463538) false).map Grid.toRows)
private def box11387_5_gram3_left : Option (Grid 12) := box11387_5_gram3_leftRows.map Grid.ofRows
private theorem box11387_5_gram3_left_eq : splitChild? row11387Orientation.signs box11387_5_gram3_run64 0 0 3 5 (-142387694463538) false = box11387_5_gram3_left := by decide +kernel

private def box11387_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram3_run64 0 0 3 5 (-142387694463538) true).map Grid.toRows)
private def box11387_5_gram3_right : Option (Grid 12) := box11387_5_gram3_rightRows.map Grid.ofRows
private theorem box11387_5_gram3_right_eq : splitChild? row11387Orientation.signs box11387_5_gram3_run64 0 0 3 5 (-142387694463538) true = box11387_5_gram3_right := by decide +kernel

private def box11387_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram3_left.bind (run row11387Orientation.signs 4 0x4320321042532153))).map Grid.toRows)
private def box11387_5_gram4_run0 : Option (Grid 12) := box11387_5_gram4_run0Rows.map Grid.ofRows
private theorem box11387_5_gram4_run0_eq : (box11387_5_gram3_left.bind (run row11387Orientation.signs 4 0x4320321042532153)) = box11387_5_gram4_run0 := by decide +kernel

private theorem box11387_5_gram4_run : box11387_5_gram3_left.bind (run row11387Orientation.signs 4 0x4320321042532153) = box11387_5_gram4_run0 :=
  box11387_5_gram4_run0_eq

def box11387_5_gram4 : Tree 12 := .close 4 0x4320321042532153
private theorem box11387_5_gram4_checked : box11387_5_gram4.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box11387_5_gram4_run (by decide +kernel)

private def box11387_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram3_right.bind (run row11387Orientation.signs 32 0x61a464a3a483a1838143a43264326132a3814361a321817021304210321064b9b4a996a861a898a6a28663848273216396438143ba62a152b432a43264326132703293a1a38170818271436140318170213051204210321064a891a861a8a286b376b27672858475827321638143a372a15276327132613270327081827143614031a721748081702130321061a8a28672858273216381438043713270327081827143614031817061a872858143708182714361817061a8a7838273875381436432a381708143614210))).map Grid.toRows)
private def box11387_5_gram5_run0 : Option (Grid 12) := box11387_5_gram5_run0Rows.map Grid.ofRows
private theorem box11387_5_gram5_run0_eq : (box11387_5_gram3_right.bind (run row11387Orientation.signs 32 0x61a464a3a483a1838143a43264326132a3814361a321817021304210321064b9b4a996a861a898a6a28663848273216396438143ba62a152b432a43264326132703293a1a38170818271436140318170213051204210321064a891a861a8a286b376b27672858475827321638143a372a15276327132613270327081827143614031a721748081702130321061a8a28672858273216381438043713270327081827143614031817061a872858143708182714361817061a8a7838273875381436432a381708143614210)) = box11387_5_gram5_run0 := by decide +kernel

private def box11387_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram5_run0.bind (run row11387Orientation.signs 32 0x61a464a3a483a1838143a43264326132a3814361a321817021304210321064b9b4a996a861a898a6a28663848273216396438143ba62a152b432a43264326132703293a1a38170818271436140318170213051204210321064a891a861a8a286b376b27672858475827321638143a372a15276327132613270327081827143614031a721748081702130))).map Grid.toRows)
private def box11387_5_gram5_run32 : Option (Grid 12) := box11387_5_gram5_run32Rows.map Grid.ofRows
private theorem box11387_5_gram5_run32_eq : (box11387_5_gram5_run0.bind (run row11387Orientation.signs 32 0x61a464a3a483a1838143a43264326132a3814361a321817021304210321064b9b4a996a861a898a6a28663848273216396438143ba62a152b432a43264326132703293a1a38170818271436140318170213051204210321064a891a861a8a286b376b27672858475827321638143a372a15276327132613270327081827143614031a721748081702130)) = box11387_5_gram5_run32 := by decide +kernel

private def box11387_5_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram5_run32.bind (run row11387Orientation.signs 32 0x61a464a3a483a1838143a43264326132a3814361a321817021304210321064b9b4a996a861a898a6a28663848273216396438143ba62a152b432a43264326132703293a1a38170818271))).map Grid.toRows)
private def box11387_5_gram5_run64 : Option (Grid 12) := box11387_5_gram5_run64Rows.map Grid.ofRows
private theorem box11387_5_gram5_run64_eq : (box11387_5_gram5_run32.bind (run row11387Orientation.signs 32 0x61a464a3a483a1838143a43264326132a3814361a321817021304210321064b9b4a996a861a898a6a28663848273216396438143ba62a152b432a43264326132703293a1a38170818271)) = box11387_5_gram5_run64 := by decide +kernel

private def box11387_5_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram5_run64.bind (run row11387Orientation.signs 5 0x61a464a3a483a1838143))).map Grid.toRows)
private def box11387_5_gram5_run96 : Option (Grid 12) := box11387_5_gram5_run96Rows.map Grid.ofRows
private theorem box11387_5_gram5_run96_eq : (box11387_5_gram5_run64.bind (run row11387Orientation.signs 5 0x61a464a3a483a1838143)) = box11387_5_gram5_run96 := by decide +kernel

private theorem box11387_5_gram5_run : box11387_5_gram3_right.bind (run row11387Orientation.signs 101 0x61a464a3a483a1838143a43264326132a3814361a321817021304210321064b9b4a996a861a898a6a28663848273216396438143ba62a152b432a43264326132703293a1a38170818271436140318170213051204210321064a891a861a8a286b376b27672858475827321638143a372a15276327132613270327081827143614031a721748081702130321061a8a28672858273216381438043713270327081827143614031817061a872858143708182714361817061a8a7838273875381436432a381708143614210) = box11387_5_gram5_run96 :=
  run_from_eq row11387Orientation.signs 32 69 0x61a464a3a483a1838143a43264326132a3814361a321817021304210321064b9b4a996a861a898a6a28663848273216396438143ba62a152b432a43264326132703293a1a38170818271436140318170213051204210321064a891a861a8a286b376b27672858475827321638143a372a15276327132613270327081827143614031a721748081702130321061a8a28672858273216381438043713270327081827143614031817061a872858143708182714361817061a8a7838273875381436432a381708143614210 box11387_5_gram5_run0_eq (run_from_eq row11387Orientation.signs 32 37 0x61a464a3a483a1838143a43264326132a3814361a321817021304210321064b9b4a996a861a898a6a28663848273216396438143ba62a152b432a43264326132703293a1a38170818271436140318170213051204210321064a891a861a8a286b376b27672858475827321638143a372a15276327132613270327081827143614031a721748081702130 box11387_5_gram5_run32_eq (run_from_eq row11387Orientation.signs 32 5 0x61a464a3a483a1838143a43264326132a3814361a321817021304210321064b9b4a996a861a898a6a28663848273216396438143ba62a152b432a43264326132703293a1a38170818271 box11387_5_gram5_run64_eq (box11387_5_gram5_run96_eq)))

def box11387_5_gram5 : Tree 12 := .close 101 0x61a464a3a483a1838143a43264326132a3814361a321817021304210321064b9b4a996a861a898a6a28663848273216396438143ba62a152b432a43264326132703293a1a38170818271436140318170213051204210321064a891a861a8a286b376b27672858475827321638143a372a15276327132613270327081827143614031a721748081702130321061a8a28672858273216381438043713270327081827143614031817061a872858143708182714361817061a8a7838273875381436432a381708143614210
private theorem box11387_5_gram5_checked : box11387_5_gram5.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box11387_5_gram5_run (by decide +kernel)

def box11387_5_gram3 : Tree 12 := .split 92 0x61a881436432436140314210643243614031421061a881638143643261327032436140314021213051204210321061a8814364324361403121304210321064324361403121304210321061a881638143643261324361403121304210321061a881638143643261324361403121304210321061a8816381436432436140314210a1526432613243614031213043204210321061a8816381436432613240312130432042103210403121304320321087536152215021305310 3 5 (-142387694463538) box11387_5_gram4 box11387_5_gram5
private theorem box11387_5_gram3_checked : box11387_5_gram3.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11387_5_gram3_run box11387_5_gram3_left_eq box11387_5_gram3_right_eq box11387_5_gram4_checked box11387_5_gram5_checked

private def box11387_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram2_right.bind (run row11387Orientation.signs 32 0xa041a431a421a321a4804250a15032405140214051302130a3104310a28682738753824380435043a04140314250a3405340324043104053a452a152a052a0314031435042505130))).map Grid.toRows)
private def box11387_5_gram6_run0 : Option (Grid 12) := box11387_5_gram6_run0Rows.map Grid.ofRows
private theorem box11387_5_gram6_run0_eq : (box11387_5_gram2_right.bind (run row11387Orientation.signs 32 0xa041a431a421a321a4804250a15032405140214051302130a3104310a28682738753824380435043a04140314250a3405340324043104053a452a152a052a0314031435042505130)) = box11387_5_gram6_run0 := by decide +kernel

private def box11387_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram6_run0.bind (run row11387Orientation.signs 4 0xa041a431a421a321))).map Grid.toRows)
private def box11387_5_gram6_run32 : Option (Grid 12) := box11387_5_gram6_run32Rows.map Grid.ofRows
private theorem box11387_5_gram6_run32_eq : (box11387_5_gram6_run0.bind (run row11387Orientation.signs 4 0xa041a431a421a321)) = box11387_5_gram6_run32 := by decide +kernel

private theorem box11387_5_gram6_run : box11387_5_gram2_right.bind (run row11387Orientation.signs 36 0xa041a431a421a321a4804250a15032405140214051302130a3104310a28682738753824380435043a04140314250a3405340324043104053a452a152a052a0314031435042505130) = box11387_5_gram6_run32 :=
  run_from_eq row11387Orientation.signs 32 4 0xa041a431a421a321a4804250a15032405140214051302130a3104310a28682738753824380435043a04140314250a3405340324043104053a452a152a052a0314031435042505130 box11387_5_gram6_run0_eq (box11387_5_gram6_run32_eq)

def box11387_5_gram6 : Tree 12 := .close 36 0xa041a431a421a321a4804250a15032405140214051302130a3104310a28682738753824380435043a04140314250a3405340324043104053a452a152a052a0314031435042505130
private theorem box11387_5_gram6_checked : box11387_5_gram6.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box11387_5_gram6_run (by decide +kernel)

def box11387_5_gram2 : Tree 12 := .split 30 0xa152513232414031214021304320a384324140312130432032414031402121304320a452645265323241403121304320324140314320403143204253 0 5 (64997341954522) box11387_5_gram3 box11387_5_gram6
private theorem box11387_5_gram2_checked : box11387_5_gram2.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11387_5_gram2_run box11387_5_gram2_left_eq box11387_5_gram2_right_eq box11387_5_gram3_checked box11387_5_gram6_checked

private def box11387_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram1_right.bind (run row11387Orientation.signs 1 0x6583))).map Grid.toRows)
private def box11387_5_gram7_run0 : Option (Grid 12) := box11387_5_gram7_run0Rows.map Grid.ofRows
private theorem box11387_5_gram7_run0_eq : (box11387_5_gram1_right.bind (run row11387Orientation.signs 1 0x6583)) = box11387_5_gram7_run0 := by decide +kernel

private theorem box11387_5_gram7_run : box11387_5_gram1_right.bind (run row11387Orientation.signs 1 0x6583) = box11387_5_gram7_run0 :=
  box11387_5_gram7_run0_eq

private def box11387_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram7_run0 0 0 0 5 (64997341954522) false).map Grid.toRows)
private def box11387_5_gram7_left : Option (Grid 12) := box11387_5_gram7_leftRows.map Grid.ofRows
private theorem box11387_5_gram7_left_eq : splitChild? row11387Orientation.signs box11387_5_gram7_run0 0 0 0 5 (64997341954522) false = box11387_5_gram7_left := by decide +kernel

private def box11387_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram7_run0 0 0 0 5 (64997341954522) true).map Grid.toRows)
private def box11387_5_gram7_right : Option (Grid 12) := box11387_5_gram7_rightRows.map Grid.ofRows
private theorem box11387_5_gram7_right_eq : splitChild? row11387Orientation.signs box11387_5_gram7_run0 0 0 0 5 (64997341954522) true = box11387_5_gram7_right := by decide +kernel

private def box11387_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram7_left.bind (run row11387Orientation.signs 32 0x71a671a561a57685a7836583875376a251a2a352a1526532613232a1a231a721632121505130213053205120321061a721a772a5a7838753a3725062a352a1527632653271326132a721215051302130532051203210a78387535062a3526532603221303210a1526152215051305120))).map Grid.toRows)
private def box11387_5_gram8_run0 : Option (Grid 12) := box11387_5_gram8_run0Rows.map Grid.ofRows
private theorem box11387_5_gram8_run0_eq : (box11387_5_gram7_left.bind (run row11387Orientation.signs 32 0x71a671a561a57685a7836583875376a251a2a352a1526532613232a1a231a721632121505130213053205120321061a721a772a5a7838753a3725062a352a1527632653271326132a721215051302130532051203210a78387535062a3526532603221303210a1526152215051305120)) = box11387_5_gram8_run0 := by decide +kernel

private def box11387_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram8_run0.bind (run row11387Orientation.signs 24 0x71a671a561a57685a7836583875376a251a2a352a1526532613232a1a231a721632121505130213053205120321061a7))).map Grid.toRows)
private def box11387_5_gram8_run32 : Option (Grid 12) := box11387_5_gram8_run32Rows.map Grid.ofRows
private theorem box11387_5_gram8_run32_eq : (box11387_5_gram8_run0.bind (run row11387Orientation.signs 24 0x71a671a561a57685a7836583875376a251a2a352a1526532613232a1a231a721632121505130213053205120321061a7)) = box11387_5_gram8_run32 := by decide +kernel

private theorem box11387_5_gram8_run : box11387_5_gram7_left.bind (run row11387Orientation.signs 56 0x71a671a561a57685a7836583875376a251a2a352a1526532613232a1a231a721632121505130213053205120321061a721a772a5a7838753a3725062a352a1527632653271326132a721215051302130532051203210a78387535062a3526532603221303210a1526152215051305120) = box11387_5_gram8_run32 :=
  run_from_eq row11387Orientation.signs 32 24 0x71a671a561a57685a7836583875376a251a2a352a1526532613232a1a231a721632121505130213053205120321061a721a772a5a7838753a3725062a352a1527632653271326132a721215051302130532051203210a78387535062a3526532603221303210a1526152215051305120 box11387_5_gram8_run0_eq (box11387_5_gram8_run32_eq)

def box11387_5_gram8 : Tree 12 := .close 56 0x71a671a561a57685a7836583875376a251a2a352a1526532613232a1a231a721632121505130213053205120321061a721a772a5a7838753a3725062a352a1527632653271326132a721215051302130532051203210a78387535062a3526532603221303210a1526152215051305120
private theorem box11387_5_gram8_checked : box11387_5_gram8.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box11387_5_gram8_run (by decide +kernel)

private def box11387_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram7_right.bind (run row11387Orientation.signs 2 0xa052a085))).map Grid.toRows)
private def box11387_5_gram9_run0 : Option (Grid 12) := box11387_5_gram9_run0Rows.map Grid.ofRows
private theorem box11387_5_gram9_run0_eq : (box11387_5_gram7_right.bind (run row11387Orientation.signs 2 0xa052a085)) = box11387_5_gram9_run0 := by decide +kernel

private theorem box11387_5_gram9_run : box11387_5_gram7_right.bind (run row11387Orientation.signs 2 0xa052a085) = box11387_5_gram9_run0 :=
  box11387_5_gram9_run0_eq

private def box11387_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram9_run0 0 0 3 5 (-74364207143305) false).map Grid.toRows)
private def box11387_5_gram9_left : Option (Grid 12) := box11387_5_gram9_leftRows.map Grid.ofRows
private theorem box11387_5_gram9_left_eq : splitChild? row11387Orientation.signs box11387_5_gram9_run0 0 0 3 5 (-74364207143305) false = box11387_5_gram9_left := by decide +kernel

private def box11387_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram9_run0 0 0 3 5 (-74364207143305) true).map Grid.toRows)
private def box11387_5_gram9_right : Option (Grid 12) := box11387_5_gram9_rightRows.map Grid.ofRows
private theorem box11387_5_gram9_right_eq : splitChild? row11387Orientation.signs box11387_5_gram9_run0 0 0 3 5 (-74364207143305) true = box11387_5_gram9_right := by decide +kernel

private def box11387_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram9_left.bind (run row11387Orientation.signs 4 0xa172a783a3808753))).map Grid.toRows)
private def box11387_5_gram10_run0 : Option (Grid 12) := box11387_5_gram10_run0Rows.map Grid.ofRows
private theorem box11387_5_gram10_run0_eq : (box11387_5_gram9_left.bind (run row11387Orientation.signs 4 0xa172a783a3808753)) = box11387_5_gram10_run0 := by decide +kernel

private theorem box11387_5_gram10_run : box11387_5_gram9_left.bind (run row11387Orientation.signs 4 0xa172a783a3808753) = box11387_5_gram10_run0 :=
  box11387_5_gram10_run0_eq

private def box11387_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram10_run0 0 0 0 5 (88004235812940) false).map Grid.toRows)
private def box11387_5_gram10_left : Option (Grid 12) := box11387_5_gram10_leftRows.map Grid.ofRows
private theorem box11387_5_gram10_left_eq : splitChild? row11387Orientation.signs box11387_5_gram10_run0 0 0 0 5 (88004235812940) false = box11387_5_gram10_left := by decide +kernel

private def box11387_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram10_run0 0 0 0 5 (88004235812940) true).map Grid.toRows)
private def box11387_5_gram10_right : Option (Grid 12) := box11387_5_gram10_rightRows.map Grid.ofRows
private theorem box11387_5_gram10_right_eq : splitChild? row11387Orientation.signs box11387_5_gram10_run0 0 0 0 5 (88004235812940) true = box11387_5_gram10_right := by decide +kernel

private def box11387_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram10_left.bind (run row11387Orientation.signs 31 0xa03140314350a150a031a150a031a1502130a031a150a031a1503210a031a150a031a150a031a17221303210a783a38021303210a0312130321021505130))).map Grid.toRows)
private def box11387_5_gram11_run0 : Option (Grid 12) := box11387_5_gram11_run0Rows.map Grid.ofRows
private theorem box11387_5_gram11_run0_eq : (box11387_5_gram10_left.bind (run row11387Orientation.signs 31 0xa03140314350a150a031a150a031a1502130a031a150a031a1503210a031a150a031a150a031a17221303210a783a38021303210a0312130321021505130)) = box11387_5_gram11_run0 := by decide +kernel

private theorem box11387_5_gram11_run : box11387_5_gram10_left.bind (run row11387Orientation.signs 31 0xa03140314350a150a031a150a031a1502130a031a150a031a1503210a031a150a031a150a031a17221303210a783a38021303210a0312130321021505130) = box11387_5_gram11_run0 :=
  box11387_5_gram11_run0_eq

private def box11387_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram11_run0 0 0 3 5 (-92941648309818) false).map Grid.toRows)
private def box11387_5_gram11_left : Option (Grid 12) := box11387_5_gram11_leftRows.map Grid.ofRows
private theorem box11387_5_gram11_left_eq : splitChild? row11387Orientation.signs box11387_5_gram11_run0 0 0 3 5 (-92941648309818) false = box11387_5_gram11_left := by decide +kernel

private def box11387_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_5_gram11_run0 0 0 3 5 (-92941648309818) true).map Grid.toRows)
private def box11387_5_gram11_right : Option (Grid 12) := box11387_5_gram11_rightRows.map Grid.ofRows
private theorem box11387_5_gram11_right_eq : splitChild? row11387Orientation.signs box11387_5_gram11_run0 0 0 3 5 (-92941648309818) true = box11387_5_gram11_right := by decide +kernel

private def box11387_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram11_left.bind (run row11387Orientation.signs 13 0x21a02130a210321021a772a5a783a031a130a310a031a1505130))).map Grid.toRows)
private def box11387_5_gram12_run0 : Option (Grid 12) := box11387_5_gram12_run0Rows.map Grid.ofRows
private theorem box11387_5_gram12_run0_eq : (box11387_5_gram11_left.bind (run row11387Orientation.signs 13 0x21a02130a210321021a772a5a783a031a130a310a031a1505130)) = box11387_5_gram12_run0 := by decide +kernel

private theorem box11387_5_gram12_run : box11387_5_gram11_left.bind (run row11387Orientation.signs 13 0x21a02130a210321021a772a5a783a031a130a310a031a1505130) = box11387_5_gram12_run0 :=
  box11387_5_gram12_run0_eq

def box11387_5_gram12 : Tree 12 := .close 13 0x21a02130a210321021a772a5a783a031a130a310a031a1505130
private theorem box11387_5_gram12_checked : box11387_5_gram12.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box11387_5_gram12_run (by decide +kernel)

private def box11387_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram11_right.bind (run row11387Orientation.signs 32 0x21a02130321021a772a5a7837183816381436152a0525132a231a031a321432142503250a1302130a3103210a365658365738753a152a03140314350a15021505130))).map Grid.toRows)
private def box11387_5_gram13_run0 : Option (Grid 12) := box11387_5_gram13_run0Rows.map Grid.ofRows
private theorem box11387_5_gram13_run0_eq : (box11387_5_gram11_right.bind (run row11387Orientation.signs 32 0x21a02130321021a772a5a7837183816381436152a0525132a231a031a321432142503250a1302130a3103210a365658365738753a152a03140314350a15021505130)) = box11387_5_gram13_run0 := by decide +kernel

private def box11387_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram13_run0.bind (run row11387Orientation.signs 1 0x21a0))).map Grid.toRows)
private def box11387_5_gram13_run32 : Option (Grid 12) := box11387_5_gram13_run32Rows.map Grid.ofRows
private theorem box11387_5_gram13_run32_eq : (box11387_5_gram13_run0.bind (run row11387Orientation.signs 1 0x21a0)) = box11387_5_gram13_run32 := by decide +kernel

private theorem box11387_5_gram13_run : box11387_5_gram11_right.bind (run row11387Orientation.signs 33 0x21a02130321021a772a5a7837183816381436152a0525132a231a031a321432142503250a1302130a3103210a365658365738753a152a03140314350a15021505130) = box11387_5_gram13_run32 :=
  run_from_eq row11387Orientation.signs 32 1 0x21a02130321021a772a5a7837183816381436152a0525132a231a031a321432142503250a1302130a3103210a365658365738753a152a03140314350a15021505130 box11387_5_gram13_run0_eq (box11387_5_gram13_run32_eq)

def box11387_5_gram13 : Tree 12 := .close 33 0x21a02130321021a772a5a7837183816381436152a0525132a231a031a321432142503250a1302130a3103210a365658365738753a152a03140314350a15021505130
private theorem box11387_5_gram13_checked : box11387_5_gram13.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box11387_5_gram13_run (by decide +kernel)

def box11387_5_gram11 : Tree 12 := .split 31 0xa03140314350a150a031a150a031a1502130a031a150a031a1503210a031a150a031a150a031a17221303210a783a38021303210a0312130321021505130 3 5 (-92941648309818) box11387_5_gram12 box11387_5_gram13
private theorem box11387_5_gram11_checked : box11387_5_gram11.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box11387_5_gram11_run box11387_5_gram11_left_eq box11387_5_gram11_right_eq box11387_5_gram12_checked box11387_5_gram13_checked

private def box11387_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram10_right.bind (run row11387Orientation.signs 7 0xa130a310a031a150a052a0315130))).map Grid.toRows)
private def box11387_5_gram14_run0 : Option (Grid 12) := box11387_5_gram14_run0Rows.map Grid.ofRows
private theorem box11387_5_gram14_run0_eq : (box11387_5_gram10_right.bind (run row11387Orientation.signs 7 0xa130a310a031a150a052a0315130)) = box11387_5_gram14_run0 := by decide +kernel

private theorem box11387_5_gram14_run : box11387_5_gram10_right.bind (run row11387Orientation.signs 7 0xa130a310a031a150a052a0315130) = box11387_5_gram14_run0 :=
  box11387_5_gram14_run0_eq

def box11387_5_gram14 : Tree 12 := .close 7 0xa130a310a031a150a052a0315130
private theorem box11387_5_gram14_checked : box11387_5_gram14.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box11387_5_gram14_run (by decide +kernel)

def box11387_5_gram10 : Tree 12 := .split 4 0xa172a783a3808753 0 5 (88004235812940) box11387_5_gram11 box11387_5_gram14
private theorem box11387_5_gram10_checked : box11387_5_gram10.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box11387_5_gram10_run box11387_5_gram10_left_eq box11387_5_gram10_right_eq box11387_5_gram11_checked box11387_5_gram14_checked

private def box11387_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram9_right.bind (run row11387Orientation.signs 2 0x80768753))).map Grid.toRows)
private def box11387_5_gram15_run0 : Option (Grid 12) := box11387_5_gram15_run0Rows.map Grid.ofRows
private theorem box11387_5_gram15_run0_eq : (box11387_5_gram9_right.bind (run row11387Orientation.signs 2 0x80768753)) = box11387_5_gram15_run0 := by decide +kernel

private theorem box11387_5_gram15_run : box11387_5_gram9_right.bind (run row11387Orientation.signs 2 0x80768753) = box11387_5_gram15_run0 :=
  box11387_5_gram15_run0_eq

def box11387_5_gram15 : Tree 12 := .close 2 0x80768753
private theorem box11387_5_gram15_checked : box11387_5_gram15.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box11387_5_gram15_run (by decide +kernel)

def box11387_5_gram9 : Tree 12 := .split 2 0xa052a085 3 5 (-74364207143305) box11387_5_gram10 box11387_5_gram15
private theorem box11387_5_gram9_checked : box11387_5_gram9.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box11387_5_gram9_run box11387_5_gram9_left_eq box11387_5_gram9_right_eq box11387_5_gram10_checked box11387_5_gram15_checked

def box11387_5_gram7 : Tree 12 := .split 1 0x6583 0 5 (64997341954522) box11387_5_gram8 box11387_5_gram9
private theorem box11387_5_gram7_checked : box11387_5_gram7.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11387_5_gram7_run box11387_5_gram7_left_eq box11387_5_gram7_right_eq box11387_5_gram8_checked box11387_5_gram9_checked

def box11387_5_gram1 : Tree 12 := .split 7 0x98a696b898a696b898a696b898a6 3 5 (-111519089476331) box11387_5_gram2 box11387_5_gram7
private theorem box11387_5_gram1_checked : box11387_5_gram1.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11387_5_gram1_run box11387_5_gram1_left_eq box11387_5_gram1_right_eq box11387_5_gram2_checked box11387_5_gram7_checked

private def box11387_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_5_gram0_right.bind (run row11387Orientation.signs 13 0x81a6a186618381638143a17261304310a7854085605265808750))).map Grid.toRows)
private def box11387_5_gram16_run0 : Option (Grid 12) := box11387_5_gram16_run0Rows.map Grid.ofRows
private theorem box11387_5_gram16_run0_eq : (box11387_5_gram0_right.bind (run row11387Orientation.signs 13 0x81a6a186618381638143a17261304310a7854085605265808750)) = box11387_5_gram16_run0 := by decide +kernel

private theorem box11387_5_gram16_run : box11387_5_gram0_right.bind (run row11387Orientation.signs 13 0x81a6a186618381638143a17261304310a7854085605265808750) = box11387_5_gram16_run0 :=
  box11387_5_gram16_run0_eq

def box11387_5_gram16 : Tree 12 := .close 13 0x81a6a186618381638143a17261304310a7854085605265808750
private theorem box11387_5_gram16_checked : box11387_5_gram16.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box11387_5_gram16_run (by decide +kernel)

def box11387_5_gram0 : Tree 12 := .split 15 0x213096b83276b263b37276323276763264a832769384a184a76276323270 0 5 (111011129671358) box11387_5_gram1 box11387_5_gram16
private theorem box11387_5_gram0_checked : box11387_5_gram0.checkToFrom row11387Orientation.signs (fun _ => false) box11387_5_start = true :=
  Tree.checkToFrom_split_eq box11387_5_gram0_run box11387_5_gram0_left_eq box11387_5_gram0_right_eq box11387_5_gram1_checked box11387_5_gram16_checked

def box11387_5 : CoherenceTree 12 := .box box11387_5_gram0

theorem box11387_5_checked : box11387_5.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11387Pattern) (s := row11387Orientation.signs) (cuts := row11387Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11387_5_gram0)
    box11387_5_start_eq box11387_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

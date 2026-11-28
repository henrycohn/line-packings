module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.Bounds

/-! # Gram checks for row 27689 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_9_gram49_run : box27689_9_gram29_right.bind (run row27689Orientation.signs 0 0x0) = box27689_9_gram29_right :=
  run_from_zero row27689Orientation.signs 0 box27689_9_gram29_right

private def box27689_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram29_right 0 0 1 7 (-46206144489424) false).map Grid.toRows)
private def box27689_9_gram49_left : Option (Grid 12) := box27689_9_gram49_leftRows.map Grid.ofRows
private theorem box27689_9_gram49_left_eq : splitChild? row27689Orientation.signs box27689_9_gram29_right 0 0 1 7 (-46206144489424) false = box27689_9_gram49_left := by decide +kernel

private def box27689_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram29_right 0 0 1 7 (-46206144489424) true).map Grid.toRows)
private def box27689_9_gram49_right : Option (Grid 12) := box27689_9_gram49_rightRows.map Grid.ofRows
private theorem box27689_9_gram49_right_eq : splitChild? row27689Orientation.signs box27689_9_gram29_right 0 0 1 7 (-46206144489424) true = box27689_9_gram49_right := by decide +kernel

private def box27689_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram49_left.bind (run row27689Orientation.signs 8 0x75a375a1a4719541a187917354718271))).map Grid.toRows)
private def box27689_9_gram50_run0 : Option (Grid 12) := box27689_9_gram50_run0Rows.map Grid.ofRows
private theorem box27689_9_gram50_run0_eq : (box27689_9_gram49_left.bind (run row27689Orientation.signs 8 0x75a375a1a4719541a187917354718271)) = box27689_9_gram50_run0 := by decide +kernel

private theorem box27689_9_gram50_run : box27689_9_gram49_left.bind (run row27689Orientation.signs 8 0x75a375a1a4719541a187917354718271) = box27689_9_gram50_run0 :=
  box27689_9_gram50_run0_eq

private def box27689_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram50_run0 0 0 3 7 (95040150798000) false).map Grid.toRows)
private def box27689_9_gram50_left : Option (Grid 12) := box27689_9_gram50_leftRows.map Grid.ofRows
private theorem box27689_9_gram50_left_eq : splitChild? row27689Orientation.signs box27689_9_gram50_run0 0 0 3 7 (95040150798000) false = box27689_9_gram50_left := by decide +kernel

private def box27689_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram50_run0 0 0 3 7 (95040150798000) true).map Grid.toRows)
private def box27689_9_gram50_right : Option (Grid 12) := box27689_9_gram50_rightRows.map Grid.ofRows
private theorem box27689_9_gram50_right_eq : splitChild? row27689Orientation.signs box27689_9_gram50_run0 0 0 3 7 (95040150798000) true = box27689_9_gram50_right := by decide +kernel

private def box27689_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram50_left.bind (run row27689Orientation.signs 4 0x43a7a38750737031))).map Grid.toRows)
private def box27689_9_gram51_run0 : Option (Grid 12) := box27689_9_gram51_run0Rows.map Grid.ofRows
private theorem box27689_9_gram51_run0_eq : (box27689_9_gram50_left.bind (run row27689Orientation.signs 4 0x43a7a38750737031)) = box27689_9_gram51_run0 := by decide +kernel

private theorem box27689_9_gram51_run : box27689_9_gram50_left.bind (run row27689Orientation.signs 4 0x43a7a38750737031) = box27689_9_gram51_run0 :=
  box27689_9_gram51_run0_eq

private def box27689_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram51_run0 0 0 1 7 (-57650513303179) false).map Grid.toRows)
private def box27689_9_gram51_left : Option (Grid 12) := box27689_9_gram51_leftRows.map Grid.ofRows
private theorem box27689_9_gram51_left_eq : splitChild? row27689Orientation.signs box27689_9_gram51_run0 0 0 1 7 (-57650513303179) false = box27689_9_gram51_left := by decide +kernel

private def box27689_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram51_run0 0 0 1 7 (-57650513303179) true).map Grid.toRows)
private def box27689_9_gram51_right : Option (Grid 12) := box27689_9_gram51_rightRows.map Grid.ofRows
private theorem box27689_9_gram51_right_eq : splitChild? row27689Orientation.signs box27689_9_gram51_run0 0 0 1 7 (-57650513303179) true = box27689_9_gram51_right := by decide +kernel

private def box27689_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram51_left.bind (run row27689Orientation.signs 6 0x75a361a5b375a18781738271))).map Grid.toRows)
private def box27689_9_gram52_run0 : Option (Grid 12) := box27689_9_gram52_run0Rows.map Grid.ofRows
private theorem box27689_9_gram52_run0_eq : (box27689_9_gram51_left.bind (run row27689Orientation.signs 6 0x75a361a5b375a18781738271)) = box27689_9_gram52_run0 := by decide +kernel

private theorem box27689_9_gram52_run : box27689_9_gram51_left.bind (run row27689Orientation.signs 6 0x75a361a5b375a18781738271) = box27689_9_gram52_run0 :=
  box27689_9_gram52_run0_eq

private def box27689_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram52_run0 0 0 3 7 (83795941657016) false).map Grid.toRows)
private def box27689_9_gram52_left : Option (Grid 12) := box27689_9_gram52_leftRows.map Grid.ofRows
private theorem box27689_9_gram52_left_eq : splitChild? row27689Orientation.signs box27689_9_gram52_run0 0 0 3 7 (83795941657016) false = box27689_9_gram52_left := by decide +kernel

private def box27689_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram52_run0 0 0 3 7 (83795941657016) true).map Grid.toRows)
private def box27689_9_gram52_right : Option (Grid 12) := box27689_9_gram52_rightRows.map Grid.ofRows
private theorem box27689_9_gram52_right_eq : splitChild? row27689Orientation.signs box27689_9_gram52_run0 0 0 3 7 (83795941657016) true = box27689_9_gram52_right := by decide +kernel

private def box27689_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram52_left.bind (run row27689Orientation.signs 32 0x43b9b475b375b573b372b562b2815471b26152b6b176b17561758273527321737621b4903270b2a86175b08475a3b193b083ba73b573807376b2537170515031b2a8b37575a3ba73b57382732173537140313270a387b37575a3b49381739143537143717031))).map Grid.toRows)
private def box27689_9_gram53_run0 : Option (Grid 12) := box27689_9_gram53_run0Rows.map Grid.ofRows
private theorem box27689_9_gram53_run0_eq : (box27689_9_gram52_left.bind (run row27689Orientation.signs 32 0x43b9b475b375b573b372b562b2815471b26152b6b176b17561758273527321737621b4903270b2a86175b08475a3b193b083ba73b573807376b2537170515031b2a8b37575a3ba73b57382732173537140313270a387b37575a3b49381739143537143717031)) = box27689_9_gram53_run0 := by decide +kernel

private def box27689_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram53_run0.bind (run row27689Orientation.signs 19 0x43b9b475b375b573b372b562b2815471b26152b6b176b17561758273527321737621b4903270))).map Grid.toRows)
private def box27689_9_gram53_run32 : Option (Grid 12) := box27689_9_gram53_run32Rows.map Grid.ofRows
private theorem box27689_9_gram53_run32_eq : (box27689_9_gram53_run0.bind (run row27689Orientation.signs 19 0x43b9b475b375b573b372b562b2815471b26152b6b176b17561758273527321737621b4903270)) = box27689_9_gram53_run32 := by decide +kernel

private theorem box27689_9_gram53_run : box27689_9_gram52_left.bind (run row27689Orientation.signs 51 0x43b9b475b375b573b372b562b2815471b26152b6b176b17561758273527321737621b4903270b2a86175b08475a3b193b083ba73b573807376b2537170515031b2a8b37575a3ba73b57382732173537140313270a387b37575a3b49381739143537143717031) = box27689_9_gram53_run32 :=
  run_from_eq row27689Orientation.signs 32 19 0x43b9b475b375b573b372b562b2815471b26152b6b176b17561758273527321737621b4903270b2a86175b08475a3b193b083ba73b573807376b2537170515031b2a8b37575a3ba73b57382732173537140313270a387b37575a3b49381739143537143717031 box27689_9_gram53_run0_eq (box27689_9_gram53_run32_eq)

def box27689_9_gram53 : Tree 12 := .close 51 0x43b9b475b375b573b372b562b2815471b26152b6b176b17561758273527321737621b4903270b2a86175b08475a3b193b083ba73b573807376b2537170515031b2a8b37575a3ba73b57382732173537140313270a387b37575a3b49381739143537143717031
private theorem box27689_9_gram53_checked : box27689_9_gram53.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram53_run (by decide +kernel)

private def box27689_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram52_right.bind (run row27689Orientation.signs 30 0x85b995b8b57675a3b573857395439571857154715371762121809840617575a38273807397537051503140313270a38775a398739143537143717031))).map Grid.toRows)
private def box27689_9_gram54_run0 : Option (Grid 12) := box27689_9_gram54_run0Rows.map Grid.ofRows
private theorem box27689_9_gram54_run0_eq : (box27689_9_gram52_right.bind (run row27689Orientation.signs 30 0x85b995b8b57675a3b573857395439571857154715371762121809840617575a38273807397537051503140313270a38775a398739143537143717031)) = box27689_9_gram54_run0 := by decide +kernel

private theorem box27689_9_gram54_run : box27689_9_gram52_right.bind (run row27689Orientation.signs 30 0x85b995b8b57675a3b573857395439571857154715371762121809840617575a38273807397537051503140313270a38775a398739143537143717031) = box27689_9_gram54_run0 :=
  box27689_9_gram54_run0_eq

def box27689_9_gram54 : Tree 12 := .close 30 0x85b995b8b57675a3b573857395439571857154715371762121809840617575a38273807397537051503140313270a38775a398739143537143717031
private theorem box27689_9_gram54_checked : box27689_9_gram54.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram54_run (by decide +kernel)

def box27689_9_gram52 : Tree 12 := .split 6 0x75a361a5b375a18781738271 3 7 (83795941657016) box27689_9_gram53 box27689_9_gram54
private theorem box27689_9_gram52_checked : box27689_9_gram52.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram52_run box27689_9_gram52_left_eq box27689_9_gram52_right_eq box27689_9_gram53_checked box27689_9_gram54_checked

private def box27689_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram51_right.bind (run row27689Orientation.signs 6 0x61a5a187b37575a381737031))).map Grid.toRows)
private def box27689_9_gram55_run0 : Option (Grid 12) := box27689_9_gram55_run0Rows.map Grid.ofRows
private theorem box27689_9_gram55_run0_eq : (box27689_9_gram51_right.bind (run row27689Orientation.signs 6 0x61a5a187b37575a381737031)) = box27689_9_gram55_run0 := by decide +kernel

private theorem box27689_9_gram55_run : box27689_9_gram51_right.bind (run row27689Orientation.signs 6 0x61a5a187b37575a381737031) = box27689_9_gram55_run0 :=
  box27689_9_gram55_run0_eq

private def box27689_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram55_run0 0 0 3 7 (83795941657016) false).map Grid.toRows)
private def box27689_9_gram55_left : Option (Grid 12) := box27689_9_gram55_leftRows.map Grid.ofRows
private theorem box27689_9_gram55_left_eq : splitChild? row27689Orientation.signs box27689_9_gram55_run0 0 0 3 7 (83795941657016) false = box27689_9_gram55_left := by decide +kernel

private def box27689_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram55_run0 0 0 3 7 (83795941657016) true).map Grid.toRows)
private def box27689_9_gram55_right : Option (Grid 12) := box27689_9_gram55_rightRows.map Grid.ofRows
private theorem box27689_9_gram55_right_eq : splitChild? row27689Orientation.signs box27689_9_gram55_run0 0 0 3 7 (83795941657016) true = box27689_9_gram55_right := by decide +kernel

private def box27689_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram55_left.bind (run row27689Orientation.signs 32 0x70b6b076b765b083b573b3726072b5627652605276b1b781b2615031762152b6b176b175617575a3b193b5735273b56253717621b2a852b6b375617575a352a3ba73b573b273a2738273217353713270a387b37575a3b573817380739143537143717031))).map Grid.toRows)
private def box27689_9_gram56_run0 : Option (Grid 12) := box27689_9_gram56_run0Rows.map Grid.ofRows
private theorem box27689_9_gram56_run0_eq : (box27689_9_gram55_left.bind (run row27689Orientation.signs 32 0x70b6b076b765b083b573b3726072b5627652605276b1b781b2615031762152b6b176b175617575a3b193b5735273b56253717621b2a852b6b375617575a352a3ba73b573b273a2738273217353713270a387b37575a3b573817380739143537143717031)) = box27689_9_gram56_run0 := by decide +kernel

private def box27689_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram56_run0.bind (run row27689Orientation.signs 18 0x70b6b076b765b083b573b3726072b5627652605276b1b781b2615031762152b6b176b175))).map Grid.toRows)
private def box27689_9_gram56_run32 : Option (Grid 12) := box27689_9_gram56_run32Rows.map Grid.ofRows
private theorem box27689_9_gram56_run32_eq : (box27689_9_gram56_run0.bind (run row27689Orientation.signs 18 0x70b6b076b765b083b573b3726072b5627652605276b1b781b2615031762152b6b176b175)) = box27689_9_gram56_run32 := by decide +kernel

private theorem box27689_9_gram56_run : box27689_9_gram55_left.bind (run row27689Orientation.signs 50 0x70b6b076b765b083b573b3726072b5627652605276b1b781b2615031762152b6b176b175617575a3b193b5735273b56253717621b2a852b6b375617575a352a3ba73b573b273a2738273217353713270a387b37575a3b573817380739143537143717031) = box27689_9_gram56_run32 :=
  run_from_eq row27689Orientation.signs 32 18 0x70b6b076b765b083b573b3726072b5627652605276b1b781b2615031762152b6b176b175617575a3b193b5735273b56253717621b2a852b6b375617575a352a3ba73b573b273a2738273217353713270a387b37575a3b573817380739143537143717031 box27689_9_gram56_run0_eq (box27689_9_gram56_run32_eq)

def box27689_9_gram56 : Tree 12 := .close 50 0x70b6b076b765b083b573b3726072b5627652605276b1b781b2615031762152b6b176b175617575a3b193b5735273b56253717621b2a852b6b375617575a352a3ba73b573b273a2738273217353713270a387b37575a3b573817380739143537143717031
private theorem box27689_9_gram56_checked : box27689_9_gram56.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram56_run (by decide +kernel)

private def box27689_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram55_right.bind (run row27689Orientation.signs 32 0xb076b084b493b083807370b2b372607276b1b781b281b26170517621b176617575a3b193b08353717621b375617575a3827376b2b281537182715031403121803270a387b17575a3b193b57382738173807391435371437170313270))).map Grid.toRows)
private def box27689_9_gram57_run0 : Option (Grid 12) := box27689_9_gram57_run0Rows.map Grid.ofRows
private theorem box27689_9_gram57_run0_eq : (box27689_9_gram55_right.bind (run row27689Orientation.signs 32 0xb076b084b493b083807370b2b372607276b1b781b281b26170517621b176617575a3b193b08353717621b375617575a3827376b2b281537182715031403121803270a387b17575a3b193b57382738173807391435371437170313270)) = box27689_9_gram57_run0 := by decide +kernel

private def box27689_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram57_run0.bind (run row27689Orientation.signs 14 0xb076b084b493b083807370b2b372607276b1b781b281b26170517621))).map Grid.toRows)
private def box27689_9_gram57_run32 : Option (Grid 12) := box27689_9_gram57_run32Rows.map Grid.ofRows
private theorem box27689_9_gram57_run32_eq : (box27689_9_gram57_run0.bind (run row27689Orientation.signs 14 0xb076b084b493b083807370b2b372607276b1b781b281b26170517621)) = box27689_9_gram57_run32 := by decide +kernel

private theorem box27689_9_gram57_run : box27689_9_gram55_right.bind (run row27689Orientation.signs 46 0xb076b084b493b083807370b2b372607276b1b781b281b26170517621b176617575a3b193b08353717621b375617575a3827376b2b281537182715031403121803270a387b17575a3b193b57382738173807391435371437170313270) = box27689_9_gram57_run32 :=
  run_from_eq row27689Orientation.signs 32 14 0xb076b084b493b083807370b2b372607276b1b781b281b26170517621b176617575a3b193b08353717621b375617575a3827376b2b281537182715031403121803270a387b17575a3b193b57382738173807391435371437170313270 box27689_9_gram57_run0_eq (box27689_9_gram57_run32_eq)

def box27689_9_gram57 : Tree 12 := .close 46 0xb076b084b493b083807370b2b372607276b1b781b281b26170517621b176617575a3b193b08353717621b375617575a3827376b2b281537182715031403121803270a387b17575a3b193b57382738173807391435371437170313270
private theorem box27689_9_gram57_checked : box27689_9_gram57.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram57_run (by decide +kernel)

def box27689_9_gram55 : Tree 12 := .split 6 0x61a5a187b37575a381737031 3 7 (83795941657016) box27689_9_gram56 box27689_9_gram57
private theorem box27689_9_gram55_checked : box27689_9_gram55.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram55_run box27689_9_gram55_left_eq box27689_9_gram55_right_eq box27689_9_gram56_checked box27689_9_gram57_checked

def box27689_9_gram51 : Tree 12 := .split 4 0x43a7a38750737031 1 7 (-57650513303179) box27689_9_gram52 box27689_9_gram55
private theorem box27689_9_gram51_checked : box27689_9_gram51.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram51_run box27689_9_gram51_left_eq box27689_9_gram51_right_eq box27689_9_gram52_checked box27689_9_gram55_checked

private def box27689_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram50_right.bind (run row27689Orientation.signs 6 0x75a3537175a3a38750737031))).map Grid.toRows)
private def box27689_9_gram58_run0 : Option (Grid 12) := box27689_9_gram58_run0Rows.map Grid.ofRows
private theorem box27689_9_gram58_run0_eq : (box27689_9_gram50_right.bind (run row27689Orientation.signs 6 0x75a3537175a3a38750737031)) = box27689_9_gram58_run0 := by decide +kernel

private theorem box27689_9_gram58_run : box27689_9_gram50_right.bind (run row27689Orientation.signs 6 0x75a3537175a3a38750737031) = box27689_9_gram58_run0 :=
  box27689_9_gram58_run0_eq

private def box27689_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram58_run0 0 0 1 7 (-57650513303179) false).map Grid.toRows)
private def box27689_9_gram58_left : Option (Grid 12) := box27689_9_gram58_leftRows.map Grid.ofRows
private theorem box27689_9_gram58_left_eq : splitChild? row27689Orientation.signs box27689_9_gram58_run0 0 0 1 7 (-57650513303179) false = box27689_9_gram58_left := by decide +kernel

private def box27689_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram58_run0 0 0 1 7 (-57650513303179) true).map Grid.toRows)
private def box27689_9_gram58_right : Option (Grid 12) := box27689_9_gram58_rightRows.map Grid.ofRows
private theorem box27689_9_gram58_right_eq : splitChild? row27689Orientation.signs box27689_9_gram58_run0 0 0 1 7 (-57650513303179) true = box27689_9_gram58_right := by decide +kernel

private def box27689_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram58_left.bind (run row27689Orientation.signs 5 0xa37575a3537173517531))).map Grid.toRows)
private def box27689_9_gram59_run0 : Option (Grid 12) := box27689_9_gram59_run0Rows.map Grid.ofRows
private theorem box27689_9_gram59_run0_eq : (box27689_9_gram58_left.bind (run row27689Orientation.signs 5 0xa37575a3537173517531)) = box27689_9_gram59_run0 := by decide +kernel

private theorem box27689_9_gram59_run : box27689_9_gram58_left.bind (run row27689Orientation.signs 5 0xa37575a3537173517531) = box27689_9_gram59_run0 :=
  box27689_9_gram59_run0_eq

def box27689_9_gram59 : Tree 12 := .close 5 0xa37575a3537173517531
private theorem box27689_9_gram59_checked : box27689_9_gram59.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram59_run (by decide +kernel)

private def box27689_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram58_right.bind (run row27689Orientation.signs 11 0xa05170514031435161a575a3a1878173547153714371))).map Grid.toRows)
private def box27689_9_gram60_run0 : Option (Grid 12) := box27689_9_gram60_run0Rows.map Grid.ofRows
private theorem box27689_9_gram60_run0_eq : (box27689_9_gram58_right.bind (run row27689Orientation.signs 11 0xa05170514031435161a575a3a1878173547153714371)) = box27689_9_gram60_run0 := by decide +kernel

private theorem box27689_9_gram60_run : box27689_9_gram58_right.bind (run row27689Orientation.signs 11 0xa05170514031435161a575a3a1878173547153714371) = box27689_9_gram60_run0 :=
  box27689_9_gram60_run0_eq

private def box27689_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram60_run0 0 0 3 7 (106284359938984) false).map Grid.toRows)
private def box27689_9_gram60_left : Option (Grid 12) := box27689_9_gram60_leftRows.map Grid.ofRows
private theorem box27689_9_gram60_left_eq : splitChild? row27689Orientation.signs box27689_9_gram60_run0 0 0 3 7 (106284359938984) false = box27689_9_gram60_left := by decide +kernel

private def box27689_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram60_run0 0 0 3 7 (106284359938984) true).map Grid.toRows)
private def box27689_9_gram60_right : Option (Grid 12) := box27689_9_gram60_rightRows.map Grid.ofRows
private theorem box27689_9_gram60_right_eq : splitChild? row27689Orientation.signs box27689_9_gram60_run0 0 0 3 7 (106284359938984) true = box27689_9_gram60_right := by decide +kernel

private def box27689_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram60_left.bind (run row27689Orientation.signs 24 0x85b995b8b57695a375a3b5738573957176212180a940984085a7a387617575a38273a07380739753a453914370313270))).map Grid.toRows)
private def box27689_9_gram61_run0 : Option (Grid 12) := box27689_9_gram61_run0Rows.map Grid.ofRows
private theorem box27689_9_gram61_run0_eq : (box27689_9_gram60_left.bind (run row27689Orientation.signs 24 0x85b995b8b57695a375a3b5738573957176212180a940984085a7a387617575a38273a07380739753a453914370313270)) = box27689_9_gram61_run0 := by decide +kernel

private theorem box27689_9_gram61_run : box27689_9_gram60_left.bind (run row27689Orientation.signs 24 0x85b995b8b57695a375a3b5738573957176212180a940984085a7a387617575a38273a07380739753a453914370313270) = box27689_9_gram61_run0 :=
  box27689_9_gram61_run0_eq

def box27689_9_gram61 : Tree 12 := .close 24 0x85b995b8b57695a375a3b5738573957176212180a940984085a7a387617575a38273a07380739753a453914370313270
private theorem box27689_9_gram61_checked : box27689_9_gram61.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram61_run (by decide +kernel)

private def box27689_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram60_right.bind (run row27689Orientation.signs 8 0x7583537175a885a775a3857353717531))).map Grid.toRows)
private def box27689_9_gram62_run0 : Option (Grid 12) := box27689_9_gram62_run0Rows.map Grid.ofRows
private theorem box27689_9_gram62_run0_eq : (box27689_9_gram60_right.bind (run row27689Orientation.signs 8 0x7583537175a885a775a3857353717531)) = box27689_9_gram62_run0 := by decide +kernel

private theorem box27689_9_gram62_run : box27689_9_gram60_right.bind (run row27689Orientation.signs 8 0x7583537175a885a775a3857353717531) = box27689_9_gram62_run0 :=
  box27689_9_gram62_run0_eq

def box27689_9_gram62 : Tree 12 := .close 8 0x7583537175a885a775a3857353717531
private theorem box27689_9_gram62_checked : box27689_9_gram62.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram62_run (by decide +kernel)

def box27689_9_gram60 : Tree 12 := .split 11 0xa05170514031435161a575a3a1878173547153714371 3 7 (106284359938984) box27689_9_gram61 box27689_9_gram62
private theorem box27689_9_gram60_checked : box27689_9_gram60.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram58_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram60_run box27689_9_gram60_left_eq box27689_9_gram60_right_eq box27689_9_gram61_checked box27689_9_gram62_checked

def box27689_9_gram58 : Tree 12 := .split 6 0x75a3537175a3a38750737031 1 7 (-57650513303179) box27689_9_gram59 box27689_9_gram60
private theorem box27689_9_gram58_checked : box27689_9_gram58.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram58_run box27689_9_gram58_left_eq box27689_9_gram58_right_eq box27689_9_gram59_checked box27689_9_gram60_checked

def box27689_9_gram50 : Tree 12 := .split 8 0x75a375a1a4719541a187917354718271 3 7 (95040150798000) box27689_9_gram51 box27689_9_gram58
private theorem box27689_9_gram50_checked : box27689_9_gram50.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram50_run box27689_9_gram50_left_eq box27689_9_gram50_right_eq box27689_9_gram51_checked box27689_9_gram58_checked

private def box27689_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram49_right.bind (run row27689Orientation.signs 4 0x75a1a187b174a174))).map Grid.toRows)
private def box27689_9_gram63_run0 : Option (Grid 12) := box27689_9_gram63_run0Rows.map Grid.ofRows
private theorem box27689_9_gram63_run0_eq : (box27689_9_gram49_right.bind (run row27689Orientation.signs 4 0x75a1a187b174a174)) = box27689_9_gram63_run0 := by decide +kernel

private theorem box27689_9_gram63_run : box27689_9_gram49_right.bind (run row27689Orientation.signs 4 0x75a1a187b174a174) = box27689_9_gram63_run0 :=
  box27689_9_gram63_run0_eq

private def box27689_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram63_run0 0 0 3 7 (95040150798000) false).map Grid.toRows)
private def box27689_9_gram63_left : Option (Grid 12) := box27689_9_gram63_leftRows.map Grid.ofRows
private theorem box27689_9_gram63_left_eq : splitChild? row27689Orientation.signs box27689_9_gram63_run0 0 0 3 7 (95040150798000) false = box27689_9_gram63_left := by decide +kernel

private def box27689_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram63_run0 0 0 3 7 (95040150798000) true).map Grid.toRows)
private def box27689_9_gram63_right : Option (Grid 12) := box27689_9_gram63_rightRows.map Grid.ofRows
private theorem box27689_9_gram63_right_eq : splitChild? row27689Orientation.signs box27689_9_gram63_run0 0 0 3 7 (95040150798000) true = box27689_9_gram63_right := by decide +kernel

private def box27689_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram63_left.bind (run row27689Orientation.signs 12 0x43a7b173b375b17575a3b573b471a471a387b17575a3b573))).map Grid.toRows)
private def box27689_9_gram64_run0 : Option (Grid 12) := box27689_9_gram64_run0Rows.map Grid.ofRows
private theorem box27689_9_gram64_run0_eq : (box27689_9_gram63_left.bind (run row27689Orientation.signs 12 0x43a7b173b375b17575a3b573b471a471a387b17575a3b573)) = box27689_9_gram64_run0 := by decide +kernel

private theorem box27689_9_gram64_run : box27689_9_gram63_left.bind (run row27689Orientation.signs 12 0x43a7b173b375b17575a3b573b471a471a387b17575a3b573) = box27689_9_gram64_run0 :=
  box27689_9_gram64_run0_eq

private def box27689_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram64_run0 0 0 1 7 (-34761775675669) false).map Grid.toRows)
private def box27689_9_gram64_left : Option (Grid 12) := box27689_9_gram64_leftRows.map Grid.ofRows
private theorem box27689_9_gram64_left_eq : splitChild? row27689Orientation.signs box27689_9_gram64_run0 0 0 1 7 (-34761775675669) false = box27689_9_gram64_left := by decide +kernel

private def box27689_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram64_run0 0 0 1 7 (-34761775675669) true).map Grid.toRows)
private def box27689_9_gram64_right : Option (Grid 12) := box27689_9_gram64_rightRows.map Grid.ofRows
private theorem box27689_9_gram64_right_eq : splitChild? row27689Orientation.signs box27689_9_gram64_run0 0 0 1 7 (-34761775675669) true = box27689_9_gram64_right := by decide +kernel

private def box27689_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram64_left.bind (run row27689Orientation.signs 22 0x70515031537175a3b5715371a05175a3537175a361a5a47153714031a18775a3817350738671537182717031))).map Grid.toRows)
private def box27689_9_gram65_run0 : Option (Grid 12) := box27689_9_gram65_run0Rows.map Grid.ofRows
private theorem box27689_9_gram65_run0_eq : (box27689_9_gram64_left.bind (run row27689Orientation.signs 22 0x70515031537175a3b5715371a05175a3537175a361a5a47153714031a18775a3817350738671537182717031)) = box27689_9_gram65_run0 := by decide +kernel

private theorem box27689_9_gram65_run : box27689_9_gram64_left.bind (run row27689Orientation.signs 22 0x70515031537175a3b5715371a05175a3537175a361a5a47153714031a18775a3817350738671537182717031) = box27689_9_gram65_run0 :=
  box27689_9_gram65_run0_eq

private def box27689_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram65_run0 0 0 3 7 (83795941657016) false).map Grid.toRows)
private def box27689_9_gram65_left : Option (Grid 12) := box27689_9_gram65_leftRows.map Grid.ofRows
private theorem box27689_9_gram65_left_eq : splitChild? row27689Orientation.signs box27689_9_gram65_run0 0 0 3 7 (83795941657016) false = box27689_9_gram65_left := by decide +kernel

private def box27689_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram65_run0 0 0 3 7 (83795941657016) true).map Grid.toRows)
private def box27689_9_gram65_right : Option (Grid 12) := box27689_9_gram65_rightRows.map Grid.ofRows
private theorem box27689_9_gram65_right_eq : splitChild? row27689Orientation.signs box27689_9_gram65_run0 0 0 3 7 (83795941657016) true = box27689_9_gram65_right := by decide +kernel

private def box27689_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram65_left.bind (run row27689Orientation.signs 18 0xa352537152b675a352a3b573b273a27332a0a387b37575a3b573a273a073537170313270))).map Grid.toRows)
private def box27689_9_gram66_run0 : Option (Grid 12) := box27689_9_gram66_run0Rows.map Grid.ofRows
private theorem box27689_9_gram66_run0_eq : (box27689_9_gram65_left.bind (run row27689Orientation.signs 18 0xa352537152b675a352a3b573b273a27332a0a387b37575a3b573a273a073537170313270)) = box27689_9_gram66_run0 := by decide +kernel

private theorem box27689_9_gram66_run : box27689_9_gram65_left.bind (run row27689Orientation.signs 18 0xa352537152b675a352a3b573b273a27332a0a387b37575a3b573a273a073537170313270) = box27689_9_gram66_run0 :=
  box27689_9_gram66_run0_eq

def box27689_9_gram66 : Tree 12 := .close 18 0xa352537152b675a352a3b573b273a27332a0a387b37575a3b573a273a073537170313270
private theorem box27689_9_gram66_checked : box27689_9_gram66.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram65_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram66_run (by decide +kernel)

private def box27689_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram65_right.bind (run row27689Orientation.signs 32 0xb1606130631060b996b863b898b690b6b176b0769675617560b4b06497a395a375a390a3b0838073607286b176b1b781648195716471b3715371a05170515031403186217621b490a9409840974043a7b176a1756175b08497a375a3b08382732173a0738073b781a47184715371a051705195415031403176213270a940a387a187b375b175a175617575a3b17381732173a07391435371437170313270))).map Grid.toRows)
private def box27689_9_gram67_run0 : Option (Grid 12) := box27689_9_gram67_run0Rows.map Grid.ofRows
private theorem box27689_9_gram67_run0_eq : (box27689_9_gram65_right.bind (run row27689Orientation.signs 32 0xb1606130631060b996b863b898b690b6b176b0769675617560b4b06497a395a375a390a3b0838073607286b176b1b781648195716471b3715371a05170515031403186217621b490a9409840974043a7b176a1756175b08497a375a3b08382732173a0738073b781a47184715371a051705195415031403176213270a940a387a187b375b175a175617575a3b17381732173a07391435371437170313270)) = box27689_9_gram67_run0 := by decide +kernel

private def box27689_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram67_run0.bind (run row27689Orientation.signs 32 0xb1606130631060b996b863b898b690b6b176b0769675617560b4b06497a395a375a390a3b0838073607286b176b1b781648195716471b3715371a05170515031403186217621b490a9409840974043a7b176a1756175b08497a375a3b083))).map Grid.toRows)
private def box27689_9_gram67_run32 : Option (Grid 12) := box27689_9_gram67_run32Rows.map Grid.ofRows
private theorem box27689_9_gram67_run32_eq : (box27689_9_gram67_run0.bind (run row27689Orientation.signs 32 0xb1606130631060b996b863b898b690b6b176b0769675617560b4b06497a395a375a390a3b0838073607286b176b1b781648195716471b3715371a05170515031403186217621b490a9409840974043a7b176a1756175b08497a375a3b083)) = box27689_9_gram67_run32 := by decide +kernel

private def box27689_9_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram67_run32.bind (run row27689Orientation.signs 15 0xb1606130631060b996b863b898b690b6b176b0769675617560b4b06497a3))).map Grid.toRows)
private def box27689_9_gram67_run64 : Option (Grid 12) := box27689_9_gram67_run64Rows.map Grid.ofRows
private theorem box27689_9_gram67_run64_eq : (box27689_9_gram67_run32.bind (run row27689Orientation.signs 15 0xb1606130631060b996b863b898b690b6b176b0769675617560b4b06497a3)) = box27689_9_gram67_run64 := by decide +kernel

private theorem box27689_9_gram67_run : box27689_9_gram65_right.bind (run row27689Orientation.signs 79 0xb1606130631060b996b863b898b690b6b176b0769675617560b4b06497a395a375a390a3b0838073607286b176b1b781648195716471b3715371a05170515031403186217621b490a9409840974043a7b176a1756175b08497a375a3b08382732173a0738073b781a47184715371a051705195415031403176213270a940a387a187b375b175a175617575a3b17381732173a07391435371437170313270) = box27689_9_gram67_run64 :=
  run_from_eq row27689Orientation.signs 32 47 0xb1606130631060b996b863b898b690b6b176b0769675617560b4b06497a395a375a390a3b0838073607286b176b1b781648195716471b3715371a05170515031403186217621b490a9409840974043a7b176a1756175b08497a375a3b08382732173a0738073b781a47184715371a051705195415031403176213270a940a387a187b375b175a175617575a3b17381732173a07391435371437170313270 box27689_9_gram67_run0_eq (run_from_eq row27689Orientation.signs 32 15 0xb1606130631060b996b863b898b690b6b176b0769675617560b4b06497a395a375a390a3b0838073607286b176b1b781648195716471b3715371a05170515031403186217621b490a9409840974043a7b176a1756175b08497a375a3b083 box27689_9_gram67_run32_eq (box27689_9_gram67_run64_eq))

def box27689_9_gram67 : Tree 12 := .close 79 0xb1606130631060b996b863b898b690b6b176b0769675617560b4b06497a395a375a390a3b0838073607286b176b1b781648195716471b3715371a05170515031403186217621b490a9409840974043a7b176a1756175b08497a375a3b08382732173a0738073b781a47184715371a051705195415031403176213270a940a387a187b375b175a175617575a3b17381732173a07391435371437170313270
private theorem box27689_9_gram67_checked : box27689_9_gram67.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram65_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram67_run (by decide +kernel)

def box27689_9_gram65 : Tree 12 := .split 22 0x70515031537175a3b5715371a05175a3537175a361a5a47153714031a18775a3817350738671537182717031 3 7 (83795941657016) box27689_9_gram66 box27689_9_gram67
private theorem box27689_9_gram65_checked : box27689_9_gram65.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram64_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram65_run box27689_9_gram65_left_eq box27689_9_gram65_right_eq box27689_9_gram66_checked box27689_9_gram67_checked

private def box27689_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram64_right.bind (run row27689Orientation.signs 2 0x71838174))).map Grid.toRows)
private def box27689_9_gram68_run0 : Option (Grid 12) := box27689_9_gram68_run0Rows.map Grid.ofRows
private theorem box27689_9_gram68_run0_eq : (box27689_9_gram64_right.bind (run row27689Orientation.signs 2 0x71838174)) = box27689_9_gram68_run0 := by decide +kernel

private theorem box27689_9_gram68_run : box27689_9_gram64_right.bind (run row27689Orientation.signs 2 0x71838174) = box27689_9_gram68_run0 :=
  box27689_9_gram68_run0_eq

def box27689_9_gram68 : Tree 12 := .close 2 0x71838174
private theorem box27689_9_gram68_checked : box27689_9_gram68.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram64_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram68_run (by decide +kernel)

def box27689_9_gram64 : Tree 12 := .split 12 0x43a7b173b375b17575a3b573b471a471a387b17575a3b573 1 7 (-34761775675669) box27689_9_gram65 box27689_9_gram68
private theorem box27689_9_gram64_checked : box27689_9_gram64.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram63_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram64_run box27689_9_gram64_left_eq box27689_9_gram64_right_eq box27689_9_gram65_checked box27689_9_gram68_checked

private def box27689_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram63_right.bind (run row27689Orientation.signs 5 0x75a382733270a3877031))).map Grid.toRows)
private def box27689_9_gram69_run0 : Option (Grid 12) := box27689_9_gram69_run0Rows.map Grid.ofRows
private theorem box27689_9_gram69_run0_eq : (box27689_9_gram63_right.bind (run row27689Orientation.signs 5 0x75a382733270a3877031)) = box27689_9_gram69_run0 := by decide +kernel

private theorem box27689_9_gram69_run : box27689_9_gram63_right.bind (run row27689Orientation.signs 5 0x75a382733270a3877031) = box27689_9_gram69_run0 :=
  box27689_9_gram69_run0_eq

private def box27689_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram69_run0 0 0 1 7 (-34761775675669) false).map Grid.toRows)
private def box27689_9_gram69_left : Option (Grid 12) := box27689_9_gram69_leftRows.map Grid.ofRows
private theorem box27689_9_gram69_left_eq : splitChild? row27689Orientation.signs box27689_9_gram69_run0 0 0 1 7 (-34761775675669) false = box27689_9_gram69_left := by decide +kernel

private def box27689_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_9_gram69_run0 0 0 1 7 (-34761775675669) true).map Grid.toRows)
private def box27689_9_gram69_right : Option (Grid 12) := box27689_9_gram69_rightRows.map Grid.ofRows
private theorem box27689_9_gram69_right_eq : splitChild? row27689Orientation.signs box27689_9_gram69_run0 0 0 1 7 (-34761775675669) true = box27689_9_gram69_right := by decide +kernel

private def box27689_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram69_left.bind (run row27689Orientation.signs 32 0x631063b861b881b686b481b460b4b384b184b084b072607276b1b781b4816481867164717621b490b1766175b193b083b07286b1b781b261705176212180b176b375617575a3b193b781b37153718271762184a7b576b1766175b19376216175403176212180b375617575a3b5738073914380435371437182717051218043a761a575a380738043a4715371827170512180a18775a38173217380735043867154715371437182717031))).map Grid.toRows)
private def box27689_9_gram70_run0 : Option (Grid 12) := box27689_9_gram70_run0Rows.map Grid.ofRows
private theorem box27689_9_gram70_run0_eq : (box27689_9_gram69_left.bind (run row27689Orientation.signs 32 0x631063b861b881b686b481b460b4b384b184b084b072607276b1b781b4816481867164717621b490b1766175b193b083b07286b1b781b261705176212180b176b375617575a3b193b781b37153718271762184a7b576b1766175b19376216175403176212180b375617575a3b5738073914380435371437182717051218043a761a575a380738043a4715371827170512180a18775a38173217380735043867154715371437182717031)) = box27689_9_gram70_run0 := by decide +kernel

private def box27689_9_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram70_run0.bind (run row27689Orientation.signs 32 0x631063b861b881b686b481b460b4b384b184b084b072607276b1b781b4816481867164717621b490b1766175b193b083b07286b1b781b261705176212180b176b375617575a3b193b781b37153718271762184a7b576b1766175b19376216175403176212180b3756175))).map Grid.toRows)
private def box27689_9_gram70_run32 : Option (Grid 12) := box27689_9_gram70_run32Rows.map Grid.ofRows
private theorem box27689_9_gram70_run32_eq : (box27689_9_gram70_run0.bind (run row27689Orientation.signs 32 0x631063b861b881b686b481b460b4b384b184b084b072607276b1b781b4816481867164717621b490b1766175b193b083b07286b1b781b261705176212180b176b375617575a3b193b781b37153718271762184a7b576b1766175b19376216175403176212180b3756175)) = box27689_9_gram70_run32 := by decide +kernel

private def box27689_9_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram70_run32.bind (run row27689Orientation.signs 21 0x631063b861b881b686b481b460b4b384b184b084b072607276b1b781b4816481867164717621b490b176))).map Grid.toRows)
private def box27689_9_gram70_run64 : Option (Grid 12) := box27689_9_gram70_run64Rows.map Grid.ofRows
private theorem box27689_9_gram70_run64_eq : (box27689_9_gram70_run32.bind (run row27689Orientation.signs 21 0x631063b861b881b686b481b460b4b384b184b084b072607276b1b781b4816481867164717621b490b176)) = box27689_9_gram70_run64 := by decide +kernel

private theorem box27689_9_gram70_run : box27689_9_gram69_left.bind (run row27689Orientation.signs 85 0x631063b861b881b686b481b460b4b384b184b084b072607276b1b781b4816481867164717621b490b1766175b193b083b07286b1b781b261705176212180b176b375617575a3b193b781b37153718271762184a7b576b1766175b19376216175403176212180b375617575a3b5738073914380435371437182717051218043a761a575a380738043a4715371827170512180a18775a38173217380735043867154715371437182717031) = box27689_9_gram70_run64 :=
  run_from_eq row27689Orientation.signs 32 53 0x631063b861b881b686b481b460b4b384b184b084b072607276b1b781b4816481867164717621b490b1766175b193b083b07286b1b781b261705176212180b176b375617575a3b193b781b37153718271762184a7b576b1766175b19376216175403176212180b375617575a3b5738073914380435371437182717051218043a761a575a380738043a4715371827170512180a18775a38173217380735043867154715371437182717031 box27689_9_gram70_run0_eq (run_from_eq row27689Orientation.signs 32 21 0x631063b861b881b686b481b460b4b384b184b084b072607276b1b781b4816481867164717621b490b1766175b193b083b07286b1b781b261705176212180b176b375617575a3b193b781b37153718271762184a7b576b1766175b19376216175403176212180b3756175 box27689_9_gram70_run32_eq (box27689_9_gram70_run64_eq))

def box27689_9_gram70 : Tree 12 := .close 85 0x631063b861b881b686b481b460b4b384b184b084b072607276b1b781b4816481867164717621b490b1766175b193b083b07286b1b781b261705176212180b176b375617575a3b193b781b37153718271762184a7b576b1766175b19376216175403176212180b375617575a3b5738073914380435371437182717051218043a761a575a380738043a4715371827170512180a18775a38173217380735043867154715371437182717031
private theorem box27689_9_gram70_checked : box27689_9_gram70.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box27689_9_gram70_run (by decide +kernel)

private def box27689_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_9_gram69_right.bind (run row27689Orientation.signs 3 0x803181748073))).map Grid.toRows)
private def box27689_9_gram71_run0 : Option (Grid 12) := box27689_9_gram71_run0Rows.map Grid.ofRows
private theorem box27689_9_gram71_run0_eq : (box27689_9_gram69_right.bind (run row27689Orientation.signs 3 0x803181748073)) = box27689_9_gram71_run0 := by decide +kernel

private theorem box27689_9_gram71_run : box27689_9_gram69_right.bind (run row27689Orientation.signs 3 0x803181748073) = box27689_9_gram71_run0 :=
  box27689_9_gram71_run0_eq

def box27689_9_gram71 : Tree 12 := .close 3 0x803181748073
private theorem box27689_9_gram71_checked : box27689_9_gram71.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box27689_9_gram71_run (by decide +kernel)

def box27689_9_gram69 : Tree 12 := .split 5 0x75a382733270a3877031 1 7 (-34761775675669) box27689_9_gram70 box27689_9_gram71
private theorem box27689_9_gram69_checked : box27689_9_gram69.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram63_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram69_run box27689_9_gram69_left_eq box27689_9_gram69_right_eq box27689_9_gram70_checked box27689_9_gram71_checked

def box27689_9_gram63 : Tree 12 := .split 4 0x75a1a187b174a174 3 7 (95040150798000) box27689_9_gram64 box27689_9_gram69
private theorem box27689_9_gram63_checked : box27689_9_gram63.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram49_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram63_run box27689_9_gram63_left_eq box27689_9_gram63_right_eq box27689_9_gram64_checked box27689_9_gram69_checked

def box27689_9_gram49 : Tree 12 := .split 0 0x0 1 7 (-46206144489424) box27689_9_gram50 box27689_9_gram63
theorem box27689_9_gram49_checked : box27689_9_gram49.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram49_run box27689_9_gram49_left_eq box27689_9_gram49_right_eq box27689_9_gram50_checked box27689_9_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

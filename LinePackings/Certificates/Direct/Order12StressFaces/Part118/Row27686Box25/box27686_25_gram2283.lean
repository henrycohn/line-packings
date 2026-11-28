module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram2283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2099_right.bind (run row27686Orientation.signs 12 0x321054a121303210a17575a3754132a7a27354a1a471a351))).map Grid.toRows)
private def box27686_25_gram2283_run0 : Option (Grid 12) := box27686_25_gram2283_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2283_run0_eq : (box27686_25_gram2099_right.bind (run row27686Orientation.signs 12 0x321054a121303210a17575a3754132a7a27354a1a471a351)) = box27686_25_gram2283_run0 := by decide +kernel

private theorem box27686_25_gram2283_run : box27686_25_gram2099_right.bind (run row27686Orientation.signs 12 0x321054a121303210a17575a3754132a7a27354a1a471a351) = box27686_25_gram2283_run0 :=
  box27686_25_gram2283_run0_eq

private def box27686_25_gram2283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2283_run0 0 0 3 7 (90524212283026) false).map Grid.toRows)
private def box27686_25_gram2283_left : Option (Grid 12) := box27686_25_gram2283_leftRows.map Grid.ofRows
private theorem box27686_25_gram2283_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2283_run0 0 0 3 7 (90524212283026) false = box27686_25_gram2283_left := by decide +kernel

private def box27686_25_gram2283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2283_run0 0 0 3 7 (90524212283026) true).map Grid.toRows)
private def box27686_25_gram2283_right : Option (Grid 12) := box27686_25_gram2283_rightRows.map Grid.ofRows
private theorem box27686_25_gram2283_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2283_run0 0 0 3 7 (90524212283026) true = box27686_25_gram2283_right := by decide +kernel

private def box27686_25_gram2284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2283_left.bind (run row27686Orientation.signs 3 0x213070a2a031))).map Grid.toRows)
private def box27686_25_gram2284_run0 : Option (Grid 12) := box27686_25_gram2284_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2284_run0_eq : (box27686_25_gram2283_left.bind (run row27686Orientation.signs 3 0x213070a2a031)) = box27686_25_gram2284_run0 := by decide +kernel

private theorem box27686_25_gram2284_run : box27686_25_gram2283_left.bind (run row27686Orientation.signs 3 0x213070a2a031) = box27686_25_gram2284_run0 :=
  box27686_25_gram2284_run0_eq

private def box27686_25_gram2284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2284_run0 0 0 1 7 (-51466241253548) false).map Grid.toRows)
private def box27686_25_gram2284_left : Option (Grid 12) := box27686_25_gram2284_leftRows.map Grid.ofRows
private theorem box27686_25_gram2284_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2284_run0 0 0 1 7 (-51466241253548) false = box27686_25_gram2284_left := by decide +kernel

private def box27686_25_gram2284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2284_run0 0 0 1 7 (-51466241253548) true).map Grid.toRows)
private def box27686_25_gram2284_right : Option (Grid 12) := box27686_25_gram2284_rightRows.map Grid.ofRows
private theorem box27686_25_gram2284_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2284_run0 0 0 1 7 (-51466241253548) true = box27686_25_gram2284_right := by decide +kernel

private theorem box27686_25_gram2285_run : box27686_25_gram2284_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2284_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2284_left

private def box27686_25_gram2285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2284_left 0 0 1 10 (177830732740408) false).map Grid.toRows)
private def box27686_25_gram2285_left : Option (Grid 12) := box27686_25_gram2285_leftRows.map Grid.ofRows
private theorem box27686_25_gram2285_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2284_left 0 0 1 10 (177830732740408) false = box27686_25_gram2285_left := by decide +kernel

private def box27686_25_gram2285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2284_left 0 0 1 10 (177830732740408) true).map Grid.toRows)
private def box27686_25_gram2285_right : Option (Grid 12) := box27686_25_gram2285_rightRows.map Grid.ofRows
private theorem box27686_25_gram2285_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2284_left 0 0 1 10 (177830732740408) true = box27686_25_gram2285_right := by decide +kernel

private def box27686_25_gram2286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2285_left.bind (run row27686Orientation.signs 10 0x70a2a031a273a3517051534143a7507375a154a1))).map Grid.toRows)
private def box27686_25_gram2286_run0 : Option (Grid 12) := box27686_25_gram2286_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2286_run0_eq : (box27686_25_gram2285_left.bind (run row27686Orientation.signs 10 0x70a2a031a273a3517051534143a7507375a154a1)) = box27686_25_gram2286_run0 := by decide +kernel

private theorem box27686_25_gram2286_run : box27686_25_gram2285_left.bind (run row27686Orientation.signs 10 0x70a2a031a273a3517051534143a7507375a154a1) = box27686_25_gram2286_run0 :=
  box27686_25_gram2286_run0_eq

private def box27686_25_gram2286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2286_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram2286_left : Option (Grid 12) := box27686_25_gram2286_leftRows.map Grid.ofRows
private theorem box27686_25_gram2286_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2286_run0 0 0 3 7 (78717578518465) false = box27686_25_gram2286_left := by decide +kernel

private def box27686_25_gram2286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2286_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram2286_right : Option (Grid 12) := box27686_25_gram2286_rightRows.map Grid.ofRows
private theorem box27686_25_gram2286_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2286_run0 0 0 3 7 (78717578518465) true = box27686_25_gram2286_right := by decide +kernel

private def box27686_25_gram2287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2286_left.bind (run row27686Orientation.signs 29 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2732130321021a7a2733270213032a7a37170313270))).map Grid.toRows)
private def box27686_25_gram2287_run0 : Option (Grid 12) := box27686_25_gram2287_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2287_run0_eq : (box27686_25_gram2286_left.bind (run row27686Orientation.signs 29 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2732130321021a7a2733270213032a7a37170313270)) = box27686_25_gram2287_run0 := by decide +kernel

private theorem box27686_25_gram2287_run : box27686_25_gram2286_left.bind (run row27686Orientation.signs 29 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2732130321021a7a2733270213032a7a37170313270) = box27686_25_gram2287_run0 :=
  box27686_25_gram2287_run0_eq

def box27686_25_gram2287 : Tree 12 := .close 29 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2732130321021a7a2733270213032a7a37170313270
private theorem box27686_25_gram2287_checked : box27686_25_gram2287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2286_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2287_run (by decide +kernel)

private def box27686_25_gram2288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2286_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a3212130321032a721a7a273a351213032a7a37153713270))).map Grid.toRows)
private def box27686_25_gram2288_run0 : Option (Grid 12) := box27686_25_gram2288_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2288_run0_eq : (box27686_25_gram2286_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a3212130321032a721a7a273a351213032a7a37153713270)) = box27686_25_gram2288_run0 := by decide +kernel

private theorem box27686_25_gram2288_run : box27686_25_gram2286_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a3212130321032a721a7a273a351213032a7a37153713270) = box27686_25_gram2288_run0 :=
  box27686_25_gram2288_run0_eq

def box27686_25_gram2288 : Tree 12 := .close 16 0x312032a721a7a273a3212130321032a721a7a273a351213032a7a37153713270
private theorem box27686_25_gram2288_checked : box27686_25_gram2288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2286_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2288_run (by decide +kernel)

def box27686_25_gram2286 : Tree 12 := .split 10 0x70a2a031a273a3517051534143a7507375a154a1 3 7 (78717578518465) box27686_25_gram2287 box27686_25_gram2288
private theorem box27686_25_gram2286_checked : box27686_25_gram2286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2285_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2286_run box27686_25_gram2286_left_eq box27686_25_gram2286_right_eq box27686_25_gram2287_checked box27686_25_gram2288_checked

private def box27686_25_gram2289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2285_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram2289_run0 : Option (Grid 12) := box27686_25_gram2289_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2289_run0_eq : (box27686_25_gram2285_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram2289_run0 := by decide +kernel

private theorem box27686_25_gram2289_run : box27686_25_gram2285_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram2289_run0 :=
  box27686_25_gram2289_run0_eq

def box27686_25_gram2289 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram2289_checked : box27686_25_gram2289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2285_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2289_run (by decide +kernel)

def box27686_25_gram2285 : Tree 12 := .split 0 0x0 1 10 (177830732740408) box27686_25_gram2286 box27686_25_gram2289
private theorem box27686_25_gram2285_checked : box27686_25_gram2285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2284_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2285_run box27686_25_gram2285_left_eq box27686_25_gram2285_right_eq box27686_25_gram2286_checked box27686_25_gram2289_checked

private def box27686_25_gram2290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2284_right.bind (run row27686Orientation.signs 18 0x321032a721a7a27373a1a37132702130321032a721a771a5a17575a3a27373a1a3717031))).map Grid.toRows)
private def box27686_25_gram2290_run0 : Option (Grid 12) := box27686_25_gram2290_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2290_run0_eq : (box27686_25_gram2284_right.bind (run row27686Orientation.signs 18 0x321032a721a7a27373a1a37132702130321032a721a771a5a17575a3a27373a1a3717031)) = box27686_25_gram2290_run0 := by decide +kernel

private theorem box27686_25_gram2290_run : box27686_25_gram2284_right.bind (run row27686Orientation.signs 18 0x321032a721a7a27373a1a37132702130321032a721a771a5a17575a3a27373a1a3717031) = box27686_25_gram2290_run0 :=
  box27686_25_gram2290_run0_eq

def box27686_25_gram2290 : Tree 12 := .close 18 0x321032a721a7a27373a1a37132702130321032a721a771a5a17575a3a27373a1a3717031
private theorem box27686_25_gram2290_checked : box27686_25_gram2290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2284_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2290_run (by decide +kernel)

def box27686_25_gram2284 : Tree 12 := .split 3 0x213070a2a031 1 7 (-51466241253548) box27686_25_gram2285 box27686_25_gram2290
private theorem box27686_25_gram2284_checked : box27686_25_gram2284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2283_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2284_run box27686_25_gram2284_left_eq box27686_25_gram2284_right_eq box27686_25_gram2285_checked box27686_25_gram2290_checked

private def box27686_25_gram2291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2283_right.bind (run row27686Orientation.signs 32 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a2732130321032a7a2735073a3515341213043a732a775a3a273))).map Grid.toRows)
private def box27686_25_gram2291_run0 : Option (Grid 12) := box27686_25_gram2291_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2291_run0_eq : (box27686_25_gram2283_right.bind (run row27686Orientation.signs 32 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a2732130321032a7a2735073a3515341213043a732a775a3a273)) = box27686_25_gram2291_run0 := by decide +kernel

private def box27686_25_gram2291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2291_run0.bind (run row27686Orientation.signs 32 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a351))).map Grid.toRows)
private def box27686_25_gram2291_run32 : Option (Grid 12) := box27686_25_gram2291_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2291_run32_eq : (box27686_25_gram2291_run0.bind (run row27686Orientation.signs 32 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a351)) = box27686_25_gram2291_run32 := by decide +kernel

private def box27686_25_gram2291_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2291_run32.bind (run row27686Orientation.signs 15 0xa072a032a351a251a05170515231503153212130321032a721a771a5a175))).map Grid.toRows)
private def box27686_25_gram2291_run64 : Option (Grid 12) := box27686_25_gram2291_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2291_run64_eq : (box27686_25_gram2291_run32.bind (run row27686Orientation.signs 15 0xa072a032a351a251a05170515231503153212130321032a721a771a5a175)) = box27686_25_gram2291_run64 := by decide +kernel

private theorem box27686_25_gram2291_run : box27686_25_gram2283_right.bind (run row27686Orientation.signs 79 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a2732130321032a7a2735073a3515341213043a732a775a3a273) = box27686_25_gram2291_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a2732130321032a7a2735073a3515341213043a732a775a3a273 box27686_25_gram2291_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a351 box27686_25_gram2291_run32_eq (box27686_25_gram2291_run64_eq))

def box27686_25_gram2291 : Tree 12 := .close 79 0xa072a032a351a251a05170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a2732130321032a7a2735073a3515341213043a732a775a3a273
private theorem box27686_25_gram2291_checked : box27686_25_gram2291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2283_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2291_run (by decide +kernel)

def box27686_25_gram2283 : Tree 12 := .split 12 0x321054a121303210a17575a3754132a7a27354a1a471a351 3 7 (90524212283026) box27686_25_gram2284 box27686_25_gram2291
theorem box27686_25_gram2283_checked : box27686_25_gram2283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2099_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2283_run box27686_25_gram2283_left_eq box27686_25_gram2283_right_eq box27686_25_gram2284_checked box27686_25_gram2291_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

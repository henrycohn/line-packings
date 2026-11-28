module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram3055_run : box27686_30_gram3005_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3005_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3005_right

private def box27686_30_gram3055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3005_right 0 0 3 7 (80466550703160) false).map Grid.toRows)
private def box27686_30_gram3055_left : Option (Grid 12) := box27686_30_gram3055_leftRows.map Grid.ofRows
private theorem box27686_30_gram3055_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3005_right 0 0 3 7 (80466550703160) false = box27686_30_gram3055_left := by decide +kernel

private def box27686_30_gram3055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3005_right 0 0 3 7 (80466550703160) true).map Grid.toRows)
private def box27686_30_gram3055_right : Option (Grid 12) := box27686_30_gram3055_rightRows.map Grid.ofRows
private theorem box27686_30_gram3055_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3005_right 0 0 3 7 (80466550703160) true = box27686_30_gram3055_right := by decide +kernel

private def box27686_30_gram3056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3055_left.bind (run row27686Orientation.signs 8 0x32a0a2732173a0313270a072a3717031))).map Grid.toRows)
private def box27686_30_gram3056_run0 : Option (Grid 12) := box27686_30_gram3056_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3056_run0_eq : (box27686_30_gram3055_left.bind (run row27686Orientation.signs 8 0x32a0a2732173a0313270a072a3717031)) = box27686_30_gram3056_run0 := by decide +kernel

private theorem box27686_30_gram3056_run : box27686_30_gram3055_left.bind (run row27686Orientation.signs 8 0x32a0a2732173a0313270a072a3717031) = box27686_30_gram3056_run0 :=
  box27686_30_gram3056_run0_eq

private def box27686_30_gram3056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3056_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram3056_left : Option (Grid 12) := box27686_30_gram3056_leftRows.map Grid.ofRows
private theorem box27686_30_gram3056_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3056_run0 0 0 1 10 (153377337276481) false = box27686_30_gram3056_left := by decide +kernel

private def box27686_30_gram3056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3056_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram3056_right : Option (Grid 12) := box27686_30_gram3056_rightRows.map Grid.ofRows
private theorem box27686_30_gram3056_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3056_run0 0 0 1 10 (153377337276481) true = box27686_30_gram3056_right := by decide +kernel

private def box27686_30_gram3057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3056_left.bind (run row27686Orientation.signs 5 0x637243a776a275a1a471))).map Grid.toRows)
private def box27686_30_gram3057_run0 : Option (Grid 12) := box27686_30_gram3057_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3057_run0_eq : (box27686_30_gram3056_left.bind (run row27686Orientation.signs 5 0x637243a776a275a1a471)) = box27686_30_gram3057_run0 := by decide +kernel

private theorem box27686_30_gram3057_run : box27686_30_gram3056_left.bind (run row27686Orientation.signs 5 0x637243a776a275a1a471) = box27686_30_gram3057_run0 :=
  box27686_30_gram3057_run0_eq

private def box27686_30_gram3057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3057_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram3057_left : Option (Grid 12) := box27686_30_gram3057_leftRows.map Grid.ofRows
private theorem box27686_30_gram3057_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3057_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram3057_left := by decide +kernel

private def box27686_30_gram3057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3057_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram3057_right : Option (Grid 12) := box27686_30_gram3057_rightRows.map Grid.ofRows
private theorem box27686_30_gram3057_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3057_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram3057_right := by decide +kernel

private def box27686_30_gram3058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3057_left.bind (run row27686Orientation.signs 25 0x6175a273a05170515031762132a0213061a5a273a0735073a65376536352537132a032a7a2735273a07275a1a37153717031))).map Grid.toRows)
private def box27686_30_gram3058_run0 : Option (Grid 12) := box27686_30_gram3058_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3058_run0_eq : (box27686_30_gram3057_left.bind (run row27686Orientation.signs 25 0x6175a273a05170515031762132a0213061a5a273a0735073a65376536352537132a032a7a2735273a07275a1a37153717031)) = box27686_30_gram3058_run0 := by decide +kernel

private theorem box27686_30_gram3058_run : box27686_30_gram3057_left.bind (run row27686Orientation.signs 25 0x6175a273a05170515031762132a0213061a5a273a0735073a65376536352537132a032a7a2735273a07275a1a37153717031) = box27686_30_gram3058_run0 :=
  box27686_30_gram3058_run0_eq

private def box27686_30_gram3058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3058_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram3058_left : Option (Grid 12) := box27686_30_gram3058_leftRows.map Grid.ofRows
private theorem box27686_30_gram3058_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3058_run0 0 0 3 7 (74600751203487) false = box27686_30_gram3058_left := by decide +kernel

private def box27686_30_gram3058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3058_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram3058_right : Option (Grid 12) := box27686_30_gram3058_rightRows.map Grid.ofRows
private theorem box27686_30_gram3058_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3058_run0 0 0 3 7 (74600751203487) true = box27686_30_gram3058_right := by decide +kernel

private def box27686_30_gram3059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3058_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba8686a596a385a38573a372a621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a76175a273a073a072a371537143717031762132a02130))).map Grid.toRows)
private def box27686_30_gram3059_run0 : Option (Grid 12) := box27686_30_gram3059_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3059_run0_eq : (box27686_30_gram3058_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba8686a596a385a38573a372a621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a76175a273a073a072a371537143717031762132a02130)) = box27686_30_gram3059_run0 := by decide +kernel

private def box27686_30_gram3059_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3059_run0.bind (run row27686Orientation.signs 10 0x63b996b898b6b3a6ba8686a596a385a38573a372))).map Grid.toRows)
private def box27686_30_gram3059_run32 : Option (Grid 12) := box27686_30_gram3059_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3059_run32_eq : (box27686_30_gram3059_run0.bind (run row27686Orientation.signs 10 0x63b996b898b6b3a6ba8686a596a385a38573a372)) = box27686_30_gram3059_run32 := by decide +kernel

private theorem box27686_30_gram3059_run : box27686_30_gram3058_left.bind (run row27686Orientation.signs 42 0x63b996b898b6b3a6ba8686a596a385a38573a372a621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a76175a273a073a072a371537143717031762132a02130) = box27686_30_gram3059_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b898b6b3a6ba8686a596a385a38573a372a621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a76175a273a073a072a371537143717031762132a02130 box27686_30_gram3059_run0_eq (box27686_30_gram3059_run32_eq)

def box27686_30_gram3059 : Tree 12 := .close 42 0x63b996b898b6b3a6ba8686a596a385a38573a372a621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a76175a273a073a072a371537143717031762132a02130
private theorem box27686_30_gram3059_checked : box27686_30_gram3059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3058_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3059_run (by decide +kernel)

private def box27686_30_gram3060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3058_right.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a32132a02130321032a721a7a273a073a372a371))).map Grid.toRows)
private def box27686_30_gram3060_run0 : Option (Grid 12) := box27686_30_gram3060_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3060_run0_eq : (box27686_30_gram3058_right.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a32132a02130321032a721a7a273a073a372a371)) = box27686_30_gram3060_run0 := by decide +kernel

private theorem box27686_30_gram3060_run : box27686_30_gram3058_right.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a32132a02130321032a721a7a273a073a372a371) = box27686_30_gram3060_run0 :=
  box27686_30_gram3060_run0_eq

def box27686_30_gram3060 : Tree 12 := .close 15 0x321032a721a7a273a372a32132a02130321032a721a7a273a073a372a371
private theorem box27686_30_gram3060_checked : box27686_30_gram3060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3058_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3060_run (by decide +kernel)

def box27686_30_gram3058 : Tree 12 := .split 25 0x6175a273a05170515031762132a0213061a5a273a0735073a65376536352537132a032a7a2735273a07275a1a37153717031 3 7 (74600751203487) box27686_30_gram3059 box27686_30_gram3060
private theorem box27686_30_gram3058_checked : box27686_30_gram3058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3057_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3058_run box27686_30_gram3058_left_eq box27686_30_gram3058_right_eq box27686_30_gram3059_checked box27686_30_gram3060_checked

private def box27686_30_gram3061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3057_right.bind (run row27686Orientation.signs 14 0x321021a7a273a37232a02130321032a721a7a2732173a072a3717031))).map Grid.toRows)
private def box27686_30_gram3061_run0 : Option (Grid 12) := box27686_30_gram3061_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3061_run0_eq : (box27686_30_gram3057_right.bind (run row27686Orientation.signs 14 0x321021a7a273a37232a02130321032a721a7a2732173a072a3717031)) = box27686_30_gram3061_run0 := by decide +kernel

private theorem box27686_30_gram3061_run : box27686_30_gram3057_right.bind (run row27686Orientation.signs 14 0x321021a7a273a37232a02130321032a721a7a2732173a072a3717031) = box27686_30_gram3061_run0 :=
  box27686_30_gram3061_run0_eq

def box27686_30_gram3061 : Tree 12 := .close 14 0x321021a7a273a37232a02130321032a721a7a2732173a072a3717031
private theorem box27686_30_gram3061_checked : box27686_30_gram3061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3057_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3061_run (by decide +kernel)

def box27686_30_gram3057 : Tree 12 := .split 5 0x637243a776a275a1a471 1 7 (-40828986136859) box27686_30_gram3058 box27686_30_gram3061
private theorem box27686_30_gram3057_checked : box27686_30_gram3057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3056_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3057_run box27686_30_gram3057_left_eq box27686_30_gram3057_right_eq box27686_30_gram3058_checked box27686_30_gram3061_checked

private def box27686_30_gram3062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3056_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031))).map Grid.toRows)
private def box27686_30_gram3062_run0 : Option (Grid 12) := box27686_30_gram3062_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3062_run0_eq : (box27686_30_gram3056_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031)) = box27686_30_gram3062_run0 := by decide +kernel

private theorem box27686_30_gram3062_run : box27686_30_gram3056_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031) = box27686_30_gram3062_run0 :=
  box27686_30_gram3062_run0_eq

def box27686_30_gram3062 : Tree 12 := .close 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031
private theorem box27686_30_gram3062_checked : box27686_30_gram3062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3056_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3062_run (by decide +kernel)

def box27686_30_gram3056 : Tree 12 := .split 8 0x32a0a2732173a0313270a072a3717031 1 10 (153377337276481) box27686_30_gram3057 box27686_30_gram3062
private theorem box27686_30_gram3056_checked : box27686_30_gram3056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3055_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3056_run box27686_30_gram3056_left_eq box27686_30_gram3056_right_eq box27686_30_gram3057_checked box27686_30_gram3062_checked

private def box27686_30_gram3063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3055_right.bind (run row27686Orientation.signs 32 0x321032a7a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031))).map Grid.toRows)
private def box27686_30_gram3063_run0 : Option (Grid 12) := box27686_30_gram3063_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3063_run0_eq : (box27686_30_gram3055_right.bind (run row27686Orientation.signs 32 0x321032a7a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031)) = box27686_30_gram3063_run0 := by decide +kernel

private def box27686_30_gram3063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3063_run0.bind (run row27686Orientation.signs 9 0x321032a7a3212130321032a721a7a273a372))).map Grid.toRows)
private def box27686_30_gram3063_run32 : Option (Grid 12) := box27686_30_gram3063_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3063_run32_eq : (box27686_30_gram3063_run0.bind (run row27686Orientation.signs 9 0x321032a7a3212130321032a721a7a273a372)) = box27686_30_gram3063_run32 := by decide +kernel

private theorem box27686_30_gram3063_run : box27686_30_gram3055_right.bind (run row27686Orientation.signs 41 0x321032a7a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031) = box27686_30_gram3063_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x321032a7a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031 box27686_30_gram3063_run0_eq (box27686_30_gram3063_run32_eq)

def box27686_30_gram3063 : Tree 12 := .close 41 0x321032a7a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031
private theorem box27686_30_gram3063_checked : box27686_30_gram3063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3055_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3063_run (by decide +kernel)

def box27686_30_gram3055 : Tree 12 := .split 0 0x0 3 7 (80466550703160) box27686_30_gram3056 box27686_30_gram3063
theorem box27686_30_gram3055_checked : box27686_30_gram3055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3005_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3055_run box27686_30_gram3055_left_eq box27686_30_gram3055_right_eq box27686_30_gram3056_checked box27686_30_gram3063_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

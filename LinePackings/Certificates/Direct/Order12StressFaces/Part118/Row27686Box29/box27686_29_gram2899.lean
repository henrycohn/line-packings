module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram2899_run : box27686_29_gram2851_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2851_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2851_right

private def box27686_29_gram2899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2851_right 0 0 3 7 (80115272322727) false).map Grid.toRows)
private def box27686_29_gram2899_left : Option (Grid 12) := box27686_29_gram2899_leftRows.map Grid.ofRows
private theorem box27686_29_gram2899_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2851_right 0 0 3 7 (80115272322727) false = box27686_29_gram2899_left := by decide +kernel

private def box27686_29_gram2899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2851_right 0 0 3 7 (80115272322727) true).map Grid.toRows)
private def box27686_29_gram2899_right : Option (Grid 12) := box27686_29_gram2899_rightRows.map Grid.ofRows
private theorem box27686_29_gram2899_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2851_right 0 0 3 7 (80115272322727) true = box27686_29_gram2899_right := by decide +kernel

private def box27686_29_gram2900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2899_left.bind (run row27686Orientation.signs 8 0x217332a0a273a0313270a072a3717031))).map Grid.toRows)
private def box27686_29_gram2900_run0 : Option (Grid 12) := box27686_29_gram2900_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2900_run0_eq : (box27686_29_gram2899_left.bind (run row27686Orientation.signs 8 0x217332a0a273a0313270a072a3717031)) = box27686_29_gram2900_run0 := by decide +kernel

private theorem box27686_29_gram2900_run : box27686_29_gram2899_left.bind (run row27686Orientation.signs 8 0x217332a0a273a0313270a072a3717031) = box27686_29_gram2900_run0 :=
  box27686_29_gram2900_run0_eq

private def box27686_29_gram2900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2900_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram2900_left : Option (Grid 12) := box27686_29_gram2900_leftRows.map Grid.ofRows
private theorem box27686_29_gram2900_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2900_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2900_left := by decide +kernel

private def box27686_29_gram2900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2900_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram2900_right : Option (Grid 12) := box27686_29_gram2900_rightRows.map Grid.ofRows
private theorem box27686_29_gram2900_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2900_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2900_right := by decide +kernel

private def box27686_29_gram2901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2900_left.bind (run row27686Orientation.signs 6 0x637276a243a787a175a1a471))).map Grid.toRows)
private def box27686_29_gram2901_run0 : Option (Grid 12) := box27686_29_gram2901_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2901_run0_eq : (box27686_29_gram2900_left.bind (run row27686Orientation.signs 6 0x637276a243a787a175a1a471)) = box27686_29_gram2901_run0 := by decide +kernel

private theorem box27686_29_gram2901_run : box27686_29_gram2900_left.bind (run row27686Orientation.signs 6 0x637276a243a787a175a1a471) = box27686_29_gram2901_run0 :=
  box27686_29_gram2901_run0_eq

private def box27686_29_gram2901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2901_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2901_left : Option (Grid 12) := box27686_29_gram2901_leftRows.map Grid.ofRows
private theorem box27686_29_gram2901_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2901_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2901_left := by decide +kernel

private def box27686_29_gram2901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2901_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2901_right : Option (Grid 12) := box27686_29_gram2901_rightRows.map Grid.ofRows
private theorem box27686_29_gram2901_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2901_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2901_right := by decide +kernel

private def box27686_29_gram2902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2901_left.bind (run row27686Orientation.signs 29 0x32a021a76175a273a05170515031762132a061a5a273a073a653765363525371705132a0213032a7a2735273a0735073a07275a1a37153717031))).map Grid.toRows)
private def box27686_29_gram2902_run0 : Option (Grid 12) := box27686_29_gram2902_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2902_run0_eq : (box27686_29_gram2901_left.bind (run row27686Orientation.signs 29 0x32a021a76175a273a05170515031762132a061a5a273a073a653765363525371705132a0213032a7a2735273a0735073a07275a1a37153717031)) = box27686_29_gram2902_run0 := by decide +kernel

private theorem box27686_29_gram2902_run : box27686_29_gram2901_left.bind (run row27686Orientation.signs 29 0x32a021a76175a273a05170515031762132a061a5a273a073a653765363525371705132a0213032a7a2735273a0735073a07275a1a37153717031) = box27686_29_gram2902_run0 :=
  box27686_29_gram2902_run0_eq

private def box27686_29_gram2902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2902_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2902_left : Option (Grid 12) := box27686_29_gram2902_leftRows.map Grid.ofRows
private theorem box27686_29_gram2902_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2902_run0 0 0 3 7 (74241901894555) false = box27686_29_gram2902_left := by decide +kernel

private def box27686_29_gram2902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2902_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2902_right : Option (Grid 12) := box27686_29_gram2902_rightRows.map Grid.ofRows
private theorem box27686_29_gram2902_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2902_run0 0 0 3 7 (74241901894555) true = box27686_29_gram2902_right := by decide +kernel

private def box27686_29_gram2903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2902_left.bind (run row27686Orientation.signs 32 0x63a996b898b696a386a38673a372a6217621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a76175a273a073a372a072a3714371703176212130))).map Grid.toRows)
private def box27686_29_gram2903_run0 : Option (Grid 12) := box27686_29_gram2903_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2903_run0_eq : (box27686_29_gram2902_left.bind (run row27686Orientation.signs 32 0x63a996b898b696a386a38673a372a6217621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a76175a273a073a372a072a3714371703176212130)) = box27686_29_gram2903_run0 := by decide +kernel

private def box27686_29_gram2903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2903_run0.bind (run row27686Orientation.signs 7 0x63a996b898b696a386a38673a372))).map Grid.toRows)
private def box27686_29_gram2903_run32 : Option (Grid 12) := box27686_29_gram2903_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2903_run32_eq : (box27686_29_gram2903_run0.bind (run row27686Orientation.signs 7 0x63a996b898b696a386a38673a372)) = box27686_29_gram2903_run32 := by decide +kernel

private theorem box27686_29_gram2903_run : box27686_29_gram2902_left.bind (run row27686Orientation.signs 39 0x63a996b898b696a386a38673a372a6217621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a76175a273a073a372a072a3714371703176212130) = box27686_29_gram2903_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63a996b898b696a386a38673a372a6217621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a76175a273a073a372a072a3714371703176212130 box27686_29_gram2903_run0_eq (box27686_29_gram2903_run32_eq)

def box27686_29_gram2903 : Tree 12 := .close 39 0x63a996b898b696a386a38673a372a6217621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a76175a273a073a372a072a3714371703176212130
private theorem box27686_29_gram2903_checked : box27686_29_gram2903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2902_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2903_run (by decide +kernel)

private def box27686_29_gram2904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2902_right.bind (run row27686Orientation.signs 12 0x321032a721a7a273a32132a0213032a721a7a273a372a371))).map Grid.toRows)
private def box27686_29_gram2904_run0 : Option (Grid 12) := box27686_29_gram2904_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2904_run0_eq : (box27686_29_gram2902_right.bind (run row27686Orientation.signs 12 0x321032a721a7a273a32132a0213032a721a7a273a372a371)) = box27686_29_gram2904_run0 := by decide +kernel

private theorem box27686_29_gram2904_run : box27686_29_gram2902_right.bind (run row27686Orientation.signs 12 0x321032a721a7a273a32132a0213032a721a7a273a372a371) = box27686_29_gram2904_run0 :=
  box27686_29_gram2904_run0_eq

def box27686_29_gram2904 : Tree 12 := .close 12 0x321032a721a7a273a32132a0213032a721a7a273a372a371
private theorem box27686_29_gram2904_checked : box27686_29_gram2904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2902_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2904_run (by decide +kernel)

def box27686_29_gram2902 : Tree 12 := .split 29 0x32a021a76175a273a05170515031762132a061a5a273a073a653765363525371705132a0213032a7a2735273a0735073a07275a1a37153717031 3 7 (74241901894555) box27686_29_gram2903 box27686_29_gram2904
private theorem box27686_29_gram2902_checked : box27686_29_gram2902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2901_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2902_run box27686_29_gram2902_left_eq box27686_29_gram2902_right_eq box27686_29_gram2903_checked box27686_29_gram2904_checked

private def box27686_29_gram2905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2901_right.bind (run row27686Orientation.signs 13 0x321021a7a273a37232a02130321032a721a7a273a072a3717031))).map Grid.toRows)
private def box27686_29_gram2905_run0 : Option (Grid 12) := box27686_29_gram2905_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2905_run0_eq : (box27686_29_gram2901_right.bind (run row27686Orientation.signs 13 0x321021a7a273a37232a02130321032a721a7a273a072a3717031)) = box27686_29_gram2905_run0 := by decide +kernel

private theorem box27686_29_gram2905_run : box27686_29_gram2901_right.bind (run row27686Orientation.signs 13 0x321021a7a273a37232a02130321032a721a7a273a072a3717031) = box27686_29_gram2905_run0 :=
  box27686_29_gram2905_run0_eq

def box27686_29_gram2905 : Tree 12 := .close 13 0x321021a7a273a37232a02130321032a721a7a273a072a3717031
private theorem box27686_29_gram2905_checked : box27686_29_gram2905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2901_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2905_run (by decide +kernel)

def box27686_29_gram2901 : Tree 12 := .split 6 0x637276a243a787a175a1a471 1 7 (-40357871039510) box27686_29_gram2902 box27686_29_gram2905
private theorem box27686_29_gram2901_checked : box27686_29_gram2901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2900_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2901_run box27686_29_gram2901_left_eq box27686_29_gram2901_right_eq box27686_29_gram2902_checked box27686_29_gram2905_checked

private def box27686_29_gram2906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2900_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031))).map Grid.toRows)
private def box27686_29_gram2906_run0 : Option (Grid 12) := box27686_29_gram2906_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2906_run0_eq : (box27686_29_gram2900_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031)) = box27686_29_gram2906_run0 := by decide +kernel

private theorem box27686_29_gram2906_run : box27686_29_gram2900_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031) = box27686_29_gram2906_run0 :=
  box27686_29_gram2906_run0_eq

def box27686_29_gram2906 : Tree 12 := .close 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031
private theorem box27686_29_gram2906_checked : box27686_29_gram2906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2900_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2906_run (by decide +kernel)

def box27686_29_gram2900 : Tree 12 := .split 8 0x217332a0a273a0313270a072a3717031 1 10 (153078703905422) box27686_29_gram2901 box27686_29_gram2906
private theorem box27686_29_gram2900_checked : box27686_29_gram2900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2899_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2900_run box27686_29_gram2900_left_eq box27686_29_gram2900_right_eq box27686_29_gram2901_checked box27686_29_gram2906_checked

private def box27686_29_gram2907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2899_right.bind (run row27686Orientation.signs 32 0x321032a721a7a273a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031))).map Grid.toRows)
private def box27686_29_gram2907_run0 : Option (Grid 12) := box27686_29_gram2907_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2907_run0_eq : (box27686_29_gram2899_right.bind (run row27686Orientation.signs 32 0x321032a721a7a273a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031)) = box27686_29_gram2907_run0 := by decide +kernel

private def box27686_29_gram2907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2907_run0.bind (run row27686Orientation.signs 6 0x321032a721a7a273a3212130))).map Grid.toRows)
private def box27686_29_gram2907_run32 : Option (Grid 12) := box27686_29_gram2907_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2907_run32_eq : (box27686_29_gram2907_run0.bind (run row27686Orientation.signs 6 0x321032a721a7a273a3212130)) = box27686_29_gram2907_run32 := by decide +kernel

private theorem box27686_29_gram2907_run : box27686_29_gram2899_right.bind (run row27686Orientation.signs 38 0x321032a721a7a273a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031) = box27686_29_gram2907_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x321032a721a7a273a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031 box27686_29_gram2907_run0_eq (box27686_29_gram2907_run32_eq)

def box27686_29_gram2907 : Tree 12 := .close 38 0x321032a721a7a273a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031
private theorem box27686_29_gram2907_checked : box27686_29_gram2907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2899_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2907_run (by decide +kernel)

def box27686_29_gram2899 : Tree 12 := .split 0 0x0 3 7 (80115272322727) box27686_29_gram2900 box27686_29_gram2907
theorem box27686_29_gram2899_checked : box27686_29_gram2899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2851_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2899_run box27686_29_gram2899_left_eq box27686_29_gram2899_right_eq box27686_29_gram2900_checked box27686_29_gram2907_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

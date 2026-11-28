module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram3265_run : box27686_31_gram3215_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3215_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3215_right

private def box27686_31_gram3265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3215_right 0 0 3 7 (80818572367608) false).map Grid.toRows)
private def box27686_31_gram3265_left : Option (Grid 12) := box27686_31_gram3265_leftRows.map Grid.ofRows
private theorem box27686_31_gram3265_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3215_right 0 0 3 7 (80818572367608) false = box27686_31_gram3265_left := by decide +kernel

private def box27686_31_gram3265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3215_right 0 0 3 7 (80818572367608) true).map Grid.toRows)
private def box27686_31_gram3265_right : Option (Grid 12) := box27686_31_gram3265_rightRows.map Grid.ofRows
private theorem box27686_31_gram3265_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3215_right 0 0 3 7 (80818572367608) true = box27686_31_gram3265_right := by decide +kernel

private def box27686_31_gram3266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3265_left.bind (run row27686Orientation.signs 7 0x32a0a273a0313270a072a3717031))).map Grid.toRows)
private def box27686_31_gram3266_run0 : Option (Grid 12) := box27686_31_gram3266_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3266_run0_eq : (box27686_31_gram3265_left.bind (run row27686Orientation.signs 7 0x32a0a273a0313270a072a3717031)) = box27686_31_gram3266_run0 := by decide +kernel

private theorem box27686_31_gram3266_run : box27686_31_gram3265_left.bind (run row27686Orientation.signs 7 0x32a0a273a0313270a072a3717031) = box27686_31_gram3266_run0 :=
  box27686_31_gram3266_run0_eq

private def box27686_31_gram3266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3266_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram3266_left : Option (Grid 12) := box27686_31_gram3266_leftRows.map Grid.ofRows
private theorem box27686_31_gram3266_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3266_run0 0 0 1 10 (153676122173985) false = box27686_31_gram3266_left := by decide +kernel

private def box27686_31_gram3266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3266_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram3266_right : Option (Grid 12) := box27686_31_gram3266_rightRows.map Grid.ofRows
private theorem box27686_31_gram3266_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3266_run0 0 0 1 10 (153676122173985) true = box27686_31_gram3266_right := by decide +kernel

private def box27686_31_gram3267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3266_left.bind (run row27686Orientation.signs 6 0x637243a776a287a175a1a471))).map Grid.toRows)
private def box27686_31_gram3267_run0 : Option (Grid 12) := box27686_31_gram3267_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3267_run0_eq : (box27686_31_gram3266_left.bind (run row27686Orientation.signs 6 0x637243a776a287a175a1a471)) = box27686_31_gram3267_run0 := by decide +kernel

private theorem box27686_31_gram3267_run : box27686_31_gram3266_left.bind (run row27686Orientation.signs 6 0x637243a776a287a175a1a471) = box27686_31_gram3267_run0 :=
  box27686_31_gram3267_run0_eq

private def box27686_31_gram3267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3267_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram3267_left : Option (Grid 12) := box27686_31_gram3267_leftRows.map Grid.ofRows
private theorem box27686_31_gram3267_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3267_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram3267_left := by decide +kernel

private def box27686_31_gram3267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3267_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram3267_right : Option (Grid 12) := box27686_31_gram3267_rightRows.map Grid.ofRows
private theorem box27686_31_gram3267_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3267_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram3267_right := by decide +kernel

private def box27686_31_gram3268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3267_left.bind (run row27686Orientation.signs 31 0x6175762132a021306175a273a05170515031762132a0213021a761a5a273a0735073a65376536352537132a032a7a2735273a07275a1a471a37153717031))).map Grid.toRows)
private def box27686_31_gram3268_run0 : Option (Grid 12) := box27686_31_gram3268_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3268_run0_eq : (box27686_31_gram3267_left.bind (run row27686Orientation.signs 31 0x6175762132a021306175a273a05170515031762132a0213021a761a5a273a0735073a65376536352537132a032a7a2735273a07275a1a471a37153717031)) = box27686_31_gram3268_run0 := by decide +kernel

private theorem box27686_31_gram3268_run : box27686_31_gram3267_left.bind (run row27686Orientation.signs 31 0x6175762132a021306175a273a05170515031762132a0213021a761a5a273a0735073a65376536352537132a032a7a2735273a07275a1a471a37153717031) = box27686_31_gram3268_run0 :=
  box27686_31_gram3268_run0_eq

private def box27686_31_gram3268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3268_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3268_left : Option (Grid 12) := box27686_31_gram3268_leftRows.map Grid.ofRows
private theorem box27686_31_gram3268_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3268_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3268_left := by decide +kernel

private def box27686_31_gram3268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3268_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3268_right : Option (Grid 12) := box27686_31_gram3268_rightRows.map Grid.ofRows
private theorem box27686_31_gram3268_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3268_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3268_right := by decide +kernel

private def box27686_31_gram3269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3268_left.bind (run row27686Orientation.signs 32 0x63212130321063b996b832a721a798b6b3a686a5b38496a385a38573a273a372a621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a7a273a073a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram3269_run0 : Option (Grid 12) := box27686_31_gram3269_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3269_run0_eq : (box27686_31_gram3268_left.bind (run row27686Orientation.signs 32 0x63212130321063b996b832a721a798b6b3a686a5b38496a385a38573a273a372a621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a7a273a073a072a371537143717031)) = box27686_31_gram3269_run0 := by decide +kernel

private def box27686_31_gram3269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3269_run0.bind (run row27686Orientation.signs 12 0x63212130321063b996b832a721a798b6b3a686a5b38496a3))).map Grid.toRows)
private def box27686_31_gram3269_run32 : Option (Grid 12) := box27686_31_gram3269_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3269_run32_eq : (box27686_31_gram3269_run0.bind (run row27686Orientation.signs 12 0x63212130321063b996b832a721a798b6b3a686a5b38496a3)) = box27686_31_gram3269_run32 := by decide +kernel

private theorem box27686_31_gram3269_run : box27686_31_gram3268_left.bind (run row27686Orientation.signs 44 0x63212130321063b996b832a721a798b6b3a686a5b38496a385a38573a273a372a621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a7a273a073a072a371537143717031) = box27686_31_gram3269_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63212130321063b996b832a721a798b6b3a686a5b38496a385a38573a273a372a621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a7a273a073a072a371537143717031 box27686_31_gram3269_run0_eq (box27686_31_gram3269_run32_eq)

def box27686_31_gram3269 : Tree 12 := .close 44 0x63212130321063b996b832a721a798b6b3a686a5b38496a385a38573a273a372a621a3216321a94098402130321084a721a761a587a380a3a273a3724031a62132a02130321032a721a7a273a073a072a371537143717031
private theorem box27686_31_gram3269_checked : box27686_31_gram3269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3268_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3269_run (by decide +kernel)

private def box27686_31_gram3270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3268_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a372a32132a02130321032a721a7a273a372a371))).map Grid.toRows)
private def box27686_31_gram3270_run0 : Option (Grid 12) := box27686_31_gram3270_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3270_run0_eq : (box27686_31_gram3268_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a372a32132a02130321032a721a7a273a372a371)) = box27686_31_gram3270_run0 := by decide +kernel

private theorem box27686_31_gram3270_run : box27686_31_gram3268_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a372a32132a02130321032a721a7a273a372a371) = box27686_31_gram3270_run0 :=
  box27686_31_gram3270_run0_eq

def box27686_31_gram3270 : Tree 12 := .close 14 0x321032a721a7a273a372a32132a02130321032a721a7a273a372a371
private theorem box27686_31_gram3270_checked : box27686_31_gram3270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3268_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3270_run (by decide +kernel)

def box27686_31_gram3268 : Tree 12 := .split 31 0x6175762132a021306175a273a05170515031762132a0213021a761a5a273a0735073a65376536352537132a032a7a2735273a07275a1a471a37153717031 3 7 (74960377582070) box27686_31_gram3269 box27686_31_gram3270
private theorem box27686_31_gram3268_checked : box27686_31_gram3268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3267_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3268_run box27686_31_gram3268_left_eq box27686_31_gram3268_right_eq box27686_31_gram3269_checked box27686_31_gram3270_checked

private def box27686_31_gram3271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3267_right.bind (run row27686Orientation.signs 14 0x321021a7a273a37232a02130321032a721a7a2732173a072a3717031))).map Grid.toRows)
private def box27686_31_gram3271_run0 : Option (Grid 12) := box27686_31_gram3271_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3271_run0_eq : (box27686_31_gram3267_right.bind (run row27686Orientation.signs 14 0x321021a7a273a37232a02130321032a721a7a2732173a072a3717031)) = box27686_31_gram3271_run0 := by decide +kernel

private theorem box27686_31_gram3271_run : box27686_31_gram3267_right.bind (run row27686Orientation.signs 14 0x321021a7a273a37232a02130321032a721a7a2732173a072a3717031) = box27686_31_gram3271_run0 :=
  box27686_31_gram3271_run0_eq

def box27686_31_gram3271 : Tree 12 := .close 14 0x321021a7a273a37232a02130321032a721a7a2732173a072a3717031
private theorem box27686_31_gram3271_checked : box27686_31_gram3271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3267_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3271_run (by decide +kernel)

def box27686_31_gram3267 : Tree 12 := .split 6 0x637243a776a287a175a1a471 1 7 (-41300402572187) box27686_31_gram3268 box27686_31_gram3271
private theorem box27686_31_gram3267_checked : box27686_31_gram3267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3266_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3267_run box27686_31_gram3267_left_eq box27686_31_gram3267_right_eq box27686_31_gram3268_checked box27686_31_gram3271_checked

private def box27686_31_gram3272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3266_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a32132a02130321032a721a721a3a273a371a031))).map Grid.toRows)
private def box27686_31_gram3272_run0 : Option (Grid 12) := box27686_31_gram3272_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3272_run0_eq : (box27686_31_gram3266_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a32132a02130321032a721a721a3a273a371a031)) = box27686_31_gram3272_run0 := by decide +kernel

private theorem box27686_31_gram3272_run : box27686_31_gram3266_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a32132a02130321032a721a721a3a273a371a031) = box27686_31_gram3272_run0 :=
  box27686_31_gram3272_run0_eq

def box27686_31_gram3272 : Tree 12 := .close 14 0x321032a721a7a273a32132a02130321032a721a721a3a273a371a031
private theorem box27686_31_gram3272_checked : box27686_31_gram3272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3266_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3272_run (by decide +kernel)

def box27686_31_gram3266 : Tree 12 := .split 7 0x32a0a273a0313270a072a3717031 1 10 (153676122173985) box27686_31_gram3267 box27686_31_gram3272
private theorem box27686_31_gram3266_checked : box27686_31_gram3266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3265_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3266_run box27686_31_gram3266_left_eq box27686_31_gram3266_right_eq box27686_31_gram3267_checked box27686_31_gram3272_checked

private def box27686_31_gram3273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3265_right.bind (run row27686Orientation.signs 32 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2732130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031))).map Grid.toRows)
private def box27686_31_gram3273_run0 : Option (Grid 12) := box27686_31_gram3273_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3273_run0_eq : (box27686_31_gram3265_right.bind (run row27686Orientation.signs 32 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2732130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031)) = box27686_31_gram3273_run0 := by decide +kernel

private def box27686_31_gram3273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3273_run0.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a3212130321032a721a7a273a372a32121303210))).map Grid.toRows)
private def box27686_31_gram3273_run32 : Option (Grid 12) := box27686_31_gram3273_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3273_run32_eq : (box27686_31_gram3273_run0.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a3212130321032a721a7a273a372a32121303210)) = box27686_31_gram3273_run32 := by decide +kernel

private theorem box27686_31_gram3273_run : box27686_31_gram3265_right.bind (run row27686Orientation.signs 47 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2732130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031) = box27686_31_gram3273_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2732130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031 box27686_31_gram3273_run0_eq (box27686_31_gram3273_run32_eq)

def box27686_31_gram3273 : Tree 12 := .close 47 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2732130321021a7a2732130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031
private theorem box27686_31_gram3273_checked : box27686_31_gram3273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3265_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3273_run (by decide +kernel)

def box27686_31_gram3265 : Tree 12 := .split 0 0x0 3 7 (80818572367608) box27686_31_gram3266 box27686_31_gram3273
theorem box27686_31_gram3265_checked : box27686_31_gram3265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3215_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3265_run box27686_31_gram3265_left_eq box27686_31_gram3265_right_eq box27686_31_gram3266_checked box27686_31_gram3273_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

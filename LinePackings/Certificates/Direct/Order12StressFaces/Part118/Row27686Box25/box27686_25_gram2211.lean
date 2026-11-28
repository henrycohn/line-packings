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
private def box27686_25_gram2211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2177_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_25_gram2211_run0 : Option (Grid 12) := box27686_25_gram2211_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2211_run0_eq : (box27686_25_gram2177_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram2211_run0 := by decide +kernel

private theorem box27686_25_gram2211_run : box27686_25_gram2177_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram2211_run0 :=
  box27686_25_gram2211_run0_eq

private def box27686_25_gram2211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2211_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram2211_left : Option (Grid 12) := box27686_25_gram2211_leftRows.map Grid.ofRows
private theorem box27686_25_gram2211_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2211_run0 0 0 3 7 (78717578518465) false = box27686_25_gram2211_left := by decide +kernel

private def box27686_25_gram2211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2211_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram2211_right : Option (Grid 12) := box27686_25_gram2211_rightRows.map Grid.ofRows
private theorem box27686_25_gram2211_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2211_run0 0 0 3 7 (78717578518465) true = box27686_25_gram2211_right := by decide +kernel

private def box27686_25_gram2212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2211_left.bind (run row27686Orientation.signs 7 0x32a043a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_25_gram2212_run0 : Option (Grid 12) := box27686_25_gram2212_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2212_run0_eq : (box27686_25_gram2211_left.bind (run row27686Orientation.signs 7 0x32a043a7a273a073a072a3717031)) = box27686_25_gram2212_run0 := by decide +kernel

private theorem box27686_25_gram2212_run : box27686_25_gram2211_left.bind (run row27686Orientation.signs 7 0x32a043a7a273a073a072a3717031) = box27686_25_gram2212_run0 :=
  box27686_25_gram2212_run0_eq

private def box27686_25_gram2212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2212_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram2212_left : Option (Grid 12) := box27686_25_gram2212_leftRows.map Grid.ofRows
private theorem box27686_25_gram2212_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2212_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram2212_left := by decide +kernel

private def box27686_25_gram2212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2212_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram2212_right : Option (Grid 12) := box27686_25_gram2212_rightRows.map Grid.ofRows
private theorem box27686_25_gram2212_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2212_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram2212_right := by decide +kernel

private def box27686_25_gram2213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2212_left.bind (run row27686Orientation.signs 17 0x61a5a6537653635232a0a27352736372537132a032a7a273a073a07275a1a3717031))).map Grid.toRows)
private def box27686_25_gram2213_run0 : Option (Grid 12) := box27686_25_gram2213_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2213_run0_eq : (box27686_25_gram2212_left.bind (run row27686Orientation.signs 17 0x61a5a6537653635232a0a27352736372537132a032a7a273a073a07275a1a3717031)) = box27686_25_gram2213_run0 := by decide +kernel

private theorem box27686_25_gram2213_run : box27686_25_gram2212_left.bind (run row27686Orientation.signs 17 0x61a5a6537653635232a0a27352736372537132a032a7a273a073a07275a1a3717031) = box27686_25_gram2213_run0 :=
  box27686_25_gram2213_run0_eq

private def box27686_25_gram2213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2213_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram2213_left : Option (Grid 12) := box27686_25_gram2213_leftRows.map Grid.ofRows
private theorem box27686_25_gram2213_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2213_run0 0 0 1 10 (151885685685651) false = box27686_25_gram2213_left := by decide +kernel

private def box27686_25_gram2213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2213_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram2213_right : Option (Grid 12) := box27686_25_gram2213_rightRows.map Grid.ofRows
private theorem box27686_25_gram2213_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2213_run0 0 0 1 10 (151885685685651) true = box27686_25_gram2213_right := by decide +kernel

private def box27686_25_gram2214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2213_left.bind (run row27686Orientation.signs 29 0x21a7617587a3a273a372762132a0a273a37232a02130a273a37232a021a7a273a372a051705150315371954132a0a2735073a37287a175a154a1))).map Grid.toRows)
private def box27686_25_gram2214_run0 : Option (Grid 12) := box27686_25_gram2214_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2214_run0_eq : (box27686_25_gram2213_left.bind (run row27686Orientation.signs 29 0x21a7617587a3a273a372762132a0a273a37232a02130a273a37232a021a7a273a372a051705150315371954132a0a2735073a37287a175a154a1)) = box27686_25_gram2214_run0 := by decide +kernel

private theorem box27686_25_gram2214_run : box27686_25_gram2213_left.bind (run row27686Orientation.signs 29 0x21a7617587a3a273a372762132a0a273a37232a02130a273a37232a021a7a273a372a051705150315371954132a0a2735073a37287a175a154a1) = box27686_25_gram2214_run0 :=
  box27686_25_gram2214_run0_eq

private def box27686_25_gram2214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2214_run0 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram2214_left : Option (Grid 12) := box27686_25_gram2214_leftRows.map Grid.ofRows
private theorem box27686_25_gram2214_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2214_run0 0 0 3 7 (72814261636184) false = box27686_25_gram2214_left := by decide +kernel

private def box27686_25_gram2214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2214_run0 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram2214_right : Option (Grid 12) := box27686_25_gram2214_rightRows.map Grid.ofRows
private theorem box27686_25_gram2214_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2214_run0 0 0 3 7 (72814261636184) true = box27686_25_gram2214_right := by decide +kernel

private def box27686_25_gram2215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2214_left.bind (run row27686Orientation.signs 32 0x98b698a396a3a983a372a6218621a3216321a94098402130321084a721a798b6617587a382a380a3a2738273a073a37287a180a1967186717051973150314031762132a02130321032a721a7617587a3a2738173a073975395439143a372a072a371537143717031762132a02130))).map Grid.toRows)
private def box27686_25_gram2215_run0 : Option (Grid 12) := box27686_25_gram2215_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2215_run0_eq : (box27686_25_gram2214_left.bind (run row27686Orientation.signs 32 0x98b698a396a3a983a372a6218621a3216321a94098402130321084a721a798b6617587a382a380a3a2738273a073a37287a180a1967186717051973150314031762132a02130321032a721a7617587a3a2738173a073975395439143a372a072a371537143717031762132a02130)) = box27686_25_gram2215_run0 := by decide +kernel

private def box27686_25_gram2215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2215_run0.bind (run row27686Orientation.signs 23 0x98b698a396a3a983a372a6218621a3216321a94098402130321084a721a798b6617587a382a380a3a2738273a073))).map Grid.toRows)
private def box27686_25_gram2215_run32 : Option (Grid 12) := box27686_25_gram2215_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2215_run32_eq : (box27686_25_gram2215_run0.bind (run row27686Orientation.signs 23 0x98b698a396a3a983a372a6218621a3216321a94098402130321084a721a798b6617587a382a380a3a2738273a073)) = box27686_25_gram2215_run32 := by decide +kernel

private theorem box27686_25_gram2215_run : box27686_25_gram2214_left.bind (run row27686Orientation.signs 55 0x98b698a396a3a983a372a6218621a3216321a94098402130321084a721a798b6617587a382a380a3a2738273a073a37287a180a1967186717051973150314031762132a02130321032a721a7617587a3a2738173a073975395439143a372a072a371537143717031762132a02130) = box27686_25_gram2215_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x98b698a396a3a983a372a6218621a3216321a94098402130321084a721a798b6617587a382a380a3a2738273a073a37287a180a1967186717051973150314031762132a02130321032a721a7617587a3a2738173a073975395439143a372a072a371537143717031762132a02130 box27686_25_gram2215_run0_eq (box27686_25_gram2215_run32_eq)

def box27686_25_gram2215 : Tree 12 := .close 55 0x98b698a396a3a983a372a6218621a3216321a94098402130321084a721a798b6617587a382a380a3a2738273a073a37287a180a1967186717051973150314031762132a02130321032a721a7617587a3a2738173a073975395439143a372a072a371537143717031762132a02130
private theorem box27686_25_gram2215_checked : box27686_25_gram2215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2214_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2215_run (by decide +kernel)

private def box27686_25_gram2216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2214_right.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385a380a38573a073a672a472a372967142314031a6217621a32132a0984097402130321084a742a732a721a7617587a380a3a2732173a073975395439143a372a072a371437170317621))).map Grid.toRows)
private def box27686_25_gram2216_run0 : Option (Grid 12) := box27686_25_gram2216_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2216_run0_eq : (box27686_25_gram2214_right.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385a380a38573a073a672a472a372967142314031a6217621a32132a0984097402130321084a742a732a721a7617587a380a3a2732173a073975395439143a372a072a371437170317621)) = box27686_25_gram2216_run0 := by decide +kernel

private def box27686_25_gram2216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2216_run0.bind (run row27686Orientation.signs 10 0x409884a798b686a587a385a380a38573a073a672))).map Grid.toRows)
private def box27686_25_gram2216_run32 : Option (Grid 12) := box27686_25_gram2216_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2216_run32_eq : (box27686_25_gram2216_run0.bind (run row27686Orientation.signs 10 0x409884a798b686a587a385a380a38573a073a672)) = box27686_25_gram2216_run32 := by decide +kernel

private theorem box27686_25_gram2216_run : box27686_25_gram2214_right.bind (run row27686Orientation.signs 42 0x409884a798b686a587a385a380a38573a073a672a472a372967142314031a6217621a32132a0984097402130321084a742a732a721a7617587a380a3a2732173a073975395439143a372a072a371437170317621) = box27686_25_gram2216_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409884a798b686a587a385a380a38573a073a672a472a372967142314031a6217621a32132a0984097402130321084a742a732a721a7617587a380a3a2732173a073975395439143a372a072a371437170317621 box27686_25_gram2216_run0_eq (box27686_25_gram2216_run32_eq)

def box27686_25_gram2216 : Tree 12 := .close 42 0x409884a798b686a587a385a380a38573a073a672a472a372967142314031a6217621a32132a0984097402130321084a742a732a721a7617587a380a3a2732173a073975395439143a372a072a371437170317621
private theorem box27686_25_gram2216_checked : box27686_25_gram2216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2214_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2216_run (by decide +kernel)

def box27686_25_gram2214 : Tree 12 := .split 29 0x21a7617587a3a273a372762132a0a273a37232a02130a273a37232a021a7a273a372a051705150315371954132a0a2735073a37287a175a154a1 3 7 (72814261636184) box27686_25_gram2215 box27686_25_gram2216
private theorem box27686_25_gram2214_checked : box27686_25_gram2214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2213_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2214_run box27686_25_gram2214_left_eq box27686_25_gram2214_right_eq box27686_25_gram2215_checked box27686_25_gram2216_checked

private def box27686_25_gram2217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2213_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_25_gram2217_run0 : Option (Grid 12) := box27686_25_gram2217_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2217_run0_eq : (box27686_25_gram2213_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_25_gram2217_run0 := by decide +kernel

private theorem box27686_25_gram2217_run : box27686_25_gram2213_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_25_gram2217_run0 :=
  box27686_25_gram2217_run0_eq

def box27686_25_gram2217 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_25_gram2217_checked : box27686_25_gram2217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2213_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2217_run (by decide +kernel)

def box27686_25_gram2213 : Tree 12 := .split 17 0x61a5a6537653635232a0a27352736372537132a032a7a273a073a07275a1a3717031 1 10 (151885685685651) box27686_25_gram2214 box27686_25_gram2217
private theorem box27686_25_gram2213_checked : box27686_25_gram2213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2212_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2213_run box27686_25_gram2213_left_eq box27686_25_gram2213_right_eq box27686_25_gram2214_checked box27686_25_gram2217_checked

private def box27686_25_gram2218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2212_right.bind (run row27686Orientation.signs 14 0x321021a7a273a37232a02130321032a721a7a2732173a072a3717031))).map Grid.toRows)
private def box27686_25_gram2218_run0 : Option (Grid 12) := box27686_25_gram2218_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2218_run0_eq : (box27686_25_gram2212_right.bind (run row27686Orientation.signs 14 0x321021a7a273a37232a02130321032a721a7a2732173a072a3717031)) = box27686_25_gram2218_run0 := by decide +kernel

private theorem box27686_25_gram2218_run : box27686_25_gram2212_right.bind (run row27686Orientation.signs 14 0x321021a7a273a37232a02130321032a721a7a2732173a072a3717031) = box27686_25_gram2218_run0 :=
  box27686_25_gram2218_run0_eq

def box27686_25_gram2218 : Tree 12 := .close 14 0x321021a7a273a37232a02130321032a721a7a2732173a072a3717031
private theorem box27686_25_gram2218_checked : box27686_25_gram2218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2212_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2218_run (by decide +kernel)

def box27686_25_gram2212 : Tree 12 := .split 7 0x32a043a7a273a073a072a3717031 1 7 (-38475957199676) box27686_25_gram2213 box27686_25_gram2218
private theorem box27686_25_gram2212_checked : box27686_25_gram2212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2211_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2212_run box27686_25_gram2212_left_eq box27686_25_gram2212_right_eq box27686_25_gram2213_checked box27686_25_gram2218_checked

private def box27686_25_gram2219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2211_right.bind (run row27686Orientation.signs 32 0x321032a721a7a273a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a27332a0213032a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_25_gram2219_run0 : Option (Grid 12) := box27686_25_gram2219_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2219_run0_eq : (box27686_25_gram2211_right.bind (run row27686Orientation.signs 32 0x321032a721a7a273a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a27332a0213032a7a273a073a072a3717031)) = box27686_25_gram2219_run0 := by decide +kernel

private def box27686_25_gram2219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2219_run0.bind (run row27686Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27686_25_gram2219_run32 : Option (Grid 12) := box27686_25_gram2219_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2219_run32_eq : (box27686_25_gram2219_run0.bind (run row27686Orientation.signs 1 0x3210)) = box27686_25_gram2219_run32 := by decide +kernel

private theorem box27686_25_gram2219_run : box27686_25_gram2211_right.bind (run row27686Orientation.signs 33 0x321032a721a7a273a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a27332a0213032a7a273a073a072a3717031) = box27686_25_gram2219_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x321032a721a7a273a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a27332a0213032a7a273a073a072a3717031 box27686_25_gram2219_run0_eq (box27686_25_gram2219_run32_eq)

def box27686_25_gram2219 : Tree 12 := .close 33 0x321032a721a7a273a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a27332a0213032a7a273a073a072a3717031
private theorem box27686_25_gram2219_checked : box27686_25_gram2219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2211_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2219_run (by decide +kernel)

def box27686_25_gram2211 : Tree 12 := .split 1 0xa471 3 7 (78717578518465) box27686_25_gram2212 box27686_25_gram2219
theorem box27686_25_gram2211_checked : box27686_25_gram2211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2177_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2211_run box27686_25_gram2211_left_eq box27686_25_gram2211_right_eq box27686_25_gram2212_checked box27686_25_gram2219_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

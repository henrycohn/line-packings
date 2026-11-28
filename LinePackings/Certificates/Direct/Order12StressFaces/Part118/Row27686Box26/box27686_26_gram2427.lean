module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram2427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2391_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_26_gram2427_run0 : Option (Grid 12) := box27686_26_gram2427_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2427_run0_eq : (box27686_26_gram2391_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_26_gram2427_run0 := by decide +kernel

private theorem box27686_26_gram2427_run : box27686_26_gram2391_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_26_gram2427_run0 :=
  box27686_26_gram2427_run0_eq

private def box27686_26_gram2427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2427_run0 0 0 3 7 (79065890324188) false).map Grid.toRows)
private def box27686_26_gram2427_left : Option (Grid 12) := box27686_26_gram2427_leftRows.map Grid.ofRows
private theorem box27686_26_gram2427_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2427_run0 0 0 3 7 (79065890324188) false = box27686_26_gram2427_left := by decide +kernel

private def box27686_26_gram2427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2427_run0 0 0 3 7 (79065890324188) true).map Grid.toRows)
private def box27686_26_gram2427_right : Option (Grid 12) := box27686_26_gram2427_rightRows.map Grid.ofRows
private theorem box27686_26_gram2427_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2427_run0 0 0 3 7 (79065890324188) true = box27686_26_gram2427_right := by decide +kernel

private def box27686_26_gram2428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2427_left.bind (run row27686Orientation.signs 8 0x217332a0a273a073a072a37170313270))).map Grid.toRows)
private def box27686_26_gram2428_run0 : Option (Grid 12) := box27686_26_gram2428_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2428_run0_eq : (box27686_26_gram2427_left.bind (run row27686Orientation.signs 8 0x217332a0a273a073a072a37170313270)) = box27686_26_gram2428_run0 := by decide +kernel

private theorem box27686_26_gram2428_run : box27686_26_gram2427_left.bind (run row27686Orientation.signs 8 0x217332a0a273a073a072a37170313270) = box27686_26_gram2428_run0 :=
  box27686_26_gram2428_run0_eq

private def box27686_26_gram2428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2428_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram2428_left : Option (Grid 12) := box27686_26_gram2428_leftRows.map Grid.ofRows
private theorem box27686_26_gram2428_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2428_run0 0 0 1 10 (152183712950925) false = box27686_26_gram2428_left := by decide +kernel

private def box27686_26_gram2428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2428_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram2428_right : Option (Grid 12) := box27686_26_gram2428_rightRows.map Grid.ofRows
private theorem box27686_26_gram2428_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2428_run0 0 0 1 10 (152183712950925) true = box27686_26_gram2428_right := by decide +kernel

private def box27686_26_gram2429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2428_left.bind (run row27686Orientation.signs 6 0x32a0a273637243a775a1a471))).map Grid.toRows)
private def box27686_26_gram2429_run0 : Option (Grid 12) := box27686_26_gram2429_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2429_run0_eq : (box27686_26_gram2428_left.bind (run row27686Orientation.signs 6 0x32a0a273637243a775a1a471)) = box27686_26_gram2429_run0 := by decide +kernel

private theorem box27686_26_gram2429_run : box27686_26_gram2428_left.bind (run row27686Orientation.signs 6 0x32a0a273637243a775a1a471) = box27686_26_gram2429_run0 :=
  box27686_26_gram2429_run0_eq

private def box27686_26_gram2429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2429_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2429_left : Option (Grid 12) := box27686_26_gram2429_leftRows.map Grid.ofRows
private theorem box27686_26_gram2429_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2429_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2429_left := by decide +kernel

private def box27686_26_gram2429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2429_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2429_right : Option (Grid 12) := box27686_26_gram2429_rightRows.map Grid.ofRows
private theorem box27686_26_gram2429_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2429_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2429_right := by decide +kernel

private def box27686_26_gram2430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2429_left.bind (run row27686Orientation.signs 32 0x21a76175a273a37232a0a273a37232a0a05170515031762161a5a2735073a653765363525371403132a0213032a75273a073a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram2430_run0 : Option (Grid 12) := box27686_26_gram2430_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2430_run0_eq : (box27686_26_gram2429_left.bind (run row27686Orientation.signs 32 0x21a76175a273a37232a0a273a37232a0a05170515031762161a5a2735073a653765363525371403132a0213032a75273a073a07275a1a471a371537143717031)) = box27686_26_gram2430_run0 := by decide +kernel

private theorem box27686_26_gram2430_run : box27686_26_gram2429_left.bind (run row27686Orientation.signs 32 0x21a76175a273a37232a0a273a37232a0a05170515031762161a5a2735073a653765363525371403132a0213032a75273a073a07275a1a471a371537143717031) = box27686_26_gram2430_run0 :=
  box27686_26_gram2430_run0_eq

private def box27686_26_gram2430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2430_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2430_left : Option (Grid 12) := box27686_26_gram2430_leftRows.map Grid.ofRows
private theorem box27686_26_gram2430_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2430_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2430_left := by decide +kernel

private def box27686_26_gram2430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2430_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2430_right : Option (Grid 12) := box27686_26_gram2430_rightRows.map Grid.ofRows
private theorem box27686_26_gram2430_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2430_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2430_right := by decide +kernel

private def box27686_26_gram2431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2430_left.bind (run row27686Orientation.signs 30 0x96b898b696a3a6218621a3216321a94098402130321084a781a721a761a587a382a380a3a2738273a372a62132a0213032a787a3a273a072a3717031))).map Grid.toRows)
private def box27686_26_gram2431_run0 : Option (Grid 12) := box27686_26_gram2431_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2431_run0_eq : (box27686_26_gram2430_left.bind (run row27686Orientation.signs 30 0x96b898b696a3a6218621a3216321a94098402130321084a781a721a761a587a382a380a3a2738273a372a62132a0213032a787a3a273a072a3717031)) = box27686_26_gram2431_run0 := by decide +kernel

private theorem box27686_26_gram2431_run : box27686_26_gram2430_left.bind (run row27686Orientation.signs 30 0x96b898b696a3a6218621a3216321a94098402130321084a781a721a761a587a382a380a3a2738273a372a62132a0213032a787a3a273a072a3717031) = box27686_26_gram2431_run0 :=
  box27686_26_gram2431_run0_eq

def box27686_26_gram2431 : Tree 12 := .close 30 0x96b898b696a3a6218621a3216321a94098402130321084a781a721a761a587a382a380a3a2738273a372a62132a0213032a787a3a273a072a3717031
private theorem box27686_26_gram2431_checked : box27686_26_gram2431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2430_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2431_run (by decide +kernel)

private def box27686_26_gram2432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2430_right.bind (run row27686Orientation.signs 32 0x409884a798b686a587a396a385a390a380a3a6738573a073a472a372703242314031a6217621a3216321532198a032a0a9402130321043a742a732a721a7617587a380a3a2732173a073a372a072a3717031762132a02130))).map Grid.toRows)
private def box27686_26_gram2432_run0 : Option (Grid 12) := box27686_26_gram2432_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2432_run0_eq : (box27686_26_gram2430_right.bind (run row27686Orientation.signs 32 0x409884a798b686a587a396a385a390a380a3a6738573a073a472a372703242314031a6217621a3216321532198a032a0a9402130321043a742a732a721a7617587a380a3a2732173a073a372a072a3717031762132a02130)) = box27686_26_gram2432_run0 := by decide +kernel

private def box27686_26_gram2432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2432_run0.bind (run row27686Orientation.signs 12 0x409884a798b686a587a396a385a390a380a3a6738573a073))).map Grid.toRows)
private def box27686_26_gram2432_run32 : Option (Grid 12) := box27686_26_gram2432_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2432_run32_eq : (box27686_26_gram2432_run0.bind (run row27686Orientation.signs 12 0x409884a798b686a587a396a385a390a380a3a6738573a073)) = box27686_26_gram2432_run32 := by decide +kernel

private theorem box27686_26_gram2432_run : box27686_26_gram2430_right.bind (run row27686Orientation.signs 44 0x409884a798b686a587a396a385a390a380a3a6738573a073a472a372703242314031a6217621a3216321532198a032a0a9402130321043a742a732a721a7617587a380a3a2732173a073a372a072a3717031762132a02130) = box27686_26_gram2432_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x409884a798b686a587a396a385a390a380a3a6738573a073a472a372703242314031a6217621a3216321532198a032a0a9402130321043a742a732a721a7617587a380a3a2732173a073a372a072a3717031762132a02130 box27686_26_gram2432_run0_eq (box27686_26_gram2432_run32_eq)

def box27686_26_gram2432 : Tree 12 := .close 44 0x409884a798b686a587a396a385a390a380a3a6738573a073a472a372703242314031a6217621a3216321532198a032a0a9402130321043a742a732a721a7617587a380a3a2732173a073a372a072a3717031762132a02130
private theorem box27686_26_gram2432_checked : box27686_26_gram2432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2430_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2432_run (by decide +kernel)

def box27686_26_gram2430 : Tree 12 := .split 32 0x21a76175a273a37232a0a273a37232a0a05170515031762161a5a2735073a653765363525371403132a0213032a75273a073a07275a1a471a371537143717031 3 7 (73170009526101) box27686_26_gram2431 box27686_26_gram2432
private theorem box27686_26_gram2430_checked : box27686_26_gram2430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2429_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2430_run box27686_26_gram2430_left_eq box27686_26_gram2430_right_eq box27686_26_gram2431_checked box27686_26_gram2432_checked

private def box27686_26_gram2433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2429_right.bind (run row27686Orientation.signs 15 0x321032a721a7a273a32132a02130321032a721a7a2732173a072a3717031))).map Grid.toRows)
private def box27686_26_gram2433_run0 : Option (Grid 12) := box27686_26_gram2433_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2433_run0_eq : (box27686_26_gram2429_right.bind (run row27686Orientation.signs 15 0x321032a721a7a273a32132a02130321032a721a7a2732173a072a3717031)) = box27686_26_gram2433_run0 := by decide +kernel

private theorem box27686_26_gram2433_run : box27686_26_gram2429_right.bind (run row27686Orientation.signs 15 0x321032a721a7a273a32132a02130321032a721a7a2732173a072a3717031) = box27686_26_gram2433_run0 :=
  box27686_26_gram2433_run0_eq

def box27686_26_gram2433 : Tree 12 := .close 15 0x321032a721a7a273a32132a02130321032a721a7a2732173a072a3717031
private theorem box27686_26_gram2433_checked : box27686_26_gram2433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2429_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2433_run (by decide +kernel)

def box27686_26_gram2429 : Tree 12 := .split 6 0x32a0a273637243a775a1a471 1 7 (-38946335238856) box27686_26_gram2430 box27686_26_gram2433
private theorem box27686_26_gram2429_checked : box27686_26_gram2429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2428_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2429_run box27686_26_gram2429_left_eq box27686_26_gram2429_right_eq box27686_26_gram2430_checked box27686_26_gram2433_checked

private def box27686_26_gram2434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2428_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031))).map Grid.toRows)
private def box27686_26_gram2434_run0 : Option (Grid 12) := box27686_26_gram2434_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2434_run0_eq : (box27686_26_gram2428_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031)) = box27686_26_gram2434_run0 := by decide +kernel

private theorem box27686_26_gram2434_run : box27686_26_gram2428_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031) = box27686_26_gram2434_run0 :=
  box27686_26_gram2434_run0_eq

def box27686_26_gram2434 : Tree 12 := .close 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031
private theorem box27686_26_gram2434_checked : box27686_26_gram2434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2428_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2434_run (by decide +kernel)

def box27686_26_gram2428 : Tree 12 := .split 8 0x217332a0a273a073a072a37170313270 1 10 (152183712950925) box27686_26_gram2429 box27686_26_gram2434
private theorem box27686_26_gram2428_checked : box27686_26_gram2428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2427_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2428_run box27686_26_gram2428_left_eq box27686_26_gram2428_right_eq box27686_26_gram2429_checked box27686_26_gram2434_checked

private def box27686_26_gram2435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2427_right.bind (run row27686Orientation.signs 32 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2732130321021a7a27332a0213032a7a273a073a072a37170313270))).map Grid.toRows)
private def box27686_26_gram2435_run0 : Option (Grid 12) := box27686_26_gram2435_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2435_run0_eq : (box27686_26_gram2427_right.bind (run row27686Orientation.signs 32 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2732130321021a7a27332a0213032a7a273a073a072a37170313270)) = box27686_26_gram2435_run0 := by decide +kernel

private theorem box27686_26_gram2435_run : box27686_26_gram2427_right.bind (run row27686Orientation.signs 32 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2732130321021a7a27332a0213032a7a273a073a072a37170313270) = box27686_26_gram2435_run0 :=
  box27686_26_gram2435_run0_eq

def box27686_26_gram2435 : Tree 12 := .close 32 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a372321021a7a2732130321021a7a27332a0213032a7a273a073a072a37170313270
private theorem box27686_26_gram2435_checked : box27686_26_gram2435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2427_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2435_run (by decide +kernel)

def box27686_26_gram2427 : Tree 12 := .split 1 0x7031 3 7 (79065890324188) box27686_26_gram2428 box27686_26_gram2435
theorem box27686_26_gram2427_checked : box27686_26_gram2427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2391_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2427_run box27686_26_gram2427_left_eq box27686_26_gram2427_right_eq box27686_26_gram2428_checked box27686_26_gram2435_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

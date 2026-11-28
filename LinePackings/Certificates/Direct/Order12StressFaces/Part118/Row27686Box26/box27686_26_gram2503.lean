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
private def box27686_26_gram2503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2257_right.bind (run row27686Orientation.signs 9 0x321021303210213032a7a27354a1a471a351))).map Grid.toRows)
private def box27686_26_gram2503_run0 : Option (Grid 12) := box27686_26_gram2503_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2503_run0_eq : (box27686_26_gram2257_right.bind (run row27686Orientation.signs 9 0x321021303210213032a7a27354a1a471a351)) = box27686_26_gram2503_run0 := by decide +kernel

private theorem box27686_26_gram2503_run : box27686_26_gram2257_right.bind (run row27686Orientation.signs 9 0x321021303210213032a7a27354a1a471a351) = box27686_26_gram2503_run0 :=
  box27686_26_gram2503_run0_eq

private def box27686_26_gram2503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2503_run0 0 0 1 7 (-72738464648438) false).map Grid.toRows)
private def box27686_26_gram2503_left : Option (Grid 12) := box27686_26_gram2503_leftRows.map Grid.ofRows
private theorem box27686_26_gram2503_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2503_run0 0 0 1 7 (-72738464648438) false = box27686_26_gram2503_left := by decide +kernel

private def box27686_26_gram2503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2503_run0 0 0 1 7 (-72738464648438) true).map Grid.toRows)
private def box27686_26_gram2503_right : Option (Grid 12) := box27686_26_gram2503_rightRows.map Grid.ofRows
private theorem box27686_26_gram2503_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2503_run0 0 0 1 7 (-72738464648438) true = box27686_26_gram2503_right := by decide +kernel

private def box27686_26_gram2504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2503_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_26_gram2504_run0 : Option (Grid 12) := box27686_26_gram2504_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2504_run0_eq : (box27686_26_gram2503_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_26_gram2504_run0 := by decide +kernel

private theorem box27686_26_gram2504_run : box27686_26_gram2503_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_26_gram2504_run0 :=
  box27686_26_gram2504_run0_eq

private def box27686_26_gram2504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2504_run0 0 0 3 7 (90857651920362) false).map Grid.toRows)
private def box27686_26_gram2504_left : Option (Grid 12) := box27686_26_gram2504_leftRows.map Grid.ofRows
private theorem box27686_26_gram2504_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2504_run0 0 0 3 7 (90857651920362) false = box27686_26_gram2504_left := by decide +kernel

private def box27686_26_gram2504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2504_run0 0 0 3 7 (90857651920362) true).map Grid.toRows)
private def box27686_26_gram2504_right : Option (Grid 12) := box27686_26_gram2504_rightRows.map Grid.ofRows
private theorem box27686_26_gram2504_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2504_run0 0 0 3 7 (90857651920362) true = box27686_26_gram2504_right := by decide +kernel

private theorem box27686_26_gram2505_run : box27686_26_gram2504_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2504_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2504_left

private def box27686_26_gram2505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2504_left 0 0 1 10 (186138645909633) false).map Grid.toRows)
private def box27686_26_gram2505_left : Option (Grid 12) := box27686_26_gram2505_leftRows.map Grid.ofRows
private theorem box27686_26_gram2505_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2504_left 0 0 1 10 (186138645909633) false = box27686_26_gram2505_left := by decide +kernel

private def box27686_26_gram2505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2504_left 0 0 1 10 (186138645909633) true).map Grid.toRows)
private def box27686_26_gram2505_right : Option (Grid 12) := box27686_26_gram2505_rightRows.map Grid.ofRows
private theorem box27686_26_gram2505_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2504_left 0 0 1 10 (186138645909633) true = box27686_26_gram2505_right := by decide +kernel

private def box27686_26_gram2506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2505_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_26_gram2506_run0 : Option (Grid 12) := box27686_26_gram2506_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2506_run0_eq : (box27686_26_gram2505_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_26_gram2506_run0 := by decide +kernel

private theorem box27686_26_gram2506_run : box27686_26_gram2505_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_26_gram2506_run0 :=
  box27686_26_gram2506_run0_eq

private def box27686_26_gram2506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2506_run0 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram2506_left : Option (Grid 12) := box27686_26_gram2506_leftRows.map Grid.ofRows
private theorem box27686_26_gram2506_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2506_run0 0 0 1 7 (-95266550921493) false = box27686_26_gram2506_left := by decide +kernel

private def box27686_26_gram2506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2506_run0 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram2506_right : Option (Grid 12) := box27686_26_gram2506_rightRows.map Grid.ofRows
private theorem box27686_26_gram2506_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2506_run0 0 0 1 7 (-95266550921493) true = box27686_26_gram2506_right := by decide +kernel

private def box27686_26_gram2507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2506_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_26_gram2507_run0 : Option (Grid 12) := box27686_26_gram2507_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2507_run0_eq : (box27686_26_gram2506_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_26_gram2507_run0 := by decide +kernel

private theorem box27686_26_gram2507_run : box27686_26_gram2506_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_26_gram2507_run0 :=
  box27686_26_gram2507_run0_eq

def box27686_26_gram2507 : Tree 12 := .close 2 0xa7517531
private theorem box27686_26_gram2507_checked : box27686_26_gram2507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2506_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2507_run (by decide +kernel)

private def box27686_26_gram2508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2506_right.bind (run row27686Orientation.signs 25 0x75a35371a351735175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a35371a35175a3507353717051))).map Grid.toRows)
private def box27686_26_gram2508_run0 : Option (Grid 12) := box27686_26_gram2508_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2508_run0_eq : (box27686_26_gram2506_right.bind (run row27686Orientation.signs 25 0x75a35371a351735175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a35371a35175a3507353717051)) = box27686_26_gram2508_run0 := by decide +kernel

private theorem box27686_26_gram2508_run : box27686_26_gram2506_right.bind (run row27686Orientation.signs 25 0x75a35371a351735175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a35371a35175a3507353717051) = box27686_26_gram2508_run0 :=
  box27686_26_gram2508_run0_eq

private def box27686_26_gram2508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2508_run0 0 0 1 10 (174820334923397) false).map Grid.toRows)
private def box27686_26_gram2508_left : Option (Grid 12) := box27686_26_gram2508_leftRows.map Grid.ofRows
private theorem box27686_26_gram2508_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2508_run0 0 0 1 10 (174820334923397) false = box27686_26_gram2508_left := by decide +kernel

private def box27686_26_gram2508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2508_run0 0 0 1 10 (174820334923397) true).map Grid.toRows)
private def box27686_26_gram2508_right : Option (Grid 12) := box27686_26_gram2508_rightRows.map Grid.ofRows
private theorem box27686_26_gram2508_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2508_run0 0 0 1 10 (174820334923397) true = box27686_26_gram2508_right := by decide +kernel

private def box27686_26_gram2509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2508_left.bind (run row27686Orientation.signs 32 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a3517351a05150314031a62132a0a94061a575a390a3a2735371a35173514351a051a62132a0213043a732a761a575a3a27354715371a35173515031a62132a761a575a35371a3517351a62132a0a940213032a761a575a3a2735371a451a3517351a05154315031403132a075a3a2735371a3517351435143a732a775a354715371a3517351a67575a363725371a351735132a075a3a27380a1a4715371a3517351a051))).map Grid.toRows)
private def box27686_26_gram2509_run0 : Option (Grid 12) := box27686_26_gram2509_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2509_run0_eq : (box27686_26_gram2508_left.bind (run row27686Orientation.signs 32 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a3517351a05150314031a62132a0a94061a575a390a3a2735371a35173514351a051a62132a0213043a732a761a575a3a27354715371a35173515031a62132a761a575a35371a3517351a62132a0a940213032a761a575a3a2735371a451a3517351a05154315031403132a075a3a2735371a3517351435143a732a775a354715371a3517351a67575a363725371a351735132a075a3a27380a1a4715371a3517351a051)) = box27686_26_gram2509_run0 := by decide +kernel

private def box27686_26_gram2509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2509_run0.bind (run row27686Orientation.signs 32 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a3517351a05150314031a62132a0a94061a575a390a3a2735371a35173514351a051a62132a0213043a732a761a575a3a27354715371a35173515031a62132a761a575a35371a3517351a62132a0a940213032a761a575a3a2735371a451a3517351a051))).map Grid.toRows)
private def box27686_26_gram2509_run32 : Option (Grid 12) := box27686_26_gram2509_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2509_run32_eq : (box27686_26_gram2509_run0.bind (run row27686Orientation.signs 32 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a3517351a05150314031a62132a0a94061a575a390a3a2735371a35173514351a051a62132a0213043a732a761a575a3a27354715371a35173515031a62132a761a575a35371a3517351a62132a0a940213032a761a575a3a2735371a451a3517351a051)) = box27686_26_gram2509_run32 := by decide +kernel

private def box27686_26_gram2509_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2509_run32.bind (run row27686Orientation.signs 32 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a3517351a05150314031a62132a0a94061a575a390a3a2735371a35173514351a051a621))).map Grid.toRows)
private def box27686_26_gram2509_run64 : Option (Grid 12) := box27686_26_gram2509_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2509_run64_eq : (box27686_26_gram2509_run32.bind (run row27686Orientation.signs 32 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a3517351a05150314031a62132a0a94061a575a390a3a2735371a35173514351a051a621)) = box27686_26_gram2509_run64 := by decide +kernel

private def box27686_26_gram2509_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2509_run64.bind (run row27686Orientation.signs 32 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a0515431))).map Grid.toRows)
private def box27686_26_gram2509_run96 : Option (Grid 12) := box27686_26_gram2509_run96Rows.map Grid.ofRows
private theorem box27686_26_gram2509_run96_eq : (box27686_26_gram2509_run64.bind (run row27686Orientation.signs 32 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a0515431)) = box27686_26_gram2509_run96 := by decide +kernel

private def box27686_26_gram2509_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2509_run96.bind (run row27686Orientation.signs 22 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a9402130))).map Grid.toRows)
private def box27686_26_gram2509_run128 : Option (Grid 12) := box27686_26_gram2509_run128Rows.map Grid.ofRows
private theorem box27686_26_gram2509_run128_eq : (box27686_26_gram2509_run96.bind (run row27686Orientation.signs 22 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a9402130)) = box27686_26_gram2509_run128 := by decide +kernel

private theorem box27686_26_gram2509_run : box27686_26_gram2508_left.bind (run row27686Orientation.signs 150 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a3517351a05150314031a62132a0a94061a575a390a3a2735371a35173514351a051a62132a0213043a732a761a575a3a27354715371a35173515031a62132a761a575a35371a3517351a62132a0a940213032a761a575a3a2735371a451a3517351a05154315031403132a075a3a2735371a3517351435143a732a775a354715371a3517351a67575a363725371a351735132a075a3a27380a1a4715371a3517351a051) = box27686_26_gram2509_run128 :=
  run_from_eq row27686Orientation.signs 32 118 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a3517351a05150314031a62132a0a94061a575a390a3a2735371a35173514351a051a62132a0213043a732a761a575a3a27354715371a35173515031a62132a761a575a35371a3517351a62132a0a940213032a761a575a3a2735371a451a3517351a05154315031403132a075a3a2735371a3517351435143a732a775a354715371a3517351a67575a363725371a351735132a075a3a27380a1a4715371a3517351a051 box27686_26_gram2509_run0_eq (run_from_eq row27686Orientation.signs 32 86 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a3517351a05150314031a62132a0a94061a575a390a3a2735371a35173514351a051a62132a0213043a732a761a575a3a27354715371a35173515031a62132a761a575a35371a3517351a62132a0a940213032a761a575a3a2735371a451a3517351a051 box27686_26_gram2509_run32_eq (run_from_eq row27686Orientation.signs 32 54 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a3517351a05150314031a62132a0a94061a575a390a3a2735371a35173514351a051a621 box27686_26_gram2509_run64_eq (run_from_eq row27686Orientation.signs 32 22 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a0515431 box27686_26_gram2509_run96_eq (box27686_26_gram2509_run128_eq))))

private def box27686_26_gram2509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2509_run128 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram2509_left : Option (Grid 12) := box27686_26_gram2509_leftRows.map Grid.ofRows
private theorem box27686_26_gram2509_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2509_run128 0 0 1 7 (-84002507784966) false = box27686_26_gram2509_left := by decide +kernel

private def box27686_26_gram2509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2509_run128 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram2509_right : Option (Grid 12) := box27686_26_gram2509_rightRows.map Grid.ofRows
private theorem box27686_26_gram2509_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2509_run128 0 0 1 7 (-84002507784966) true = box27686_26_gram2509_right := by decide +kernel

private def box27686_26_gram2510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2509_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_26_gram2510_run0 : Option (Grid 12) := box27686_26_gram2510_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2510_run0_eq : (box27686_26_gram2509_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_26_gram2510_run0 := by decide +kernel

private theorem box27686_26_gram2510_run : box27686_26_gram2509_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_26_gram2510_run0 :=
  box27686_26_gram2510_run0_eq

def box27686_26_gram2510 : Tree 12 := .close 2 0xa1757531
private theorem box27686_26_gram2510_checked : box27686_26_gram2510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2509_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2510_run (by decide +kernel)

private def box27686_26_gram2511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2509_right.bind (run row27686Orientation.signs 32 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031a621862176216321a9409840213086b943a732a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a35173514351a051543150314031a62186217621632132a0a9409840213086b943a732a761a5637587a396a375a381a390a380a3a2738273a671847154715371a451a35173514351a051543150314031a6217621632132a0a9409840213043a732a761a5637587a381a390a380a3a27375a1a671a471847154715371a3517351a05150314031a621762132a0a9402130))).map Grid.toRows)
private def box27686_26_gram2511_run0 : Option (Grid 12) := box27686_26_gram2511_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2511_run0_eq : (box27686_26_gram2509_right.bind (run row27686Orientation.signs 32 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031a621862176216321a9409840213086b943a732a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a35173514351a051543150314031a62186217621632132a0a9409840213086b943a732a761a5637587a396a375a381a390a380a3a2738273a671847154715371a451a35173514351a051543150314031a6217621632132a0a9409840213043a732a761a5637587a381a390a380a3a27375a1a671a471847154715371a3517351a05150314031a621762132a0a9402130)) = box27686_26_gram2511_run0 := by decide +kernel

private def box27686_26_gram2511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2511_run0.bind (run row27686Orientation.signs 32 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031a621862176216321a9409840213086b943a732a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a35173514351a051543150314031a62186217621632132a0a9409840213086b943a732a761a5637587a396a375a381a390a380a3a2738273a671847154715371a451a35173514351a051543150314031))).map Grid.toRows)
private def box27686_26_gram2511_run32 : Option (Grid 12) := box27686_26_gram2511_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2511_run32_eq : (box27686_26_gram2511_run0.bind (run row27686Orientation.signs 32 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031a621862176216321a9409840213086b943a732a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a35173514351a051543150314031a62186217621632132a0a9409840213086b943a732a761a5637587a396a375a381a390a380a3a2738273a671847154715371a451a35173514351a051543150314031)) = box27686_26_gram2511_run32 := by decide +kernel

private def box27686_26_gram2511_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2511_run32.bind (run row27686Orientation.signs 32 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031a621862176216321a9409840213086b943a732a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a35173514351a051543150314031a621))).map Grid.toRows)
private def box27686_26_gram2511_run64 : Option (Grid 12) := box27686_26_gram2511_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2511_run64_eq : (box27686_26_gram2511_run32.bind (run row27686Orientation.signs 32 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031a621862176216321a9409840213086b943a732a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a35173514351a051543150314031a621)) = box27686_26_gram2511_run64 := by decide +kernel

private def box27686_26_gram2511_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2511_run64.bind (run row27686Orientation.signs 21 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031))).map Grid.toRows)
private def box27686_26_gram2511_run96 : Option (Grid 12) := box27686_26_gram2511_run96Rows.map Grid.ofRows
private theorem box27686_26_gram2511_run96_eq : (box27686_26_gram2511_run64.bind (run row27686Orientation.signs 21 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031)) = box27686_26_gram2511_run96 := by decide +kernel

private theorem box27686_26_gram2511_run : box27686_26_gram2509_right.bind (run row27686Orientation.signs 117 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031a621862176216321a9409840213086b943a732a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a35173514351a051543150314031a62186217621632132a0a9409840213086b943a732a761a5637587a396a375a381a390a380a3a2738273a671847154715371a451a35173514351a051543150314031a6217621632132a0a9409840213043a732a761a5637587a381a390a380a3a27375a1a671a471847154715371a3517351a05150314031a621762132a0a9402130) = box27686_26_gram2511_run96 :=
  run_from_eq row27686Orientation.signs 32 85 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031a621862176216321a9409840213086b943a732a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a35173514351a051543150314031a62186217621632132a0a9409840213086b943a732a761a5637587a396a375a381a390a380a3a2738273a671847154715371a451a35173514351a051543150314031a6217621632132a0a9409840213043a732a761a5637587a381a390a380a3a27375a1a671a471847154715371a3517351a05150314031a621762132a0a9402130 box27686_26_gram2511_run0_eq (run_from_eq row27686Orientation.signs 32 53 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031a621862176216321a9409840213086b943a732a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a35173514351a051543150314031a62186217621632132a0a9409840213086b943a732a761a5637587a396a375a381a390a380a3a2738273a671847154715371a451a35173514351a051543150314031 box27686_26_gram2511_run32_eq (run_from_eq row27686Orientation.signs 32 21 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031a621862176216321a9409840213086b943a732a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a35173514351a051543150314031a621 box27686_26_gram2511_run64_eq (box27686_26_gram2511_run96_eq)))

def box27686_26_gram2511 : Tree 12 := .close 117 0xa9839863a351a94086b963a996b898b6637596a375a390a3a6715371a451a3517351a051543150314031a621862176216321a9409840213086b943a732a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a35173514351a051543150314031a62186217621632132a0a9409840213086b943a732a761a5637587a396a375a381a390a380a3a2738273a671847154715371a451a35173514351a051543150314031a6217621632132a0a9409840213043a732a761a5637587a381a390a380a3a27375a1a671a471847154715371a3517351a05150314031a621762132a0a9402130
private theorem box27686_26_gram2511_checked : box27686_26_gram2511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2509_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2511_run (by decide +kernel)

def box27686_26_gram2509 : Tree 12 := .split 150 0x84a743a732a761a587a375a381a390a3a2735371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a05150314031a62132a0a940213043a732a761a575a390a3a27354715371a451a35173514351a051543150314031a62132a0a940213043a732a761a575a390a3a27354715371a3517351a05150314031a62132a0a94061a575a390a3a2735371a35173514351a051a62132a0213043a732a761a575a3a27354715371a35173515031a62132a761a575a35371a3517351a62132a0a940213032a761a575a3a2735371a451a3517351a05154315031403132a075a3a2735371a3517351435143a732a775a354715371a3517351a67575a363725371a351735132a075a3a27380a1a4715371a3517351a051 1 7 (-84002507784966) box27686_26_gram2510 box27686_26_gram2511
private theorem box27686_26_gram2509_checked : box27686_26_gram2509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2508_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2509_run box27686_26_gram2509_left_eq box27686_26_gram2509_right_eq box27686_26_gram2510_checked box27686_26_gram2511_checked

private def box27686_26_gram2512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2508_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram2512_run0 : Option (Grid 12) := box27686_26_gram2512_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2512_run0_eq : (box27686_26_gram2508_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram2512_run0 := by decide +kernel

private theorem box27686_26_gram2512_run : box27686_26_gram2508_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram2512_run0 :=
  box27686_26_gram2512_run0_eq

def box27686_26_gram2512 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram2512_checked : box27686_26_gram2512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2508_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2512_run (by decide +kernel)

def box27686_26_gram2508 : Tree 12 := .split 25 0x75a35371a351735175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a35371a35175a3507353717051 1 10 (174820334923397) box27686_26_gram2509 box27686_26_gram2512
private theorem box27686_26_gram2508_checked : box27686_26_gram2508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2506_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2508_run box27686_26_gram2508_left_eq box27686_26_gram2508_right_eq box27686_26_gram2509_checked box27686_26_gram2512_checked

def box27686_26_gram2506 : Tree 12 := .split 1 0x75a3 1 7 (-95266550921493) box27686_26_gram2507 box27686_26_gram2508
private theorem box27686_26_gram2506_checked : box27686_26_gram2506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2505_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2506_run box27686_26_gram2506_left_eq box27686_26_gram2506_right_eq box27686_26_gram2507_checked box27686_26_gram2508_checked

private def box27686_26_gram2513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2505_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram2513_run0 : Option (Grid 12) := box27686_26_gram2513_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2513_run0_eq : (box27686_26_gram2505_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram2513_run0 := by decide +kernel

private theorem box27686_26_gram2513_run : box27686_26_gram2505_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram2513_run0 :=
  box27686_26_gram2513_run0_eq

def box27686_26_gram2513 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram2513_checked : box27686_26_gram2513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2505_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2513_run (by decide +kernel)

def box27686_26_gram2505 : Tree 12 := .split 0 0x0 1 10 (186138645909633) box27686_26_gram2506 box27686_26_gram2513
private theorem box27686_26_gram2505_checked : box27686_26_gram2505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2504_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2505_run box27686_26_gram2505_left_eq box27686_26_gram2505_right_eq box27686_26_gram2506_checked box27686_26_gram2513_checked

private def box27686_26_gram2514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2504_right.bind (run row27686Orientation.signs 3 0xa17575a37531))).map Grid.toRows)
private def box27686_26_gram2514_run0 : Option (Grid 12) := box27686_26_gram2514_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2514_run0_eq : (box27686_26_gram2504_right.bind (run row27686Orientation.signs 3 0xa17575a37531)) = box27686_26_gram2514_run0 := by decide +kernel

private theorem box27686_26_gram2514_run : box27686_26_gram2504_right.bind (run row27686Orientation.signs 3 0xa17575a37531) = box27686_26_gram2514_run0 :=
  box27686_26_gram2514_run0_eq

def box27686_26_gram2514 : Tree 12 := .close 3 0xa17575a37531
private theorem box27686_26_gram2514_checked : box27686_26_gram2514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2504_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2514_run (by decide +kernel)

def box27686_26_gram2504 : Tree 12 := .split 1 0x75a1 3 7 (90857651920362) box27686_26_gram2505 box27686_26_gram2514
private theorem box27686_26_gram2504_checked : box27686_26_gram2504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2503_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2504_run box27686_26_gram2504_left_eq box27686_26_gram2504_right_eq box27686_26_gram2505_checked box27686_26_gram2514_checked

private def box27686_26_gram2515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2503_right.bind (run row27686Orientation.signs 4 0x54a1a17575a37541))).map Grid.toRows)
private def box27686_26_gram2515_run0 : Option (Grid 12) := box27686_26_gram2515_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2515_run0_eq : (box27686_26_gram2503_right.bind (run row27686Orientation.signs 4 0x54a1a17575a37541)) = box27686_26_gram2515_run0 := by decide +kernel

private theorem box27686_26_gram2515_run : box27686_26_gram2503_right.bind (run row27686Orientation.signs 4 0x54a1a17575a37541) = box27686_26_gram2515_run0 :=
  box27686_26_gram2515_run0_eq

private def box27686_26_gram2515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2515_run0 0 0 3 7 (90857651920362) false).map Grid.toRows)
private def box27686_26_gram2515_left : Option (Grid 12) := box27686_26_gram2515_leftRows.map Grid.ofRows
private theorem box27686_26_gram2515_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2515_run0 0 0 3 7 (90857651920362) false = box27686_26_gram2515_left := by decide +kernel

private def box27686_26_gram2515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2515_run0 0 0 3 7 (90857651920362) true).map Grid.toRows)
private def box27686_26_gram2515_right : Option (Grid 12) := box27686_26_gram2515_rightRows.map Grid.ofRows
private theorem box27686_26_gram2515_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2515_run0 0 0 3 7 (90857651920362) true = box27686_26_gram2515_right := by decide +kernel

private def box27686_26_gram2516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2515_left.bind (run row27686Orientation.signs 5 0x2130327070a2a0317031))).map Grid.toRows)
private def box27686_26_gram2516_run0 : Option (Grid 12) := box27686_26_gram2516_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2516_run0_eq : (box27686_26_gram2515_left.bind (run row27686Orientation.signs 5 0x2130327070a2a0317031)) = box27686_26_gram2516_run0 := by decide +kernel

private theorem box27686_26_gram2516_run : box27686_26_gram2515_left.bind (run row27686Orientation.signs 5 0x2130327070a2a0317031) = box27686_26_gram2516_run0 :=
  box27686_26_gram2516_run0_eq

private def box27686_26_gram2516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2516_run0 0 0 1 7 (-51817151773220) false).map Grid.toRows)
private def box27686_26_gram2516_left : Option (Grid 12) := box27686_26_gram2516_leftRows.map Grid.ofRows
private theorem box27686_26_gram2516_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2516_run0 0 0 1 7 (-51817151773220) false = box27686_26_gram2516_left := by decide +kernel

private def box27686_26_gram2516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2516_run0 0 0 1 7 (-51817151773220) true).map Grid.toRows)
private def box27686_26_gram2516_right : Option (Grid 12) := box27686_26_gram2516_rightRows.map Grid.ofRows
private theorem box27686_26_gram2516_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2516_run0 0 0 1 7 (-51817151773220) true = box27686_26_gram2516_right := by decide +kernel

private def box27686_26_gram2517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2516_left.bind (run row27686Orientation.signs 1 0x5073))).map Grid.toRows)
private def box27686_26_gram2517_run0 : Option (Grid 12) := box27686_26_gram2517_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2517_run0_eq : (box27686_26_gram2516_left.bind (run row27686Orientation.signs 1 0x5073)) = box27686_26_gram2517_run0 := by decide +kernel

private theorem box27686_26_gram2517_run : box27686_26_gram2516_left.bind (run row27686Orientation.signs 1 0x5073) = box27686_26_gram2517_run0 :=
  box27686_26_gram2517_run0_eq

private def box27686_26_gram2517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2517_run0 0 0 1 10 (178010798093743) false).map Grid.toRows)
private def box27686_26_gram2517_left : Option (Grid 12) := box27686_26_gram2517_leftRows.map Grid.ofRows
private theorem box27686_26_gram2517_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2517_run0 0 0 1 10 (178010798093743) false = box27686_26_gram2517_left := by decide +kernel

private def box27686_26_gram2517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2517_run0 0 0 1 10 (178010798093743) true).map Grid.toRows)
private def box27686_26_gram2517_right : Option (Grid 12) := box27686_26_gram2517_rightRows.map Grid.ofRows
private theorem box27686_26_gram2517_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2517_run0 0 0 1 10 (178010798093743) true = box27686_26_gram2517_right := by decide +kernel

private def box27686_26_gram2518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2517_left.bind (run row27686Orientation.signs 8 0x70a2a031a273a35132705371705175a1))).map Grid.toRows)
private def box27686_26_gram2518_run0 : Option (Grid 12) := box27686_26_gram2518_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2518_run0_eq : (box27686_26_gram2517_left.bind (run row27686Orientation.signs 8 0x70a2a031a273a35132705371705175a1)) = box27686_26_gram2518_run0 := by decide +kernel

private theorem box27686_26_gram2518_run : box27686_26_gram2517_left.bind (run row27686Orientation.signs 8 0x70a2a031a273a35132705371705175a1) = box27686_26_gram2518_run0 :=
  box27686_26_gram2518_run0_eq

private def box27686_26_gram2518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2518_run0 0 0 3 7 (79065890324188) false).map Grid.toRows)
private def box27686_26_gram2518_left : Option (Grid 12) := box27686_26_gram2518_leftRows.map Grid.ofRows
private theorem box27686_26_gram2518_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2518_run0 0 0 3 7 (79065890324188) false = box27686_26_gram2518_left := by decide +kernel

private def box27686_26_gram2518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2518_run0 0 0 3 7 (79065890324188) true).map Grid.toRows)
private def box27686_26_gram2518_right : Option (Grid 12) := box27686_26_gram2518_rightRows.map Grid.ofRows
private theorem box27686_26_gram2518_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2518_run0 0 0 3 7 (79065890324188) true = box27686_26_gram2518_right := by decide +kernel

private def box27686_26_gram2519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2518_left.bind (run row27686Orientation.signs 30 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270))).map Grid.toRows)
private def box27686_26_gram2519_run0 : Option (Grid 12) := box27686_26_gram2519_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2519_run0_eq : (box27686_26_gram2518_left.bind (run row27686Orientation.signs 30 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270)) = box27686_26_gram2519_run0 := by decide +kernel

private theorem box27686_26_gram2519_run : box27686_26_gram2518_left.bind (run row27686Orientation.signs 30 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270) = box27686_26_gram2519_run0 :=
  box27686_26_gram2519_run0_eq

def box27686_26_gram2519 : Tree 12 := .close 30 0x321032a721a7a273a3212130321032a721a7a273a3212130321021a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270
private theorem box27686_26_gram2519_checked : box27686_26_gram2519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2518_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2519_run (by decide +kernel)

private def box27686_26_gram2520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2518_right.bind (run row27686Orientation.signs 15 0x312032a721a7a273a3212130321032a721a7a273a351213032a753713270))).map Grid.toRows)
private def box27686_26_gram2520_run0 : Option (Grid 12) := box27686_26_gram2520_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2520_run0_eq : (box27686_26_gram2518_right.bind (run row27686Orientation.signs 15 0x312032a721a7a273a3212130321032a721a7a273a351213032a753713270)) = box27686_26_gram2520_run0 := by decide +kernel

private theorem box27686_26_gram2520_run : box27686_26_gram2518_right.bind (run row27686Orientation.signs 15 0x312032a721a7a273a3212130321032a721a7a273a351213032a753713270) = box27686_26_gram2520_run0 :=
  box27686_26_gram2520_run0_eq

def box27686_26_gram2520 : Tree 12 := .close 15 0x312032a721a7a273a3212130321032a721a7a273a351213032a753713270
private theorem box27686_26_gram2520_checked : box27686_26_gram2520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2518_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2520_run (by decide +kernel)

def box27686_26_gram2518 : Tree 12 := .split 8 0x70a2a031a273a35132705371705175a1 3 7 (79065890324188) box27686_26_gram2519 box27686_26_gram2520
private theorem box27686_26_gram2518_checked : box27686_26_gram2518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2517_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2518_run box27686_26_gram2518_left_eq box27686_26_gram2518_right_eq box27686_26_gram2519_checked box27686_26_gram2520_checked

private def box27686_26_gram2521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2517_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram2521_run0 : Option (Grid 12) := box27686_26_gram2521_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2521_run0_eq : (box27686_26_gram2517_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram2521_run0 := by decide +kernel

private theorem box27686_26_gram2521_run : box27686_26_gram2517_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram2521_run0 :=
  box27686_26_gram2521_run0_eq

def box27686_26_gram2521 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram2521_checked : box27686_26_gram2521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2517_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2521_run (by decide +kernel)

def box27686_26_gram2517 : Tree 12 := .split 1 0x5073 1 10 (178010798093743) box27686_26_gram2518 box27686_26_gram2521
private theorem box27686_26_gram2517_checked : box27686_26_gram2517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2516_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2517_run box27686_26_gram2517_left_eq box27686_26_gram2517_right_eq box27686_26_gram2518_checked box27686_26_gram2521_checked

private def box27686_26_gram2522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2516_right.bind (run row27686Orientation.signs 14 0x21a7a27373a1a37132712130321032a721a7a17571a3a27373a1a371))).map Grid.toRows)
private def box27686_26_gram2522_run0 : Option (Grid 12) := box27686_26_gram2522_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2522_run0_eq : (box27686_26_gram2516_right.bind (run row27686Orientation.signs 14 0x21a7a27373a1a37132712130321032a721a7a17571a3a27373a1a371)) = box27686_26_gram2522_run0 := by decide +kernel

private theorem box27686_26_gram2522_run : box27686_26_gram2516_right.bind (run row27686Orientation.signs 14 0x21a7a27373a1a37132712130321032a721a7a17571a3a27373a1a371) = box27686_26_gram2522_run0 :=
  box27686_26_gram2522_run0_eq

def box27686_26_gram2522 : Tree 12 := .close 14 0x21a7a27373a1a37132712130321032a721a7a17571a3a27373a1a371
private theorem box27686_26_gram2522_checked : box27686_26_gram2522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2516_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2522_run (by decide +kernel)

def box27686_26_gram2516 : Tree 12 := .split 5 0x2130327070a2a0317031 1 7 (-51817151773220) box27686_26_gram2517 box27686_26_gram2522
private theorem box27686_26_gram2516_checked : box27686_26_gram2516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2515_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2516_run box27686_26_gram2516_left_eq box27686_26_gram2516_right_eq box27686_26_gram2517_checked box27686_26_gram2522_checked

private def box27686_26_gram2523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2515_right.bind (run row27686Orientation.signs 32 0xa072a032a351a25170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a2732130321032a7a273507370a2a351a0515341213043a732a7a273))).map Grid.toRows)
private def box27686_26_gram2523_run0 : Option (Grid 12) := box27686_26_gram2523_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2523_run0_eq : (box27686_26_gram2515_right.bind (run row27686Orientation.signs 32 0xa072a032a351a25170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a2732130321032a7a273507370a2a351a0515341213043a732a7a273)) = box27686_26_gram2523_run0 := by decide +kernel

private def box27686_26_gram2523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2523_run0.bind (run row27686Orientation.signs 32 0xa072a032a351a25170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a3515321))).map Grid.toRows)
private def box27686_26_gram2523_run32 : Option (Grid 12) := box27686_26_gram2523_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2523_run32_eq : (box27686_26_gram2523_run0.bind (run row27686Orientation.signs 32 0xa072a032a351a25170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a3515321)) = box27686_26_gram2523_run32 := by decide +kernel

private def box27686_26_gram2523_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2523_run32.bind (run row27686Orientation.signs 8 0xa072a032a351a2517051523150315321))).map Grid.toRows)
private def box27686_26_gram2523_run64 : Option (Grid 12) := box27686_26_gram2523_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2523_run64_eq : (box27686_26_gram2523_run32.bind (run row27686Orientation.signs 8 0xa072a032a351a2517051523150315321)) = box27686_26_gram2523_run64 := by decide +kernel

private theorem box27686_26_gram2523_run : box27686_26_gram2515_right.bind (run row27686Orientation.signs 72 0xa072a032a351a25170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a2732130321032a7a273507370a2a351a0515341213043a732a7a273) = box27686_26_gram2523_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xa072a032a351a25170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a2732130321032a7a273507370a2a351a0515341213043a732a7a273 box27686_26_gram2523_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xa072a032a351a25170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a3515321 box27686_26_gram2523_run32_eq (box27686_26_gram2523_run64_eq))

def box27686_26_gram2523 : Tree 12 := .close 72 0xa072a032a351a25170515231503153212130321032a721a771a5a17575a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a2732130321032a7a273507370a2a351a0515341213043a732a7a273
private theorem box27686_26_gram2523_checked : box27686_26_gram2523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2515_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2523_run (by decide +kernel)

def box27686_26_gram2515 : Tree 12 := .split 4 0x54a1a17575a37541 3 7 (90857651920362) box27686_26_gram2516 box27686_26_gram2523
private theorem box27686_26_gram2515_checked : box27686_26_gram2515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2503_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2515_run box27686_26_gram2515_left_eq box27686_26_gram2515_right_eq box27686_26_gram2516_checked box27686_26_gram2523_checked

def box27686_26_gram2503 : Tree 12 := .split 9 0x321021303210213032a7a27354a1a471a351 1 7 (-72738464648438) box27686_26_gram2504 box27686_26_gram2515
theorem box27686_26_gram2503_checked : box27686_26_gram2503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2257_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2503_run box27686_26_gram2503_left_eq box27686_26_gram2503_right_eq box27686_26_gram2504_checked box27686_26_gram2515_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

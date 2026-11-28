module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2377_right.bind (run row27686Orientation.signs 12 0x32102130321021303210213032a7a27354a182a1a471a351))).map Grid.toRows)
private def box27686_27_gram2643_run0 : Option (Grid 12) := box27686_27_gram2643_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2643_run0_eq : (box27686_27_gram2377_right.bind (run row27686Orientation.signs 12 0x32102130321021303210213032a7a27354a182a1a471a351)) = box27686_27_gram2643_run0 := by decide +kernel

private theorem box27686_27_gram2643_run : box27686_27_gram2377_right.bind (run row27686Orientation.signs 12 0x32102130321021303210213032a7a27354a182a1a471a351) = box27686_27_gram2643_run0 :=
  box27686_27_gram2643_run0_eq

private def box27686_27_gram2643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2643_run0 0 0 1 7 (-72975927561993) false).map Grid.toRows)
private def box27686_27_gram2643_left : Option (Grid 12) := box27686_27_gram2643_leftRows.map Grid.ofRows
private theorem box27686_27_gram2643_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2643_run0 0 0 1 7 (-72975927561993) false = box27686_27_gram2643_left := by decide +kernel

private def box27686_27_gram2643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2643_run0 0 0 1 7 (-72975927561993) true).map Grid.toRows)
private def box27686_27_gram2643_right : Option (Grid 12) := box27686_27_gram2643_rightRows.map Grid.ofRows
private theorem box27686_27_gram2643_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2643_run0 0 0 1 7 (-72975927561993) true = box27686_27_gram2643_right := by decide +kernel

private def box27686_27_gram2644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2643_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_27_gram2644_run0 : Option (Grid 12) := box27686_27_gram2644_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2644_run0_eq : (box27686_27_gram2643_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_27_gram2644_run0 := by decide +kernel

private theorem box27686_27_gram2644_run : box27686_27_gram2643_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_27_gram2644_run0 :=
  box27686_27_gram2644_run0_eq

private def box27686_27_gram2644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2644_run0 0 0 3 7 (91191764884487) false).map Grid.toRows)
private def box27686_27_gram2644_left : Option (Grid 12) := box27686_27_gram2644_leftRows.map Grid.ofRows
private theorem box27686_27_gram2644_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2644_run0 0 0 3 7 (91191764884487) false = box27686_27_gram2644_left := by decide +kernel

private def box27686_27_gram2644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2644_run0 0 0 3 7 (91191764884487) true).map Grid.toRows)
private def box27686_27_gram2644_right : Option (Grid 12) := box27686_27_gram2644_rightRows.map Grid.ofRows
private theorem box27686_27_gram2644_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2644_run0 0 0 3 7 (91191764884487) true = box27686_27_gram2644_right := by decide +kernel

private theorem box27686_27_gram2645_run : box27686_27_gram2644_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2644_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2644_left

private def box27686_27_gram2645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2644_left 0 0 1 10 (186368748198401) false).map Grid.toRows)
private def box27686_27_gram2645_left : Option (Grid 12) := box27686_27_gram2645_leftRows.map Grid.ofRows
private theorem box27686_27_gram2645_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2644_left 0 0 1 10 (186368748198401) false = box27686_27_gram2645_left := by decide +kernel

private def box27686_27_gram2645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2644_left 0 0 1 10 (186368748198401) true).map Grid.toRows)
private def box27686_27_gram2645_right : Option (Grid 12) := box27686_27_gram2645_rightRows.map Grid.ofRows
private theorem box27686_27_gram2645_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2644_left 0 0 1 10 (186368748198401) true = box27686_27_gram2645_right := by decide +kernel

private def box27686_27_gram2646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2645_left.bind (run row27686Orientation.signs 30 0x75a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a3))).map Grid.toRows)
private def box27686_27_gram2646_run0 : Option (Grid 12) := box27686_27_gram2646_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2646_run0_eq : (box27686_27_gram2645_left.bind (run row27686Orientation.signs 30 0x75a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a3)) = box27686_27_gram2646_run0 := by decide +kernel

private theorem box27686_27_gram2646_run : box27686_27_gram2645_left.bind (run row27686Orientation.signs 30 0x75a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a3) = box27686_27_gram2646_run0 :=
  box27686_27_gram2646_run0_eq

private def box27686_27_gram2646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2646_run0 0 0 1 7 (-95348848973888) false).map Grid.toRows)
private def box27686_27_gram2646_left : Option (Grid 12) := box27686_27_gram2646_leftRows.map Grid.ofRows
private theorem box27686_27_gram2646_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2646_run0 0 0 1 7 (-95348848973888) false = box27686_27_gram2646_left := by decide +kernel

private def box27686_27_gram2646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2646_run0 0 0 1 7 (-95348848973888) true).map Grid.toRows)
private def box27686_27_gram2646_right : Option (Grid 12) := box27686_27_gram2646_rightRows.map Grid.ofRows
private theorem box27686_27_gram2646_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2646_run0 0 0 1 7 (-95348848973888) true = box27686_27_gram2646_right := by decide +kernel

private def box27686_27_gram2647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2646_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_27_gram2647_run0 : Option (Grid 12) := box27686_27_gram2647_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2647_run0_eq : (box27686_27_gram2646_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_27_gram2647_run0 := by decide +kernel

private theorem box27686_27_gram2647_run : box27686_27_gram2646_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_27_gram2647_run0 :=
  box27686_27_gram2647_run0_eq

def box27686_27_gram2647 : Tree 12 := .close 1 0x7531
private theorem box27686_27_gram2647_checked : box27686_27_gram2647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2646_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2647_run (by decide +kernel)

private def box27686_27_gram2648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2646_right.bind (run row27686Orientation.signs 32 0x75a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a35175a35371a35175a35371a35175a35371a35175a3507353717051))).map Grid.toRows)
private def box27686_27_gram2648_run0 : Option (Grid 12) := box27686_27_gram2648_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2648_run0_eq : (box27686_27_gram2646_right.bind (run row27686Orientation.signs 32 0x75a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a35175a35371a35175a35371a35175a35371a35175a3507353717051)) = box27686_27_gram2648_run0 := by decide +kernel

private def box27686_27_gram2648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2648_run0.bind (run row27686Orientation.signs 12 0x75a35371a351735175a35371a351735175a35371a3517351))).map Grid.toRows)
private def box27686_27_gram2648_run32 : Option (Grid 12) := box27686_27_gram2648_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2648_run32_eq : (box27686_27_gram2648_run0.bind (run row27686Orientation.signs 12 0x75a35371a351735175a35371a351735175a35371a3517351)) = box27686_27_gram2648_run32 := by decide +kernel

private theorem box27686_27_gram2648_run : box27686_27_gram2646_right.bind (run row27686Orientation.signs 44 0x75a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a35175a35371a35175a35371a35175a35371a35175a3507353717051) = box27686_27_gram2648_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x75a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a35175a35371a35175a35371a35175a35371a35175a3507353717051 box27686_27_gram2648_run0_eq (box27686_27_gram2648_run32_eq)

private def box27686_27_gram2648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2648_run32 0 0 1 10 (175073129379815) false).map Grid.toRows)
private def box27686_27_gram2648_left : Option (Grid 12) := box27686_27_gram2648_leftRows.map Grid.ofRows
private theorem box27686_27_gram2648_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2648_run32 0 0 1 10 (175073129379815) false = box27686_27_gram2648_left := by decide +kernel

private def box27686_27_gram2648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2648_run32 0 0 1 10 (175073129379815) true).map Grid.toRows)
private def box27686_27_gram2648_right : Option (Grid 12) := box27686_27_gram2648_rightRows.map Grid.ofRows
private theorem box27686_27_gram2648_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2648_run32 0 0 1 10 (175073129379815) true = box27686_27_gram2648_right := by decide +kernel

private def box27686_27_gram2649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2648_left.bind (run row27686Orientation.signs 32 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a0314031a62132a0a940213043a732a761a575a390a3a2735371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a62132a0a94032a761a575a3a2735371a451a35173515431a0314031a62132a0213043a732a761a575a3a2735371a3517351435132a032a775a3a27354715371a351735132a075a35371a351735175a3a273637280a1a4715371a3517351a051))).map Grid.toRows)
private def box27686_27_gram2649_run0 : Option (Grid 12) := box27686_27_gram2649_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2649_run0_eq : (box27686_27_gram2648_left.bind (run row27686Orientation.signs 32 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a0314031a62132a0a940213043a732a761a575a390a3a2735371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a62132a0a94032a761a575a3a2735371a451a35173515431a0314031a62132a0213043a732a761a575a3a2735371a3517351435132a032a775a3a27354715371a351735132a075a35371a351735175a3a273637280a1a4715371a3517351a051)) = box27686_27_gram2649_run0 := by decide +kernel

private def box27686_27_gram2649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2649_run0.bind (run row27686Orientation.signs 32 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a0314031a62132a0a940213043a732a761a575a390a3a2735371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a62132a0a94032a761a575a3a2735371a451a35173515431a0314031a62132a0))).map Grid.toRows)
private def box27686_27_gram2649_run32 : Option (Grid 12) := box27686_27_gram2649_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2649_run32_eq : (box27686_27_gram2649_run0.bind (run row27686Orientation.signs 32 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a0314031a62132a0a940213043a732a761a575a390a3a2735371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a62132a0a94032a761a575a3a2735371a451a35173515431a0314031a62132a0)) = box27686_27_gram2649_run32 := by decide +kernel

private def box27686_27_gram2649_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2649_run32.bind (run row27686Orientation.signs 32 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a0314031a62132a0a940213043a732a761a575a390a3a2735371))).map Grid.toRows)
private def box27686_27_gram2649_run64 : Option (Grid 12) := box27686_27_gram2649_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2649_run64_eq : (box27686_27_gram2649_run32.bind (run row27686Orientation.signs 32 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a0314031a62132a0a940213043a732a761a575a390a3a2735371)) = box27686_27_gram2649_run64 := by decide +kernel

private def box27686_27_gram2649_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2649_run64.bind (run row27686Orientation.signs 32 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3))).map Grid.toRows)
private def box27686_27_gram2649_run96 : Option (Grid 12) := box27686_27_gram2649_run96Rows.map Grid.ofRows
private theorem box27686_27_gram2649_run96_eq : (box27686_27_gram2649_run64.bind (run row27686Orientation.signs 32 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3)) = box27686_27_gram2649_run96 := by decide +kernel

private def box27686_27_gram2649_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2649_run96.bind (run row27686Orientation.signs 32 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a3517351))).map Grid.toRows)
private def box27686_27_gram2649_run128 : Option (Grid 12) := box27686_27_gram2649_run128Rows.map Grid.ofRows
private theorem box27686_27_gram2649_run128_eq : (box27686_27_gram2649_run96.bind (run row27686Orientation.signs 32 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a3517351)) = box27686_27_gram2649_run128 := by decide +kernel

private def box27686_27_gram2649_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2649_run128.bind (run row27686Orientation.signs 5 0x43a732a761a587a375a3))).map Grid.toRows)
private def box27686_27_gram2649_run160 : Option (Grid 12) := box27686_27_gram2649_run160Rows.map Grid.ofRows
private theorem box27686_27_gram2649_run160_eq : (box27686_27_gram2649_run128.bind (run row27686Orientation.signs 5 0x43a732a761a587a375a3)) = box27686_27_gram2649_run160 := by decide +kernel

private theorem box27686_27_gram2649_run : box27686_27_gram2648_left.bind (run row27686Orientation.signs 165 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a0314031a62132a0a940213043a732a761a575a390a3a2735371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a62132a0a94032a761a575a3a2735371a451a35173515431a0314031a62132a0213043a732a761a575a3a2735371a3517351435132a032a775a3a27354715371a351735132a075a35371a351735175a3a273637280a1a4715371a3517351a051) = box27686_27_gram2649_run160 :=
  run_from_eq row27686Orientation.signs 32 133 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a0314031a62132a0a940213043a732a761a575a390a3a2735371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a62132a0a94032a761a575a3a2735371a451a35173515431a0314031a62132a0213043a732a761a575a3a2735371a3517351435132a032a775a3a27354715371a351735132a075a35371a351735175a3a273637280a1a4715371a3517351a051 box27686_27_gram2649_run0_eq (run_from_eq row27686Orientation.signs 32 101 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a0314031a62132a0a940213043a732a761a575a390a3a2735371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a62132a0a94032a761a575a3a2735371a451a35173515431a0314031a62132a0 box27686_27_gram2649_run32_eq (run_from_eq row27686Orientation.signs 32 69 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a0314031a62132a0a940213043a732a761a575a390a3a2735371 box27686_27_gram2649_run64_eq (run_from_eq row27686Orientation.signs 32 37 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3 box27686_27_gram2649_run96_eq (run_from_eq row27686Orientation.signs 32 5 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a3517351 box27686_27_gram2649_run128_eq (box27686_27_gram2649_run160_eq)))))

private def box27686_27_gram2649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2649_run160 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram2649_left : Option (Grid 12) := box27686_27_gram2649_leftRows.map Grid.ofRows
private theorem box27686_27_gram2649_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2649_run160 0 0 1 7 (-84162388267941) false = box27686_27_gram2649_left := by decide +kernel

private def box27686_27_gram2649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2649_run160 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram2649_right : Option (Grid 12) := box27686_27_gram2649_rightRows.map Grid.ofRows
private theorem box27686_27_gram2649_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2649_run160 0 0 1 7 (-84162388267941) true = box27686_27_gram2649_right := by decide +kernel

private def box27686_27_gram2650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2649_left.bind (run row27686Orientation.signs 4 0x75a3537173517531))).map Grid.toRows)
private def box27686_27_gram2650_run0 : Option (Grid 12) := box27686_27_gram2650_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2650_run0_eq : (box27686_27_gram2649_left.bind (run row27686Orientation.signs 4 0x75a3537173517531)) = box27686_27_gram2650_run0 := by decide +kernel

private theorem box27686_27_gram2650_run : box27686_27_gram2649_left.bind (run row27686Orientation.signs 4 0x75a3537173517531) = box27686_27_gram2650_run0 :=
  box27686_27_gram2650_run0_eq

def box27686_27_gram2650 : Tree 12 := .close 4 0x75a3537173517531
private theorem box27686_27_gram2650_checked : box27686_27_gram2650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2649_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2650_run (by decide +kernel)

private def box27686_27_gram2651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2649_right.bind (run row27686Orientation.signs 32 0xa283a2738261a351735132a0213086b996b832a798b661a596a375a381a3a273a6715371a3517351a0515031a62186217621632132a0a9409840213086b932a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a3517351a051543150314031a62186217621632132a0a9409840213086b943a732a798b661a5637587a396a375a381a390a380a3a2738273a671a47184715371a3517351a0314031a62186217621632132a0a94098402130))).map Grid.toRows)
private def box27686_27_gram2651_run0 : Option (Grid 12) := box27686_27_gram2651_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2651_run0_eq : (box27686_27_gram2649_right.bind (run row27686Orientation.signs 32 0xa283a2738261a351735132a0213086b996b832a798b661a596a375a381a3a273a6715371a3517351a0515031a62186217621632132a0a9409840213086b932a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a3517351a051543150314031a62186217621632132a0a9409840213086b943a732a798b661a5637587a396a375a381a390a380a3a2738273a671a47184715371a3517351a0314031a62186217621632132a0a94098402130)) = box27686_27_gram2651_run0 := by decide +kernel

private def box27686_27_gram2651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2651_run0.bind (run row27686Orientation.signs 32 0xa283a2738261a351735132a0213086b996b832a798b661a596a375a381a3a273a6715371a3517351a0515031a62186217621632132a0a9409840213086b932a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a3517351a051543150314031a62186217621632132a0a940))).map Grid.toRows)
private def box27686_27_gram2651_run32 : Option (Grid 12) := box27686_27_gram2651_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2651_run32_eq : (box27686_27_gram2651_run0.bind (run row27686Orientation.signs 32 0xa283a2738261a351735132a0213086b996b832a798b661a596a375a381a3a273a6715371a3517351a0515031a62186217621632132a0a9409840213086b932a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a3517351a051543150314031a62186217621632132a0a940)) = box27686_27_gram2651_run32 := by decide +kernel

private def box27686_27_gram2651_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2651_run32.bind (run row27686Orientation.signs 26 0xa283a2738261a351735132a0213086b996b832a798b661a596a375a381a3a273a6715371a3517351a0515031a621862176216321))).map Grid.toRows)
private def box27686_27_gram2651_run64 : Option (Grid 12) := box27686_27_gram2651_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2651_run64_eq : (box27686_27_gram2651_run32.bind (run row27686Orientation.signs 26 0xa283a2738261a351735132a0213086b996b832a798b661a596a375a381a3a273a6715371a3517351a0515031a621862176216321)) = box27686_27_gram2651_run64 := by decide +kernel

private theorem box27686_27_gram2651_run : box27686_27_gram2649_right.bind (run row27686Orientation.signs 90 0xa283a2738261a351735132a0213086b996b832a798b661a596a375a381a3a273a6715371a3517351a0515031a62186217621632132a0a9409840213086b932a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a3517351a051543150314031a62186217621632132a0a9409840213086b943a732a798b661a5637587a396a375a381a390a380a3a2738273a671a47184715371a3517351a0314031a62186217621632132a0a94098402130) = box27686_27_gram2651_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0xa283a2738261a351735132a0213086b996b832a798b661a596a375a381a3a273a6715371a3517351a0515031a62186217621632132a0a9409840213086b932a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a3517351a051543150314031a62186217621632132a0a9409840213086b943a732a798b661a5637587a396a375a381a390a380a3a2738273a671a47184715371a3517351a0314031a62186217621632132a0a94098402130 box27686_27_gram2651_run0_eq (run_from_eq row27686Orientation.signs 32 26 0xa283a2738261a351735132a0213086b996b832a798b661a596a375a381a3a273a6715371a3517351a0515031a62186217621632132a0a9409840213086b932a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a3517351a051543150314031a62186217621632132a0a940 box27686_27_gram2651_run32_eq (box27686_27_gram2651_run64_eq))

def box27686_27_gram2651 : Tree 12 := .close 90 0xa283a2738261a351735132a0213086b996b832a798b661a596a375a381a3a273a6715371a3517351a0515031a62186217621632132a0a9409840213086b932a798b661a5637596a375a381a390a380a3a2738273a67184715371a451a3517351a051543150314031a62186217621632132a0a9409840213086b943a732a798b661a5637587a396a375a381a390a380a3a2738273a671a47184715371a3517351a0314031a62186217621632132a0a94098402130
private theorem box27686_27_gram2651_checked : box27686_27_gram2651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2649_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2651_run (by decide +kernel)

def box27686_27_gram2649 : Tree 12 := .split 165 0x43a732a761a587a375a381a390a380a3a273827384715371a451a351735143515431a0314031a62132a0a940213084a743a732a761a587a375a381a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a451a351735143515431a0314031a62132a0a940213043a732a761a575a390a3a27354715371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a0314031a62132a0a940213043a732a761a575a390a3a2735371a35173514351a62132a0a940213032a761a575a390a3a27354715371a3517351a62132a0a94032a761a575a3a2735371a451a35173515431a0314031a62132a0213043a732a761a575a3a2735371a3517351435132a032a775a3a27354715371a351735132a075a35371a351735175a3a273637280a1a4715371a3517351a051 1 7 (-84162388267941) box27686_27_gram2650 box27686_27_gram2651
private theorem box27686_27_gram2649_checked : box27686_27_gram2649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2648_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2649_run box27686_27_gram2649_left_eq box27686_27_gram2649_right_eq box27686_27_gram2650_checked box27686_27_gram2651_checked

private def box27686_27_gram2652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2648_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_27_gram2652_run0 : Option (Grid 12) := box27686_27_gram2652_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2652_run0_eq : (box27686_27_gram2648_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_27_gram2652_run0 := by decide +kernel

private theorem box27686_27_gram2652_run : box27686_27_gram2648_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_27_gram2652_run0 :=
  box27686_27_gram2652_run0_eq

def box27686_27_gram2652 : Tree 12 := .close 1 0xa031
private theorem box27686_27_gram2652_checked : box27686_27_gram2652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2648_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2652_run (by decide +kernel)

def box27686_27_gram2648 : Tree 12 := .split 44 0x75a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a351735175a35371a35175a35371a35175a35371a35175a35371a35175a3507353717051 1 10 (175073129379815) box27686_27_gram2649 box27686_27_gram2652
private theorem box27686_27_gram2648_checked : box27686_27_gram2648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2646_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2648_run box27686_27_gram2648_left_eq box27686_27_gram2648_right_eq box27686_27_gram2649_checked box27686_27_gram2652_checked

def box27686_27_gram2646 : Tree 12 := .split 30 0x75a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a35371a35175a3537175a3 1 7 (-95348848973888) box27686_27_gram2647 box27686_27_gram2648
private theorem box27686_27_gram2646_checked : box27686_27_gram2646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2645_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2646_run box27686_27_gram2646_left_eq box27686_27_gram2646_right_eq box27686_27_gram2647_checked box27686_27_gram2648_checked

private def box27686_27_gram2653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2645_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_27_gram2653_run0 : Option (Grid 12) := box27686_27_gram2653_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2653_run0_eq : (box27686_27_gram2645_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_27_gram2653_run0 := by decide +kernel

private theorem box27686_27_gram2653_run : box27686_27_gram2645_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_27_gram2653_run0 :=
  box27686_27_gram2653_run0_eq

def box27686_27_gram2653 : Tree 12 := .close 1 0xa031
private theorem box27686_27_gram2653_checked : box27686_27_gram2653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2645_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2653_run (by decide +kernel)

def box27686_27_gram2645 : Tree 12 := .split 0 0x0 1 10 (186368748198401) box27686_27_gram2646 box27686_27_gram2653
private theorem box27686_27_gram2645_checked : box27686_27_gram2645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2644_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2645_run box27686_27_gram2645_left_eq box27686_27_gram2645_right_eq box27686_27_gram2646_checked box27686_27_gram2653_checked

private def box27686_27_gram2654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2644_right.bind (run row27686Orientation.signs 3 0xa17575a37531))).map Grid.toRows)
private def box27686_27_gram2654_run0 : Option (Grid 12) := box27686_27_gram2654_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2654_run0_eq : (box27686_27_gram2644_right.bind (run row27686Orientation.signs 3 0xa17575a37531)) = box27686_27_gram2654_run0 := by decide +kernel

private theorem box27686_27_gram2654_run : box27686_27_gram2644_right.bind (run row27686Orientation.signs 3 0xa17575a37531) = box27686_27_gram2654_run0 :=
  box27686_27_gram2654_run0_eq

def box27686_27_gram2654 : Tree 12 := .close 3 0xa17575a37531
private theorem box27686_27_gram2654_checked : box27686_27_gram2654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2644_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2654_run (by decide +kernel)

def box27686_27_gram2644 : Tree 12 := .split 1 0x75a1 3 7 (91191764884487) box27686_27_gram2645 box27686_27_gram2654
private theorem box27686_27_gram2644_checked : box27686_27_gram2644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2643_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2644_run box27686_27_gram2644_left_eq box27686_27_gram2644_right_eq box27686_27_gram2645_checked box27686_27_gram2654_checked

private def box27686_27_gram2655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2643_right.bind (run row27686Orientation.signs 4 0x54a1a17575a37541))).map Grid.toRows)
private def box27686_27_gram2655_run0 : Option (Grid 12) := box27686_27_gram2655_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2655_run0_eq : (box27686_27_gram2643_right.bind (run row27686Orientation.signs 4 0x54a1a17575a37541)) = box27686_27_gram2655_run0 := by decide +kernel

private theorem box27686_27_gram2655_run : box27686_27_gram2643_right.bind (run row27686Orientation.signs 4 0x54a1a17575a37541) = box27686_27_gram2655_run0 :=
  box27686_27_gram2655_run0_eq

private def box27686_27_gram2655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2655_run0 0 0 3 7 (91191764884487) false).map Grid.toRows)
private def box27686_27_gram2655_left : Option (Grid 12) := box27686_27_gram2655_leftRows.map Grid.ofRows
private theorem box27686_27_gram2655_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2655_run0 0 0 3 7 (91191764884487) false = box27686_27_gram2655_left := by decide +kernel

private def box27686_27_gram2655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2655_run0 0 0 3 7 (91191764884487) true).map Grid.toRows)
private def box27686_27_gram2655_right : Option (Grid 12) := box27686_27_gram2655_rightRows.map Grid.ofRows
private theorem box27686_27_gram2655_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2655_run0 0 0 3 7 (91191764884487) true = box27686_27_gram2655_right := by decide +kernel

private def box27686_27_gram2656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2655_left.bind (run row27686Orientation.signs 14 0x2130327032a771a370a2a3515341a031703143a7a17575a371a3a273))).map Grid.toRows)
private def box27686_27_gram2656_run0 : Option (Grid 12) := box27686_27_gram2656_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2656_run0_eq : (box27686_27_gram2655_left.bind (run row27686Orientation.signs 14 0x2130327032a771a370a2a3515341a031703143a7a17575a371a3a273)) = box27686_27_gram2656_run0 := by decide +kernel

private theorem box27686_27_gram2656_run : box27686_27_gram2655_left.bind (run row27686Orientation.signs 14 0x2130327032a771a370a2a3515341a031703143a7a17575a371a3a273) = box27686_27_gram2656_run0 :=
  box27686_27_gram2656_run0_eq

private def box27686_27_gram2656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2656_run0 0 0 1 7 (-53650641613179) false).map Grid.toRows)
private def box27686_27_gram2656_left : Option (Grid 12) := box27686_27_gram2656_leftRows.map Grid.ofRows
private theorem box27686_27_gram2656_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2656_run0 0 0 1 7 (-53650641613179) false = box27686_27_gram2656_left := by decide +kernel

private def box27686_27_gram2656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2656_run0 0 0 1 7 (-53650641613179) true).map Grid.toRows)
private def box27686_27_gram2656_right : Option (Grid 12) := box27686_27_gram2656_rightRows.map Grid.ofRows
private theorem box27686_27_gram2656_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2656_run0 0 0 1 7 (-53650641613179) true = box27686_27_gram2656_right := by decide +kernel

private def box27686_27_gram2657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2656_left.bind (run row27686Orientation.signs 1 0x5073))).map Grid.toRows)
private def box27686_27_gram2657_run0 : Option (Grid 12) := box27686_27_gram2657_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2657_run0_eq : (box27686_27_gram2656_left.bind (run row27686Orientation.signs 1 0x5073)) = box27686_27_gram2657_run0 := by decide +kernel

private theorem box27686_27_gram2657_run : box27686_27_gram2656_left.bind (run row27686Orientation.signs 1 0x5073) = box27686_27_gram2657_run0 :=
  box27686_27_gram2657_run0_eq

private def box27686_27_gram2657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2657_run0 0 0 1 10 (178168506491284) false).map Grid.toRows)
private def box27686_27_gram2657_left : Option (Grid 12) := box27686_27_gram2657_leftRows.map Grid.ofRows
private theorem box27686_27_gram2657_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2657_run0 0 0 1 10 (178168506491284) false = box27686_27_gram2657_left := by decide +kernel

private def box27686_27_gram2657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2657_run0 0 0 1 10 (178168506491284) true).map Grid.toRows)
private def box27686_27_gram2657_right : Option (Grid 12) := box27686_27_gram2657_rightRows.map Grid.ofRows
private theorem box27686_27_gram2657_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2657_run0 0 0 1 10 (178168506491284) true = box27686_27_gram2657_right := by decide +kernel

private def box27686_27_gram2658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2657_left.bind (run row27686Orientation.signs 4 0x70a27051a03175a1))).map Grid.toRows)
private def box27686_27_gram2658_run0 : Option (Grid 12) := box27686_27_gram2658_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2658_run0_eq : (box27686_27_gram2657_left.bind (run row27686Orientation.signs 4 0x70a27051a03175a1)) = box27686_27_gram2658_run0 := by decide +kernel

private theorem box27686_27_gram2658_run : box27686_27_gram2657_left.bind (run row27686Orientation.signs 4 0x70a27051a03175a1) = box27686_27_gram2658_run0 :=
  box27686_27_gram2658_run0_eq

private def box27686_27_gram2658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2658_run0 0 0 3 7 (79414942789378) false).map Grid.toRows)
private def box27686_27_gram2658_left : Option (Grid 12) := box27686_27_gram2658_leftRows.map Grid.ofRows
private theorem box27686_27_gram2658_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2658_run0 0 0 3 7 (79414942789378) false = box27686_27_gram2658_left := by decide +kernel

private def box27686_27_gram2658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2658_run0 0 0 3 7 (79414942789378) true).map Grid.toRows)
private def box27686_27_gram2658_right : Option (Grid 12) := box27686_27_gram2658_rightRows.map Grid.ofRows
private theorem box27686_27_gram2658_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2658_run0 0 0 3 7 (79414942789378) true = box27686_27_gram2658_right := by decide +kernel

private def box27686_27_gram2659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2658_left.bind (run row27686Orientation.signs 25 0x312032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270))).map Grid.toRows)
private def box27686_27_gram2659_run0 : Option (Grid 12) := box27686_27_gram2659_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2659_run0_eq : (box27686_27_gram2658_left.bind (run row27686Orientation.signs 25 0x312032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270)) = box27686_27_gram2659_run0 := by decide +kernel

private theorem box27686_27_gram2659_run : box27686_27_gram2658_left.bind (run row27686Orientation.signs 25 0x312032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270) = box27686_27_gram2659_run0 :=
  box27686_27_gram2659_run0_eq

def box27686_27_gram2659 : Tree 12 := .close 25 0x312032a721a7a273a3212130321032a721a7a273a3212130321021a7a2732130321021a7a2733270213032a7a37170313270
private theorem box27686_27_gram2659_checked : box27686_27_gram2659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2658_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2659_run (by decide +kernel)

private def box27686_27_gram2660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2658_right.bind (run row27686Orientation.signs 16 0x321032a721a7a273a3212130321032a721a7a273a351213032a7a37153713270))).map Grid.toRows)
private def box27686_27_gram2660_run0 : Option (Grid 12) := box27686_27_gram2660_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2660_run0_eq : (box27686_27_gram2658_right.bind (run row27686Orientation.signs 16 0x321032a721a7a273a3212130321032a721a7a273a351213032a7a37153713270)) = box27686_27_gram2660_run0 := by decide +kernel

private theorem box27686_27_gram2660_run : box27686_27_gram2658_right.bind (run row27686Orientation.signs 16 0x321032a721a7a273a3212130321032a721a7a273a351213032a7a37153713270) = box27686_27_gram2660_run0 :=
  box27686_27_gram2660_run0_eq

def box27686_27_gram2660 : Tree 12 := .close 16 0x321032a721a7a273a3212130321032a721a7a273a351213032a7a37153713270
private theorem box27686_27_gram2660_checked : box27686_27_gram2660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2658_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2660_run (by decide +kernel)

def box27686_27_gram2658 : Tree 12 := .split 4 0x70a27051a03175a1 3 7 (79414942789378) box27686_27_gram2659 box27686_27_gram2660
private theorem box27686_27_gram2658_checked : box27686_27_gram2658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2657_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2658_run box27686_27_gram2658_left_eq box27686_27_gram2658_right_eq box27686_27_gram2659_checked box27686_27_gram2660_checked

private def box27686_27_gram2661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2657_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_27_gram2661_run0 : Option (Grid 12) := box27686_27_gram2661_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2661_run0_eq : (box27686_27_gram2657_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_27_gram2661_run0 := by decide +kernel

private theorem box27686_27_gram2661_run : box27686_27_gram2657_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_27_gram2661_run0 :=
  box27686_27_gram2661_run0_eq

def box27686_27_gram2661 : Tree 12 := .close 1 0xa031
private theorem box27686_27_gram2661_checked : box27686_27_gram2661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2657_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2661_run (by decide +kernel)

def box27686_27_gram2657 : Tree 12 := .split 1 0x5073 1 10 (178168506491284) box27686_27_gram2658 box27686_27_gram2661
private theorem box27686_27_gram2657_checked : box27686_27_gram2657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2656_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2657_run box27686_27_gram2657_left_eq box27686_27_gram2657_right_eq box27686_27_gram2658_checked box27686_27_gram2661_checked

private def box27686_27_gram2662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2656_right.bind (run row27686Orientation.signs 24 0xa083a37273a180a13271a2414231a031a3212130321043a742a732a721a7a17575a3a2738073a07273a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2662_run0 : Option (Grid 12) := box27686_27_gram2662_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2662_run0_eq : (box27686_27_gram2656_right.bind (run row27686Orientation.signs 24 0xa083a37273a180a13271a2414231a031a3212130321043a742a732a721a7a17575a3a2738073a07273a1a471a3717031)) = box27686_27_gram2662_run0 := by decide +kernel

private theorem box27686_27_gram2662_run : box27686_27_gram2656_right.bind (run row27686Orientation.signs 24 0xa083a37273a180a13271a2414231a031a3212130321043a742a732a721a7a17575a3a2738073a07273a1a471a3717031) = box27686_27_gram2662_run0 :=
  box27686_27_gram2662_run0_eq

def box27686_27_gram2662 : Tree 12 := .close 24 0xa083a37273a180a13271a2414231a031a3212130321043a742a732a721a7a17575a3a2738073a07273a1a471a3717031
private theorem box27686_27_gram2662_checked : box27686_27_gram2662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2656_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2662_run (by decide +kernel)

def box27686_27_gram2656 : Tree 12 := .split 14 0x2130327032a771a370a2a3515341a031703143a7a17575a371a3a273 1 7 (-53650641613179) box27686_27_gram2657 box27686_27_gram2662
private theorem box27686_27_gram2656_checked : box27686_27_gram2656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2655_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2656_run box27686_27_gram2656_left_eq box27686_27_gram2656_right_eq box27686_27_gram2657_checked box27686_27_gram2662_checked

private def box27686_27_gram2663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2655_right.bind (run row27686Orientation.signs 32 0x321032a721a771a5a253a351523153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153412130321043a732a7a27354a1a3515341213043a732a7a17575a3a273))).map Grid.toRows)
private def box27686_27_gram2663_run0 : Option (Grid 12) := box27686_27_gram2663_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2663_run0_eq : (box27686_27_gram2655_right.bind (run row27686Orientation.signs 32 0x321032a721a771a5a253a351523153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153412130321043a732a7a27354a1a3515341213043a732a7a17575a3a273)) = box27686_27_gram2663_run0 := by decide +kernel

private def box27686_27_gram2663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2663_run0.bind (run row27686Orientation.signs 32 0x321032a721a771a5a253a351523153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7))).map Grid.toRows)
private def box27686_27_gram2663_run32 : Option (Grid 12) := box27686_27_gram2663_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2663_run32_eq : (box27686_27_gram2663_run0.bind (run row27686Orientation.signs 32 0x321032a721a771a5a253a351523153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7)) = box27686_27_gram2663_run32 := by decide +kernel

private theorem box27686_27_gram2663_run : box27686_27_gram2655_right.bind (run row27686Orientation.signs 64 0x321032a721a771a5a253a351523153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153412130321043a732a7a27354a1a3515341213043a732a7a17575a3a273) = box27686_27_gram2663_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x321032a721a771a5a253a351523153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153412130321043a732a7a27354a1a3515341213043a732a7a17575a3a273 box27686_27_gram2663_run0_eq (box27686_27_gram2663_run32_eq)

def box27686_27_gram2663 : Tree 12 := .close 64 0x321032a721a771a5a253a351523153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153412130321043a732a7a27354a1a3515341213043a732a7a17575a3a273
private theorem box27686_27_gram2663_checked : box27686_27_gram2663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2655_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2663_run (by decide +kernel)

def box27686_27_gram2655 : Tree 12 := .split 4 0x54a1a17575a37541 3 7 (91191764884487) box27686_27_gram2656 box27686_27_gram2663
private theorem box27686_27_gram2655_checked : box27686_27_gram2655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2643_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2655_run box27686_27_gram2655_left_eq box27686_27_gram2655_right_eq box27686_27_gram2656_checked box27686_27_gram2663_checked

def box27686_27_gram2643 : Tree 12 := .split 12 0x32102130321021303210213032a7a27354a182a1a471a351 1 7 (-72975927561993) box27686_27_gram2644 box27686_27_gram2655
theorem box27686_27_gram2643_checked : box27686_27_gram2643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2377_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2643_run box27686_27_gram2643_left_eq box27686_27_gram2643_right_eq box27686_27_gram2644_checked box27686_27_gram2655_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

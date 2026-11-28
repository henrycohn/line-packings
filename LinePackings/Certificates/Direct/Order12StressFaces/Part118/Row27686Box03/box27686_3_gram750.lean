module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram706_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_3_gram750_run0 : Option (Grid 12) := box27686_3_gram750_run0Rows.map Grid.ofRows
private theorem box27686_3_gram750_run0_eq : (box27686_3_gram706_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_3_gram750_run0 := by decide +kernel

private theorem box27686_3_gram750_run : box27686_3_gram706_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_3_gram750_run0 :=
  box27686_3_gram750_run0_eq

private def box27686_3_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram750_run0 0 0 3 7 (83357684625590) false).map Grid.toRows)
private def box27686_3_gram750_left : Option (Grid 12) := box27686_3_gram750_leftRows.map Grid.ofRows
private theorem box27686_3_gram750_left_eq : splitChild? row27686Orientation.signs box27686_3_gram750_run0 0 0 3 7 (83357684625590) false = box27686_3_gram750_left := by decide +kernel

private def box27686_3_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram750_run0 0 0 3 7 (83357684625590) true).map Grid.toRows)
private def box27686_3_gram750_right : Option (Grid 12) := box27686_3_gram750_rightRows.map Grid.ofRows
private theorem box27686_3_gram750_right_eq : splitChild? row27686Orientation.signs box27686_3_gram750_run0 0 0 3 7 (83357684625590) true = box27686_3_gram750_right := by decide +kernel

private def box27686_3_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram750_left.bind (run row27686Orientation.signs 3 0x9541547175a3))).map Grid.toRows)
private def box27686_3_gram751_run0 : Option (Grid 12) := box27686_3_gram751_run0Rows.map Grid.ofRows
private theorem box27686_3_gram751_run0_eq : (box27686_3_gram750_left.bind (run row27686Orientation.signs 3 0x9541547175a3)) = box27686_3_gram751_run0 := by decide +kernel

private theorem box27686_3_gram751_run : box27686_3_gram750_left.bind (run row27686Orientation.signs 3 0x9541547175a3) = box27686_3_gram751_run0 :=
  box27686_3_gram751_run0_eq

private def box27686_3_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram751_run0 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram751_left : Option (Grid 12) := box27686_3_gram751_leftRows.map Grid.ofRows
private theorem box27686_3_gram751_left_eq : splitChild? row27686Orientation.signs box27686_3_gram751_run0 0 0 1 7 (-86208089128673) false = box27686_3_gram751_left := by decide +kernel

private def box27686_3_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram751_run0 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram751_right : Option (Grid 12) := box27686_3_gram751_rightRows.map Grid.ofRows
private theorem box27686_3_gram751_right_eq : splitChild? row27686Orientation.signs box27686_3_gram751_run0 0 0 1 7 (-86208089128673) true = box27686_3_gram751_right := by decide +kernel

private def box27686_3_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram751_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531))).map Grid.toRows)
private def box27686_3_gram752_run0 : Option (Grid 12) := box27686_3_gram752_run0Rows.map Grid.ofRows
private theorem box27686_3_gram752_run0_eq : (box27686_3_gram751_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531)) = box27686_3_gram752_run0 := by decide +kernel

private theorem box27686_3_gram752_run : box27686_3_gram751_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531) = box27686_3_gram752_run0 :=
  box27686_3_gram752_run0_eq

def box27686_3_gram752 : Tree 12 := .close 5 0xa751753171a5a1757531
private theorem box27686_3_gram752_checked : box27686_3_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram751_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram752_run (by decide +kernel)

private theorem box27686_3_gram753_run : box27686_3_gram751_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram751_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram751_right

private def box27686_3_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram751_right 0 0 1 10 (180753328918646) false).map Grid.toRows)
private def box27686_3_gram753_left : Option (Grid 12) := box27686_3_gram753_leftRows.map Grid.ofRows
private theorem box27686_3_gram753_left_eq : splitChild? row27686Orientation.signs box27686_3_gram751_right 0 0 1 10 (180753328918646) false = box27686_3_gram753_left := by decide +kernel

private def box27686_3_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram751_right 0 0 1 10 (180753328918646) true).map Grid.toRows)
private def box27686_3_gram753_right : Option (Grid 12) := box27686_3_gram753_rightRows.map Grid.ofRows
private theorem box27686_3_gram753_right_eq : splitChild? row27686Orientation.signs box27686_3_gram751_right 0 0 1 10 (180753328918646) true = box27686_3_gram753_right := by decide +kernel

private def box27686_3_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram753_left.bind (run row27686Orientation.signs 9 0x95405073547170515431403143a775a1a471))).map Grid.toRows)
private def box27686_3_gram754_run0 : Option (Grid 12) := box27686_3_gram754_run0Rows.map Grid.ofRows
private theorem box27686_3_gram754_run0_eq : (box27686_3_gram753_left.bind (run row27686Orientation.signs 9 0x95405073547170515431403143a775a1a471)) = box27686_3_gram754_run0 := by decide +kernel

private theorem box27686_3_gram754_run : box27686_3_gram753_left.bind (run row27686Orientation.signs 9 0x95405073547170515431403143a775a1a471) = box27686_3_gram754_run0 :=
  box27686_3_gram754_run0_eq

private def box27686_3_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram754_run0 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram754_left : Option (Grid 12) := box27686_3_gram754_leftRows.map Grid.ofRows
private theorem box27686_3_gram754_left_eq : splitChild? row27686Orientation.signs box27686_3_gram754_run0 0 0 3 7 (71240777592911) false = box27686_3_gram754_left := by decide +kernel

private def box27686_3_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram754_run0 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram754_right : Option (Grid 12) := box27686_3_gram754_rightRows.map Grid.ofRows
private theorem box27686_3_gram754_right_eq : splitChild? row27686Orientation.signs box27686_3_gram754_run0 0 0 3 7 (71240777592911) true = box27686_3_gram754_right := by decide +kernel

private def box27686_3_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram754_left.bind (run row27686Orientation.signs 7 0xa273a051a3413270975343717031))).map Grid.toRows)
private def box27686_3_gram755_run0 : Option (Grid 12) := box27686_3_gram755_run0Rows.map Grid.ofRows
private theorem box27686_3_gram755_run0_eq : (box27686_3_gram754_left.bind (run row27686Orientation.signs 7 0xa273a051a3413270975343717031)) = box27686_3_gram755_run0 := by decide +kernel

private theorem box27686_3_gram755_run : box27686_3_gram754_left.bind (run row27686Orientation.signs 7 0xa273a051a3413270975343717031) = box27686_3_gram755_run0 :=
  box27686_3_gram755_run0_eq

private def box27686_3_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram755_run0 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram755_left : Option (Grid 12) := box27686_3_gram755_leftRows.map Grid.ofRows
private theorem box27686_3_gram755_left_eq : splitChild? row27686Orientation.signs box27686_3_gram755_run0 0 0 1 7 (-74376222546302) false = box27686_3_gram755_left := by decide +kernel

private def box27686_3_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram755_run0 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram755_right : Option (Grid 12) := box27686_3_gram755_rightRows.map Grid.ofRows
private theorem box27686_3_gram755_right_eq : splitChild? row27686Orientation.signs box27686_3_gram755_run0 0 0 1 7 (-74376222546302) true = box27686_3_gram755_right := by decide +kernel

private def box27686_3_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram755_left.bind (run row27686Orientation.signs 32 0x96b898b6967575a3957396715371862176219540213061a5827376a254315031a62132a0213061a5a67575a3879381939873a2735371a62132a0984097409140213084a732a761a5a67587a375a38493a273a34140313270984084a743a732a787a380739143a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram756_run0 : Option (Grid 12) := box27686_3_gram756_run0Rows.map Grid.ofRows
private theorem box27686_3_gram756_run0_eq : (box27686_3_gram755_left.bind (run row27686Orientation.signs 32 0x96b898b6967575a3957396715371862176219540213061a5827376a254315031a62132a0213061a5a67575a3879381939873a2735371a62132a0984097409140213084a732a761a5a67587a375a38493a273a34140313270984084a743a732a787a380739143a471a371537143717031)) = box27686_3_gram756_run0 := by decide +kernel

private def box27686_3_gram756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram756_run0.bind (run row27686Orientation.signs 24 0x96b898b6967575a3957396715371862176219540213061a5827376a254315031a62132a0213061a5a67575a387938193))).map Grid.toRows)
private def box27686_3_gram756_run32 : Option (Grid 12) := box27686_3_gram756_run32Rows.map Grid.ofRows
private theorem box27686_3_gram756_run32_eq : (box27686_3_gram756_run0.bind (run row27686Orientation.signs 24 0x96b898b6967575a3957396715371862176219540213061a5827376a254315031a62132a0213061a5a67575a387938193)) = box27686_3_gram756_run32 := by decide +kernel

private theorem box27686_3_gram756_run : box27686_3_gram755_left.bind (run row27686Orientation.signs 56 0x96b898b6967575a3957396715371862176219540213061a5827376a254315031a62132a0213061a5a67575a3879381939873a2735371a62132a0984097409140213084a732a761a5a67587a375a38493a273a34140313270984084a743a732a787a380739143a471a371537143717031) = box27686_3_gram756_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x96b898b6967575a3957396715371862176219540213061a5827376a254315031a62132a0213061a5a67575a3879381939873a2735371a62132a0984097409140213084a732a761a5a67587a375a38493a273a34140313270984084a743a732a787a380739143a471a371537143717031 box27686_3_gram756_run0_eq (box27686_3_gram756_run32_eq)

def box27686_3_gram756 : Tree 12 := .close 56 0x96b898b6967575a3957396715371862176219540213061a5827376a254315031a62132a0213061a5a67575a3879381939873a2735371a62132a0984097409140213084a732a761a5a67587a375a38493a273a34140313270984084a743a732a787a380739143a471a371537143717031
private theorem box27686_3_gram756_checked : box27686_3_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram755_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram756_run (by decide +kernel)

private def box27686_3_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram755_right.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b832a721a798b69675617597a375a380a3a983a273a37282a196719571537186217621a3219840974091402130321084a721a761a5a67587a375a390a380a3a27382738073a37282a1a0515031a62132a0a9402130321032a721a761a5a67587a3a2735371a341403132a0213032a7a273a0739143a07287a175a1a471a3714371703132a0))).map Grid.toRows)
private def box27686_3_gram757_run0 : Option (Grid 12) := box27686_3_gram757_run0Rows.map Grid.ofRows
private theorem box27686_3_gram757_run0_eq : (box27686_3_gram755_right.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b832a721a798b69675617597a375a380a3a983a273a37282a196719571537186217621a3219840974091402130321084a721a761a5a67587a375a390a380a3a27382738073a37282a1a0515031a62132a0a9402130321032a721a761a5a67587a3a2735371a341403132a0213032a7a273a0739143a07287a175a1a471a3714371703132a0)) = box27686_3_gram757_run0 := by decide +kernel

private def box27686_3_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram757_run0.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b832a721a798b69675617597a375a380a3a983a273a37282a196719571537186217621a3219840974091402130321084a721a761a5a67587a375a390a380a3a27382738073))).map Grid.toRows)
private def box27686_3_gram757_run32 : Option (Grid 12) := box27686_3_gram757_run32Rows.map Grid.ofRows
private theorem box27686_3_gram757_run32_eq : (box27686_3_gram757_run0.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b832a721a798b69675617597a375a380a3a983a273a37282a196719571537186217621a3219840974091402130321084a721a761a5a67587a375a390a380a3a27382738073)) = box27686_3_gram757_run32 := by decide +kernel

private def box27686_3_gram757_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram757_run32.bind (run row27686Orientation.signs 8 0x862182a02130321086b996b832a721a7))).map Grid.toRows)
private def box27686_3_gram757_run64 : Option (Grid 12) := box27686_3_gram757_run64Rows.map Grid.ofRows
private theorem box27686_3_gram757_run64_eq : (box27686_3_gram757_run32.bind (run row27686Orientation.signs 8 0x862182a02130321086b996b832a721a7)) = box27686_3_gram757_run64 := by decide +kernel

private theorem box27686_3_gram757_run : box27686_3_gram755_right.bind (run row27686Orientation.signs 72 0x862182a02130321086b996b832a721a798b69675617597a375a380a3a983a273a37282a196719571537186217621a3219840974091402130321084a721a761a5a67587a375a390a380a3a27382738073a37282a1a0515031a62132a0a9402130321032a721a761a5a67587a3a2735371a341403132a0213032a7a273a0739143a07287a175a1a471a3714371703132a0) = box27686_3_gram757_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x862182a02130321086b996b832a721a798b69675617597a375a380a3a983a273a37282a196719571537186217621a3219840974091402130321084a721a761a5a67587a375a390a380a3a27382738073a37282a1a0515031a62132a0a9402130321032a721a761a5a67587a3a2735371a341403132a0213032a7a273a0739143a07287a175a1a471a3714371703132a0 box27686_3_gram757_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x862182a02130321086b996b832a721a798b69675617597a375a380a3a983a273a37282a196719571537186217621a3219840974091402130321084a721a761a5a67587a375a390a380a3a27382738073 box27686_3_gram757_run32_eq (box27686_3_gram757_run64_eq))

def box27686_3_gram757 : Tree 12 := .close 72 0x862182a02130321086b996b832a721a798b69675617597a375a380a3a983a273a37282a196719571537186217621a3219840974091402130321084a721a761a5a67587a375a390a380a3a27382738073a37282a1a0515031a62132a0a9402130321032a721a761a5a67587a3a2735371a341403132a0213032a7a273a0739143a07287a175a1a471a3714371703132a0
private theorem box27686_3_gram757_checked : box27686_3_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram755_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram757_run (by decide +kernel)

def box27686_3_gram755 : Tree 12 := .split 7 0xa273a051a3413270975343717031 1 7 (-74376222546302) box27686_3_gram756 box27686_3_gram757
private theorem box27686_3_gram755_checked : box27686_3_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram754_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram755_run box27686_3_gram755_left_eq box27686_3_gram755_right_eq box27686_3_gram756_checked box27686_3_gram757_checked

private def box27686_3_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram754_right.bind (run row27686Orientation.signs 32 0x84a732a761a5a273827391438261a651a351a6218621213061a5a651a62132a061a5a27382734031a62161a587a3a621213043a732a032a761a5a273647263725371a451a35170515431423132a09140213075a3a2735371403132a043a732a775a3a273a351a051807350739753537143717031))).map Grid.toRows)
private def box27686_3_gram758_run0 : Option (Grid 12) := box27686_3_gram758_run0Rows.map Grid.ofRows
private theorem box27686_3_gram758_run0_eq : (box27686_3_gram754_right.bind (run row27686Orientation.signs 32 0x84a732a761a5a273827391438261a651a351a6218621213061a5a651a62132a061a5a27382734031a62161a587a3a621213043a732a032a761a5a273647263725371a451a35170515431423132a09140213075a3a2735371403132a043a732a775a3a273a351a051807350739753537143717031)) = box27686_3_gram758_run0 := by decide +kernel

private def box27686_3_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram758_run0.bind (run row27686Orientation.signs 26 0x84a732a761a5a273827391438261a651a351a6218621213061a5a651a62132a061a5a27382734031a62161a587a3a621213043a7))).map Grid.toRows)
private def box27686_3_gram758_run32 : Option (Grid 12) := box27686_3_gram758_run32Rows.map Grid.ofRows
private theorem box27686_3_gram758_run32_eq : (box27686_3_gram758_run0.bind (run row27686Orientation.signs 26 0x84a732a761a5a273827391438261a651a351a6218621213061a5a651a62132a061a5a27382734031a62161a587a3a621213043a7)) = box27686_3_gram758_run32 := by decide +kernel

private theorem box27686_3_gram758_run : box27686_3_gram754_right.bind (run row27686Orientation.signs 58 0x84a732a761a5a273827391438261a651a351a6218621213061a5a651a62132a061a5a27382734031a62161a587a3a621213043a732a032a761a5a273647263725371a451a35170515431423132a09140213075a3a2735371403132a043a732a775a3a273a351a051807350739753537143717031) = box27686_3_gram758_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x84a732a761a5a273827391438261a651a351a6218621213061a5a651a62132a061a5a27382734031a62161a587a3a621213043a732a032a761a5a273647263725371a451a35170515431423132a09140213075a3a2735371403132a043a732a775a3a273a351a051807350739753537143717031 box27686_3_gram758_run0_eq (box27686_3_gram758_run32_eq)

private def box27686_3_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram758_run32 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram758_left : Option (Grid 12) := box27686_3_gram758_leftRows.map Grid.ofRows
private theorem box27686_3_gram758_left_eq : splitChild? row27686Orientation.signs box27686_3_gram758_run32 0 0 1 7 (-74376222546302) false = box27686_3_gram758_left := by decide +kernel

private def box27686_3_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram758_run32 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram758_right : Option (Grid 12) := box27686_3_gram758_rightRows.map Grid.ofRows
private theorem box27686_3_gram758_right_eq : splitChild? row27686Orientation.signs box27686_3_gram758_run32 0 0 1 7 (-74376222546302) true = box27686_3_gram758_right := by decide +kernel

private def box27686_3_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram758_left.bind (run row27686Orientation.signs 3 0x71a5a1757531))).map Grid.toRows)
private def box27686_3_gram759_run0 : Option (Grid 12) := box27686_3_gram759_run0Rows.map Grid.ofRows
private theorem box27686_3_gram759_run0_eq : (box27686_3_gram758_left.bind (run row27686Orientation.signs 3 0x71a5a1757531)) = box27686_3_gram759_run0 := by decide +kernel

private theorem box27686_3_gram759_run : box27686_3_gram758_left.bind (run row27686Orientation.signs 3 0x71a5a1757531) = box27686_3_gram759_run0 :=
  box27686_3_gram759_run0_eq

def box27686_3_gram759 : Tree 12 := .close 3 0x71a5a1757531
private theorem box27686_3_gram759_checked : box27686_3_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram758_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram759_run (by decide +kernel)

private def box27686_3_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram758_right.bind (run row27686Orientation.signs 32 0x819798b6917661a5976497a387a36493a983a6738673a372967164718761a6517621a3216321a940984097402130321086b984a732a721a798b6917661a5637587a3a273a07380739143a07275a1a6719671a471a3714371a65170318621762132a0984097402130))).map Grid.toRows)
private def box27686_3_gram760_run0 : Option (Grid 12) := box27686_3_gram760_run0Rows.map Grid.ofRows
private theorem box27686_3_gram760_run0_eq : (box27686_3_gram758_right.bind (run row27686Orientation.signs 32 0x819798b6917661a5976497a387a36493a983a6738673a372967164718761a6517621a3216321a940984097402130321086b984a732a721a798b6917661a5637587a3a273a07380739143a07275a1a6719671a471a3714371a65170318621762132a0984097402130)) = box27686_3_gram760_run0 := by decide +kernel

private def box27686_3_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram760_run0.bind (run row27686Orientation.signs 20 0x819798b6917661a5976497a387a36493a983a6738673a372967164718761a6517621a3216321a940))).map Grid.toRows)
private def box27686_3_gram760_run32 : Option (Grid 12) := box27686_3_gram760_run32Rows.map Grid.ofRows
private theorem box27686_3_gram760_run32_eq : (box27686_3_gram760_run0.bind (run row27686Orientation.signs 20 0x819798b6917661a5976497a387a36493a983a6738673a372967164718761a6517621a3216321a940)) = box27686_3_gram760_run32 := by decide +kernel

private theorem box27686_3_gram760_run : box27686_3_gram758_right.bind (run row27686Orientation.signs 52 0x819798b6917661a5976497a387a36493a983a6738673a372967164718761a6517621a3216321a940984097402130321086b984a732a721a798b6917661a5637587a3a273a07380739143a07275a1a6719671a471a3714371a65170318621762132a0984097402130) = box27686_3_gram760_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x819798b6917661a5976497a387a36493a983a6738673a372967164718761a6517621a3216321a940984097402130321086b984a732a721a798b6917661a5637587a3a273a07380739143a07275a1a6719671a471a3714371a65170318621762132a0984097402130 box27686_3_gram760_run0_eq (box27686_3_gram760_run32_eq)

def box27686_3_gram760 : Tree 12 := .close 52 0x819798b6917661a5976497a387a36493a983a6738673a372967164718761a6517621a3216321a940984097402130321086b984a732a721a798b6917661a5637587a3a273a07380739143a07275a1a6719671a471a3714371a65170318621762132a0984097402130
private theorem box27686_3_gram760_checked : box27686_3_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram758_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram760_run (by decide +kernel)

def box27686_3_gram758 : Tree 12 := .split 58 0x84a732a761a5a273827391438261a651a351a6218621213061a5a651a62132a061a5a27382734031a62161a587a3a621213043a732a032a761a5a273647263725371a451a35170515431423132a09140213075a3a2735371403132a043a732a775a3a273a351a051807350739753537143717031 1 7 (-74376222546302) box27686_3_gram759 box27686_3_gram760
private theorem box27686_3_gram758_checked : box27686_3_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram754_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram758_run box27686_3_gram758_left_eq box27686_3_gram758_right_eq box27686_3_gram759_checked box27686_3_gram760_checked

def box27686_3_gram754 : Tree 12 := .split 9 0x95405073547170515431403143a775a1a471 3 7 (71240777592911) box27686_3_gram755 box27686_3_gram758
private theorem box27686_3_gram754_checked : box27686_3_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram753_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram754_run box27686_3_gram754_left_eq box27686_3_gram754_right_eq box27686_3_gram755_checked box27686_3_gram758_checked

private def box27686_3_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram753_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_3_gram761_run0 : Option (Grid 12) := box27686_3_gram761_run0Rows.map Grid.ofRows
private theorem box27686_3_gram761_run0_eq : (box27686_3_gram753_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_3_gram761_run0 := by decide +kernel

private theorem box27686_3_gram761_run : box27686_3_gram753_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_3_gram761_run0 :=
  box27686_3_gram761_run0_eq

def box27686_3_gram761 : Tree 12 := .close 1 0xa531
private theorem box27686_3_gram761_checked : box27686_3_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram753_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram761_run (by decide +kernel)

def box27686_3_gram753 : Tree 12 := .split 0 0x0 1 10 (180753328918646) box27686_3_gram754 box27686_3_gram761
private theorem box27686_3_gram753_checked : box27686_3_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram751_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram753_run box27686_3_gram753_left_eq box27686_3_gram753_right_eq box27686_3_gram754_checked box27686_3_gram761_checked

def box27686_3_gram751 : Tree 12 := .split 3 0x9541547175a3 1 7 (-86208089128673) box27686_3_gram752 box27686_3_gram753
private theorem box27686_3_gram751_checked : box27686_3_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram750_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram751_run box27686_3_gram751_left_eq box27686_3_gram751_right_eq box27686_3_gram752_checked box27686_3_gram753_checked

private def box27686_3_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram750_right.bind (run row27686Orientation.signs 9 0xa175753171a5753171a5753171a575a37531))).map Grid.toRows)
private def box27686_3_gram762_run0 : Option (Grid 12) := box27686_3_gram762_run0Rows.map Grid.ofRows
private theorem box27686_3_gram762_run0_eq : (box27686_3_gram750_right.bind (run row27686Orientation.signs 9 0xa175753171a5753171a5753171a575a37531)) = box27686_3_gram762_run0 := by decide +kernel

private theorem box27686_3_gram762_run : box27686_3_gram750_right.bind (run row27686Orientation.signs 9 0xa175753171a5753171a5753171a575a37531) = box27686_3_gram762_run0 :=
  box27686_3_gram762_run0_eq

def box27686_3_gram762 : Tree 12 := .close 9 0xa175753171a5753171a5753171a575a37531
private theorem box27686_3_gram762_checked : box27686_3_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram750_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram762_run (by decide +kernel)

def box27686_3_gram750 : Tree 12 := .split 2 0x75a1a351 3 7 (83357684625590) box27686_3_gram751 box27686_3_gram762
theorem box27686_3_gram750_checked : box27686_3_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram706_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram750_run box27686_3_gram750_left_eq box27686_3_gram750_right_eq box27686_3_gram751_checked box27686_3_gram762_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

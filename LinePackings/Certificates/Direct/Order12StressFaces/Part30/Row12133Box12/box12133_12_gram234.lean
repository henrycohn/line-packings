module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

/-! # Gram checks for row 12133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_12_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram190_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_12_gram234_run0 : Option (Grid 12) := box12133_12_gram234_run0Rows.map Grid.ofRows
private theorem box12133_12_gram234_run0_eq : (box12133_12_gram190_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_12_gram234_run0 := by decide +kernel

private theorem box12133_12_gram234_run : box12133_12_gram190_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_12_gram234_run0 :=
  box12133_12_gram234_run0_eq

private def box12133_12_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram234_run0 0 0 4 8 (67882384651564) false).map Grid.toRows)
private def box12133_12_gram234_left : Option (Grid 12) := box12133_12_gram234_leftRows.map Grid.ofRows
private theorem box12133_12_gram234_left_eq : splitChild? row12133Orientation.signs box12133_12_gram234_run0 0 0 4 8 (67882384651564) false = box12133_12_gram234_left := by decide +kernel

private def box12133_12_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram234_run0 0 0 4 8 (67882384651564) true).map Grid.toRows)
private def box12133_12_gram234_right : Option (Grid 12) := box12133_12_gram234_rightRows.map Grid.ofRows
private theorem box12133_12_gram234_right_eq : splitChild? row12133Orientation.signs box12133_12_gram234_run0 0 0 4 8 (67882384651564) true = box12133_12_gram234_right := by decide +kernel

private def box12133_12_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram234_left.bind (run row12133Orientation.signs 9 0xb580b0318031b19881434381918481434381))).map Grid.toRows)
private def box12133_12_gram235_run0 : Option (Grid 12) := box12133_12_gram235_run0Rows.map Grid.ofRows
private theorem box12133_12_gram235_run0_eq : (box12133_12_gram234_left.bind (run row12133Orientation.signs 9 0xb580b0318031b19881434381918481434381)) = box12133_12_gram235_run0 := by decide +kernel

private theorem box12133_12_gram235_run : box12133_12_gram234_left.bind (run row12133Orientation.signs 9 0xb580b0318031b19881434381918481434381) = box12133_12_gram235_run0 :=
  box12133_12_gram235_run0_eq

private def box12133_12_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram235_run0 0 0 1 10 (94839057151026) false).map Grid.toRows)
private def box12133_12_gram235_left : Option (Grid 12) := box12133_12_gram235_leftRows.map Grid.ofRows
private theorem box12133_12_gram235_left_eq : splitChild? row12133Orientation.signs box12133_12_gram235_run0 0 0 1 10 (94839057151026) false = box12133_12_gram235_left := by decide +kernel

private def box12133_12_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram235_run0 0 0 1 10 (94839057151026) true).map Grid.toRows)
private def box12133_12_gram235_right : Option (Grid 12) := box12133_12_gram235_rightRows.map Grid.ofRows
private theorem box12133_12_gram235_right_eq : splitChild? row12133Orientation.signs box12133_12_gram235_run0 0 0 1 10 (94839057151026) true = box12133_12_gram235_right := by decide +kernel

private theorem box12133_12_gram236_run : box12133_12_gram235_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram235_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram235_left

private def box12133_12_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram235_left 0 0 4 8 (50667480467066) false).map Grid.toRows)
private def box12133_12_gram236_left : Option (Grid 12) := box12133_12_gram236_leftRows.map Grid.ofRows
private theorem box12133_12_gram236_left_eq : splitChild? row12133Orientation.signs box12133_12_gram235_left 0 0 4 8 (50667480467066) false = box12133_12_gram236_left := by decide +kernel

private def box12133_12_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram235_left 0 0 4 8 (50667480467066) true).map Grid.toRows)
private def box12133_12_gram236_right : Option (Grid 12) := box12133_12_gram236_rightRows.map Grid.ofRows
private theorem box12133_12_gram236_right_eq : splitChild? row12133Orientation.signs box12133_12_gram235_left 0 0 4 8 (50667480467066) true = box12133_12_gram236_right := by decide +kernel

private def box12133_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram236_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184))).map Grid.toRows)
private def box12133_12_gram237_run0 : Option (Grid 12) := box12133_12_gram237_run0Rows.map Grid.ofRows
private theorem box12133_12_gram237_run0_eq : (box12133_12_gram236_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184)) = box12133_12_gram237_run0 := by decide +kernel

private theorem box12133_12_gram237_run : box12133_12_gram236_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184) = box12133_12_gram237_run0 :=
  box12133_12_gram237_run0_eq

def box12133_12_gram237 : Tree 12 := .close 7 0x805151a951a4a94154b8b4989184
private theorem box12133_12_gram237_checked : box12133_12_gram237.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram236_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram237_run (by decide +kernel)

private def box12133_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram236_right.bind (run row12133Orientation.signs 15 0x51a4518454b8b5a154a1ba4151a9ba8551a4ba945183a941a84154b8b498))).map Grid.toRows)
private def box12133_12_gram238_run0 : Option (Grid 12) := box12133_12_gram238_run0Rows.map Grid.ofRows
private theorem box12133_12_gram238_run0_eq : (box12133_12_gram236_right.bind (run row12133Orientation.signs 15 0x51a4518454b8b5a154a1ba4151a9ba8551a4ba945183a941a84154b8b498)) = box12133_12_gram238_run0 := by decide +kernel

private theorem box12133_12_gram238_run : box12133_12_gram236_right.bind (run row12133Orientation.signs 15 0x51a4518454b8b5a154a1ba4151a9ba8551a4ba945183a941a84154b8b498) = box12133_12_gram238_run0 :=
  box12133_12_gram238_run0_eq

def box12133_12_gram238 : Tree 12 := .close 15 0x51a4518454b8b5a154a1ba4151a9ba8551a4ba945183a941a84154b8b498
private theorem box12133_12_gram238_checked : box12133_12_gram238.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram236_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram238_run (by decide +kernel)

def box12133_12_gram236 : Tree 12 := .split 0 0x0 4 8 (50667480467066) box12133_12_gram237 box12133_12_gram238
private theorem box12133_12_gram236_checked : box12133_12_gram236.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram235_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram236_run box12133_12_gram236_left_eq box12133_12_gram236_right_eq box12133_12_gram237_checked box12133_12_gram238_checked

private theorem box12133_12_gram239_run : box12133_12_gram235_right.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram235_right :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram235_right

private def box12133_12_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram235_right 0 0 4 8 (50667480467066) false).map Grid.toRows)
private def box12133_12_gram239_left : Option (Grid 12) := box12133_12_gram239_leftRows.map Grid.ofRows
private theorem box12133_12_gram239_left_eq : splitChild? row12133Orientation.signs box12133_12_gram235_right 0 0 4 8 (50667480467066) false = box12133_12_gram239_left := by decide +kernel

private def box12133_12_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram235_right 0 0 4 8 (50667480467066) true).map Grid.toRows)
private def box12133_12_gram239_right : Option (Grid 12) := box12133_12_gram239_rightRows.map Grid.ofRows
private theorem box12133_12_gram239_right_eq : splitChild? row12133Orientation.signs box12133_12_gram235_right 0 0 4 8 (50667480467066) true = box12133_12_gram239_right := by decide +kernel

private def box12133_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram239_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_12_gram240_run0 : Option (Grid 12) := box12133_12_gram240_run0Rows.map Grid.ofRows
private theorem box12133_12_gram240_run0_eq : (box12133_12_gram239_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_12_gram240_run0 := by decide +kernel

private theorem box12133_12_gram240_run : box12133_12_gram239_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_12_gram240_run0 :=
  box12133_12_gram240_run0_eq

def box12133_12_gram240 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_12_gram240_checked : box12133_12_gram240.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram239_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram240_run (by decide +kernel)

private def box12133_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram239_right.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b8b498))).map Grid.toRows)
private def box12133_12_gram241_run0 : Option (Grid 12) := box12133_12_gram241_run0Rows.map Grid.ofRows
private theorem box12133_12_gram241_run0_eq : (box12133_12_gram239_right.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b8b498)) = box12133_12_gram241_run0 := by decide +kernel

private theorem box12133_12_gram241_run : box12133_12_gram239_right.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b8b498) = box12133_12_gram241_run0 :=
  box12133_12_gram241_run0_eq

def box12133_12_gram241 : Tree 12 := .close 6 0x805151a951a4a94154b8b498
private theorem box12133_12_gram241_checked : box12133_12_gram241.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram239_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram241_run (by decide +kernel)

def box12133_12_gram239 : Tree 12 := .split 0 0x0 4 8 (50667480467066) box12133_12_gram240 box12133_12_gram241
private theorem box12133_12_gram239_checked : box12133_12_gram239.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram235_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram239_run box12133_12_gram239_left_eq box12133_12_gram239_right_eq box12133_12_gram240_checked box12133_12_gram241_checked

def box12133_12_gram235 : Tree 12 := .split 9 0xb580b0318031b19881434381918481434381 1 10 (94839057151026) box12133_12_gram236 box12133_12_gram239
private theorem box12133_12_gram235_checked : box12133_12_gram235.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram234_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram235_run box12133_12_gram235_left_eq box12133_12_gram235_right_eq box12133_12_gram236_checked box12133_12_gram239_checked

private def box12133_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram234_right.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_12_gram242_run0 : Option (Grid 12) := box12133_12_gram242_run0Rows.map Grid.ofRows
private theorem box12133_12_gram242_run0_eq : (box12133_12_gram234_right.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_12_gram242_run0 := by decide +kernel

private theorem box12133_12_gram242_run : box12133_12_gram234_right.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_12_gram242_run0 :=
  box12133_12_gram242_run0_eq

private def box12133_12_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram242_run0 0 0 1 10 (94839057151026) false).map Grid.toRows)
private def box12133_12_gram242_left : Option (Grid 12) := box12133_12_gram242_leftRows.map Grid.ofRows
private theorem box12133_12_gram242_left_eq : splitChild? row12133Orientation.signs box12133_12_gram242_run0 0 0 1 10 (94839057151026) false = box12133_12_gram242_left := by decide +kernel

private def box12133_12_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram242_run0 0 0 1 10 (94839057151026) true).map Grid.toRows)
private def box12133_12_gram242_right : Option (Grid 12) := box12133_12_gram242_rightRows.map Grid.ofRows
private theorem box12133_12_gram242_right_eq : splitChild? row12133Orientation.signs box12133_12_gram242_run0 0 0 1 10 (94839057151026) true = box12133_12_gram242_right := by decide +kernel

private theorem box12133_12_gram243_run : box12133_12_gram242_left.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram242_left :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram242_left

private def box12133_12_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram242_left 0 0 1 8 (186348308375781) false).map Grid.toRows)
private def box12133_12_gram243_left : Option (Grid 12) := box12133_12_gram243_leftRows.map Grid.ofRows
private theorem box12133_12_gram243_left_eq : splitChild? row12133Orientation.signs box12133_12_gram242_left 0 0 1 8 (186348308375781) false = box12133_12_gram243_left := by decide +kernel

private def box12133_12_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram242_left 0 0 1 8 (186348308375781) true).map Grid.toRows)
private def box12133_12_gram243_right : Option (Grid 12) := box12133_12_gram243_rightRows.map Grid.ofRows
private theorem box12133_12_gram243_right_eq : splitChild? row12133Orientation.signs box12133_12_gram242_left 0 0 1 8 (186348308375781) true = box12133_12_gram243_right := by decide +kernel

private def box12133_12_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram243_left.bind (run row12133Orientation.signs 6 0xb580b0844031ba8443818031))).map Grid.toRows)
private def box12133_12_gram244_run0 : Option (Grid 12) := box12133_12_gram244_run0Rows.map Grid.ofRows
private theorem box12133_12_gram244_run0_eq : (box12133_12_gram243_left.bind (run row12133Orientation.signs 6 0xb580b0844031ba8443818031)) = box12133_12_gram244_run0 := by decide +kernel

private theorem box12133_12_gram244_run : box12133_12_gram243_left.bind (run row12133Orientation.signs 6 0xb580b0844031ba8443818031) = box12133_12_gram244_run0 :=
  box12133_12_gram244_run0_eq

private def box12133_12_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram244_run0 0 0 4 8 (85097288836062) false).map Grid.toRows)
private def box12133_12_gram244_left : Option (Grid 12) := box12133_12_gram244_leftRows.map Grid.ofRows
private theorem box12133_12_gram244_left_eq : splitChild? row12133Orientation.signs box12133_12_gram244_run0 0 0 4 8 (85097288836062) false = box12133_12_gram244_left := by decide +kernel

private def box12133_12_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram244_run0 0 0 4 8 (85097288836062) true).map Grid.toRows)
private def box12133_12_gram244_right : Option (Grid 12) := box12133_12_gram244_rightRows.map Grid.ofRows
private theorem box12133_12_gram244_right_eq : splitChild? row12133Orientation.signs box12133_12_gram244_run0 0 0 4 8 (85097288836062) true = box12133_12_gram244_right := by decide +kernel

private def box12133_12_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram244_left.bind (run row12133Orientation.signs 24 0x51ba51a995b891b8b1a5ba8551a4b5a1ba4154b8b1a451a4b1845183a941b58054b8b4985398ba8593849184b084a841))).map Grid.toRows)
private def box12133_12_gram245_run0 : Option (Grid 12) := box12133_12_gram245_run0Rows.map Grid.ofRows
private theorem box12133_12_gram245_run0_eq : (box12133_12_gram244_left.bind (run row12133Orientation.signs 24 0x51ba51a995b891b8b1a5ba8551a4b5a1ba4154b8b1a451a4b1845183a941b58054b8b4985398ba8593849184b084a841)) = box12133_12_gram245_run0 := by decide +kernel

private theorem box12133_12_gram245_run : box12133_12_gram244_left.bind (run row12133Orientation.signs 24 0x51ba51a995b891b8b1a5ba8551a4b5a1ba4154b8b1a451a4b1845183a941b58054b8b4985398ba8593849184b084a841) = box12133_12_gram245_run0 :=
  box12133_12_gram245_run0_eq

def box12133_12_gram245 : Tree 12 := .close 24 0x51ba51a995b891b8b1a5ba8551a4b5a1ba4154b8b1a451a4b1845183a941b58054b8b4985398ba8593849184b084a841
private theorem box12133_12_gram245_checked : box12133_12_gram245.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram244_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram245_run (by decide +kernel)

private def box12133_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram244_right.bind (run row12133Orientation.signs 27 0xa185a8b4a1b481b4b1a451a451ba54b8ba85a8b4a1b4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba8593849184b084a841))).map Grid.toRows)
private def box12133_12_gram246_run0 : Option (Grid 12) := box12133_12_gram246_run0Rows.map Grid.ofRows
private theorem box12133_12_gram246_run0_eq : (box12133_12_gram244_right.bind (run row12133Orientation.signs 27 0xa185a8b4a1b481b4b1a451a451ba54b8ba85a8b4a1b4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba8593849184b084a841)) = box12133_12_gram246_run0 := by decide +kernel

private theorem box12133_12_gram246_run : box12133_12_gram244_right.bind (run row12133Orientation.signs 27 0xa185a8b4a1b481b4b1a451a451ba54b8ba85a8b4a1b4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba8593849184b084a841) = box12133_12_gram246_run0 :=
  box12133_12_gram246_run0_eq

def box12133_12_gram246 : Tree 12 := .close 27 0xa185a8b4a1b481b4b1a451a451ba54b8ba85a8b4a1b4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba8593849184b084a841
private theorem box12133_12_gram246_checked : box12133_12_gram246.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram244_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram246_run (by decide +kernel)

def box12133_12_gram244 : Tree 12 := .split 6 0xb580b0844031ba8443818031 4 8 (85097288836062) box12133_12_gram245 box12133_12_gram246
private theorem box12133_12_gram244_checked : box12133_12_gram244.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram243_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram244_run box12133_12_gram244_left_eq box12133_12_gram244_right_eq box12133_12_gram245_checked box12133_12_gram246_checked

private def box12133_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram243_right.bind (run row12133Orientation.signs 20 0xb58051a4b043403154b8b38443b1b580ba94b384b08443b1a9414031b198b3849184438140818031))).map Grid.toRows)
private def box12133_12_gram247_run0 : Option (Grid 12) := box12133_12_gram247_run0Rows.map Grid.ofRows
private theorem box12133_12_gram247_run0_eq : (box12133_12_gram243_right.bind (run row12133Orientation.signs 20 0xb58051a4b043403154b8b38443b1b580ba94b384b08443b1a9414031b198b3849184438140818031)) = box12133_12_gram247_run0 := by decide +kernel

private theorem box12133_12_gram247_run : box12133_12_gram243_right.bind (run row12133Orientation.signs 20 0xb58051a4b043403154b8b38443b1b580ba94b384b08443b1a9414031b198b3849184438140818031) = box12133_12_gram247_run0 :=
  box12133_12_gram247_run0_eq

private def box12133_12_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram247_run0 0 0 4 8 (85097288836062) false).map Grid.toRows)
private def box12133_12_gram247_left : Option (Grid 12) := box12133_12_gram247_leftRows.map Grid.ofRows
private theorem box12133_12_gram247_left_eq : splitChild? row12133Orientation.signs box12133_12_gram247_run0 0 0 4 8 (85097288836062) false = box12133_12_gram247_left := by decide +kernel

private def box12133_12_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram247_run0 0 0 4 8 (85097288836062) true).map Grid.toRows)
private def box12133_12_gram247_right : Option (Grid 12) := box12133_12_gram247_rightRows.map Grid.ofRows
private theorem box12133_12_gram247_right_eq : splitChild? row12133Orientation.signs box12133_12_gram247_run0 0 0 4 8 (85097288836062) true = box12133_12_gram247_right := by decide +kernel

private def box12133_12_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram247_left.bind (run row12133Orientation.signs 4 0x918551a454b85198))).map Grid.toRows)
private def box12133_12_gram248_run0 : Option (Grid 12) := box12133_12_gram248_run0Rows.map Grid.ofRows
private theorem box12133_12_gram248_run0_eq : (box12133_12_gram247_left.bind (run row12133Orientation.signs 4 0x918551a454b85198)) = box12133_12_gram248_run0 := by decide +kernel

private theorem box12133_12_gram248_run : box12133_12_gram247_left.bind (run row12133Orientation.signs 4 0x918551a454b85198) = box12133_12_gram248_run0 :=
  box12133_12_gram248_run0_eq

def box12133_12_gram248 : Tree 12 := .close 4 0x918551a454b85198
private theorem box12133_12_gram248_checked : box12133_12_gram248.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram247_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram248_run (by decide +kernel)

private def box12133_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram247_right.bind (run row12133Orientation.signs 16 0xba41b198ba85a8b481b4b1a4b5a1ba41b580b498b1985198ba859184b084a841))).map Grid.toRows)
private def box12133_12_gram249_run0 : Option (Grid 12) := box12133_12_gram249_run0Rows.map Grid.ofRows
private theorem box12133_12_gram249_run0_eq : (box12133_12_gram247_right.bind (run row12133Orientation.signs 16 0xba41b198ba85a8b481b4b1a4b5a1ba41b580b498b1985198ba859184b084a841)) = box12133_12_gram249_run0 := by decide +kernel

private theorem box12133_12_gram249_run : box12133_12_gram247_right.bind (run row12133Orientation.signs 16 0xba41b198ba85a8b481b4b1a4b5a1ba41b580b498b1985198ba859184b084a841) = box12133_12_gram249_run0 :=
  box12133_12_gram249_run0_eq

def box12133_12_gram249 : Tree 12 := .close 16 0xba41b198ba85a8b481b4b1a4b5a1ba41b580b498b1985198ba859184b084a841
private theorem box12133_12_gram249_checked : box12133_12_gram249.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram247_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram249_run (by decide +kernel)

def box12133_12_gram247 : Tree 12 := .split 20 0xb58051a4b043403154b8b38443b1b580ba94b384b08443b1a9414031b198b3849184438140818031 4 8 (85097288836062) box12133_12_gram248 box12133_12_gram249
private theorem box12133_12_gram247_checked : box12133_12_gram247.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram243_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram247_run box12133_12_gram247_left_eq box12133_12_gram247_right_eq box12133_12_gram248_checked box12133_12_gram249_checked

def box12133_12_gram243 : Tree 12 := .split 0 0x0 1 8 (186348308375781) box12133_12_gram244 box12133_12_gram247
private theorem box12133_12_gram243_checked : box12133_12_gram243.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram242_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram243_run box12133_12_gram243_left_eq box12133_12_gram243_right_eq box12133_12_gram244_checked box12133_12_gram247_checked

private def box12133_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram242_right.bind (run row12133Orientation.signs 2 0xba94a941))).map Grid.toRows)
private def box12133_12_gram250_run0 : Option (Grid 12) := box12133_12_gram250_run0Rows.map Grid.ofRows
private theorem box12133_12_gram250_run0_eq : (box12133_12_gram242_right.bind (run row12133Orientation.signs 2 0xba94a941)) = box12133_12_gram250_run0 := by decide +kernel

private theorem box12133_12_gram250_run : box12133_12_gram242_right.bind (run row12133Orientation.signs 2 0xba94a941) = box12133_12_gram250_run0 :=
  box12133_12_gram250_run0_eq

private def box12133_12_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram250_run0 0 0 1 8 (186348308375781) false).map Grid.toRows)
private def box12133_12_gram250_left : Option (Grid 12) := box12133_12_gram250_leftRows.map Grid.ofRows
private theorem box12133_12_gram250_left_eq : splitChild? row12133Orientation.signs box12133_12_gram250_run0 0 0 1 8 (186348308375781) false = box12133_12_gram250_left := by decide +kernel

private def box12133_12_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram250_run0 0 0 1 8 (186348308375781) true).map Grid.toRows)
private def box12133_12_gram250_right : Option (Grid 12) := box12133_12_gram250_rightRows.map Grid.ofRows
private theorem box12133_12_gram250_right_eq : splitChild? row12133Orientation.signs box12133_12_gram250_run0 0 0 1 8 (186348308375781) true = box12133_12_gram250_right := by decide +kernel

private def box12133_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram250_left.bind (run row12133Orientation.signs 7 0xba85b580b08440314381a8418031))).map Grid.toRows)
private def box12133_12_gram251_run0 : Option (Grid 12) := box12133_12_gram251_run0Rows.map Grid.ofRows
private theorem box12133_12_gram251_run0_eq : (box12133_12_gram250_left.bind (run row12133Orientation.signs 7 0xba85b580b08440314381a8418031)) = box12133_12_gram251_run0 := by decide +kernel

private theorem box12133_12_gram251_run : box12133_12_gram250_left.bind (run row12133Orientation.signs 7 0xba85b580b08440314381a8418031) = box12133_12_gram251_run0 :=
  box12133_12_gram251_run0_eq

private def box12133_12_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram251_run0 0 0 4 8 (85097288836062) false).map Grid.toRows)
private def box12133_12_gram251_left : Option (Grid 12) := box12133_12_gram251_leftRows.map Grid.ofRows
private theorem box12133_12_gram251_left_eq : splitChild? row12133Orientation.signs box12133_12_gram251_run0 0 0 4 8 (85097288836062) false = box12133_12_gram251_left := by decide +kernel

private def box12133_12_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram251_run0 0 0 4 8 (85097288836062) true).map Grid.toRows)
private def box12133_12_gram251_right : Option (Grid 12) := box12133_12_gram251_rightRows.map Grid.ofRows
private theorem box12133_12_gram251_right_eq : splitChild? row12133Orientation.signs box12133_12_gram251_run0 0 0 4 8 (85097288836062) true = box12133_12_gram251_right := by decide +kernel

private def box12133_12_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram251_left.bind (run row12133Orientation.signs 10 0xba85a8b4b5a4ba4154b8b498ba85b1a4b184a841))).map Grid.toRows)
private def box12133_12_gram252_run0 : Option (Grid 12) := box12133_12_gram252_run0Rows.map Grid.ofRows
private theorem box12133_12_gram252_run0_eq : (box12133_12_gram251_left.bind (run row12133Orientation.signs 10 0xba85a8b4b5a4ba4154b8b498ba85b1a4b184a841)) = box12133_12_gram252_run0 := by decide +kernel

private theorem box12133_12_gram252_run : box12133_12_gram251_left.bind (run row12133Orientation.signs 10 0xba85a8b4b5a4ba4154b8b498ba85b1a4b184a841) = box12133_12_gram252_run0 :=
  box12133_12_gram252_run0_eq

def box12133_12_gram252 : Tree 12 := .close 10 0xba85a8b4b5a4ba4154b8b498ba85b1a4b184a841
private theorem box12133_12_gram252_checked : box12133_12_gram252.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram251_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram252_run (by decide +kernel)

private def box12133_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram251_right.bind (run row12133Orientation.signs 5 0xb1a4b498b198ba85a841))).map Grid.toRows)
private def box12133_12_gram253_run0 : Option (Grid 12) := box12133_12_gram253_run0Rows.map Grid.ofRows
private theorem box12133_12_gram253_run0_eq : (box12133_12_gram251_right.bind (run row12133Orientation.signs 5 0xb1a4b498b198ba85a841)) = box12133_12_gram253_run0 := by decide +kernel

private theorem box12133_12_gram253_run : box12133_12_gram251_right.bind (run row12133Orientation.signs 5 0xb1a4b498b198ba85a841) = box12133_12_gram253_run0 :=
  box12133_12_gram253_run0_eq

def box12133_12_gram253 : Tree 12 := .close 5 0xb1a4b498b198ba85a841
private theorem box12133_12_gram253_checked : box12133_12_gram253.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram251_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram253_run (by decide +kernel)

def box12133_12_gram251 : Tree 12 := .split 7 0xba85b580b08440314381a8418031 4 8 (85097288836062) box12133_12_gram252 box12133_12_gram253
private theorem box12133_12_gram251_checked : box12133_12_gram251.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram250_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram251_run box12133_12_gram251_left_eq box12133_12_gram251_right_eq box12133_12_gram252_checked box12133_12_gram253_checked

private def box12133_12_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram250_right.bind (run row12133Orientation.signs 18 0x915454a1519891a4a95151a454b8b580b0434031b38443b1b1985198b384918443818031))).map Grid.toRows)
private def box12133_12_gram254_run0 : Option (Grid 12) := box12133_12_gram254_run0Rows.map Grid.ofRows
private theorem box12133_12_gram254_run0_eq : (box12133_12_gram250_right.bind (run row12133Orientation.signs 18 0x915454a1519891a4a95151a454b8b580b0434031b38443b1b1985198b384918443818031)) = box12133_12_gram254_run0 := by decide +kernel

private theorem box12133_12_gram254_run : box12133_12_gram250_right.bind (run row12133Orientation.signs 18 0x915454a1519891a4a95151a454b8b580b0434031b38443b1b1985198b384918443818031) = box12133_12_gram254_run0 :=
  box12133_12_gram254_run0_eq

def box12133_12_gram254 : Tree 12 := .close 18 0x915454a1519891a4a95151a454b8b580b0434031b38443b1b1985198b384918443818031
private theorem box12133_12_gram254_checked : box12133_12_gram254.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram250_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram254_run (by decide +kernel)

def box12133_12_gram250 : Tree 12 := .split 2 0xba94a941 1 8 (186348308375781) box12133_12_gram251 box12133_12_gram254
private theorem box12133_12_gram250_checked : box12133_12_gram250.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram242_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram250_run box12133_12_gram250_left_eq box12133_12_gram250_right_eq box12133_12_gram251_checked box12133_12_gram254_checked

def box12133_12_gram242 : Tree 12 := .split 2 0xb4989184 1 10 (94839057151026) box12133_12_gram243 box12133_12_gram250
private theorem box12133_12_gram242_checked : box12133_12_gram242.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram234_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram242_run box12133_12_gram242_left_eq box12133_12_gram242_right_eq box12133_12_gram243_checked box12133_12_gram250_checked

def box12133_12_gram234 : Tree 12 := .split 1 0x8431 4 8 (67882384651564) box12133_12_gram235 box12133_12_gram242
theorem box12133_12_gram234_checked : box12133_12_gram234.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram190_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram234_run box12133_12_gram234_left_eq box12133_12_gram234_right_eq box12133_12_gram235_checked box12133_12_gram242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

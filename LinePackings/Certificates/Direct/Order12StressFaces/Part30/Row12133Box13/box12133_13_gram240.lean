module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_13_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram196_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_13_gram240_run0 : Option (Grid 12) := box12133_13_gram240_run0Rows.map Grid.ofRows
private theorem box12133_13_gram240_run0_eq : (box12133_13_gram196_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_13_gram240_run0 := by decide +kernel

private theorem box12133_13_gram240_run : box12133_13_gram196_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_13_gram240_run0 :=
  box12133_13_gram240_run0_eq

private def box12133_13_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram240_run0 0 0 4 8 (68705863455967) false).map Grid.toRows)
private def box12133_13_gram240_left : Option (Grid 12) := box12133_13_gram240_leftRows.map Grid.ofRows
private theorem box12133_13_gram240_left_eq : splitChild? row12133Orientation.signs box12133_13_gram240_run0 0 0 4 8 (68705863455967) false = box12133_13_gram240_left := by decide +kernel

private def box12133_13_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram240_run0 0 0 4 8 (68705863455967) true).map Grid.toRows)
private def box12133_13_gram240_right : Option (Grid 12) := box12133_13_gram240_rightRows.map Grid.ofRows
private theorem box12133_13_gram240_right_eq : splitChild? row12133Orientation.signs box12133_13_gram240_run0 0 0 4 8 (68705863455967) true = box12133_13_gram240_right := by decide +kernel

private def box12133_13_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram240_left.bind (run row12133Orientation.signs 9 0xb580b0318031b19881434381918481434381))).map Grid.toRows)
private def box12133_13_gram241_run0 : Option (Grid 12) := box12133_13_gram241_run0Rows.map Grid.ofRows
private theorem box12133_13_gram241_run0_eq : (box12133_13_gram240_left.bind (run row12133Orientation.signs 9 0xb580b0318031b19881434381918481434381)) = box12133_13_gram241_run0 := by decide +kernel

private theorem box12133_13_gram241_run : box12133_13_gram240_left.bind (run row12133Orientation.signs 9 0xb580b0318031b19881434381918481434381) = box12133_13_gram241_run0 :=
  box12133_13_gram241_run0_eq

private def box12133_13_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram241_run0 0 0 1 10 (95661427252294) false).map Grid.toRows)
private def box12133_13_gram241_left : Option (Grid 12) := box12133_13_gram241_leftRows.map Grid.ofRows
private theorem box12133_13_gram241_left_eq : splitChild? row12133Orientation.signs box12133_13_gram241_run0 0 0 1 10 (95661427252294) false = box12133_13_gram241_left := by decide +kernel

private def box12133_13_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram241_run0 0 0 1 10 (95661427252294) true).map Grid.toRows)
private def box12133_13_gram241_right : Option (Grid 12) := box12133_13_gram241_rightRows.map Grid.ofRows
private theorem box12133_13_gram241_right_eq : splitChild? row12133Orientation.signs box12133_13_gram241_run0 0 0 1 10 (95661427252294) true = box12133_13_gram241_right := by decide +kernel

private theorem box12133_13_gram242_run : box12133_13_gram241_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram241_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram241_left

private def box12133_13_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram241_left 0 0 4 8 (51505009467393) false).map Grid.toRows)
private def box12133_13_gram242_left : Option (Grid 12) := box12133_13_gram242_leftRows.map Grid.ofRows
private theorem box12133_13_gram242_left_eq : splitChild? row12133Orientation.signs box12133_13_gram241_left 0 0 4 8 (51505009467393) false = box12133_13_gram242_left := by decide +kernel

private def box12133_13_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram241_left 0 0 4 8 (51505009467393) true).map Grid.toRows)
private def box12133_13_gram242_right : Option (Grid 12) := box12133_13_gram242_rightRows.map Grid.ofRows
private theorem box12133_13_gram242_right_eq : splitChild? row12133Orientation.signs box12133_13_gram241_left 0 0 4 8 (51505009467393) true = box12133_13_gram242_right := by decide +kernel

private def box12133_13_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram242_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184))).map Grid.toRows)
private def box12133_13_gram243_run0 : Option (Grid 12) := box12133_13_gram243_run0Rows.map Grid.ofRows
private theorem box12133_13_gram243_run0_eq : (box12133_13_gram242_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184)) = box12133_13_gram243_run0 := by decide +kernel

private theorem box12133_13_gram243_run : box12133_13_gram242_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184) = box12133_13_gram243_run0 :=
  box12133_13_gram243_run0_eq

def box12133_13_gram243 : Tree 12 := .close 7 0x805151a951a4a94154b8b4989184
private theorem box12133_13_gram243_checked : box12133_13_gram243.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram242_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram243_run (by decide +kernel)

private def box12133_13_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram242_right.bind (run row12133Orientation.signs 16 0x51a4518354b85398938443b1b5a1ba41ba8551a4ba84b1845183a84154b8b498))).map Grid.toRows)
private def box12133_13_gram244_run0 : Option (Grid 12) := box12133_13_gram244_run0Rows.map Grid.ofRows
private theorem box12133_13_gram244_run0_eq : (box12133_13_gram242_right.bind (run row12133Orientation.signs 16 0x51a4518354b85398938443b1b5a1ba41ba8551a4ba84b1845183a84154b8b498)) = box12133_13_gram244_run0 := by decide +kernel

private theorem box12133_13_gram244_run : box12133_13_gram242_right.bind (run row12133Orientation.signs 16 0x51a4518354b85398938443b1b5a1ba41ba8551a4ba84b1845183a84154b8b498) = box12133_13_gram244_run0 :=
  box12133_13_gram244_run0_eq

def box12133_13_gram244 : Tree 12 := .close 16 0x51a4518354b85398938443b1b5a1ba41ba8551a4ba84b1845183a84154b8b498
private theorem box12133_13_gram244_checked : box12133_13_gram244.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram242_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram244_run (by decide +kernel)

def box12133_13_gram242 : Tree 12 := .split 0 0x0 4 8 (51505009467393) box12133_13_gram243 box12133_13_gram244
private theorem box12133_13_gram242_checked : box12133_13_gram242.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram241_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram242_run box12133_13_gram242_left_eq box12133_13_gram242_right_eq box12133_13_gram243_checked box12133_13_gram244_checked

private theorem box12133_13_gram245_run : box12133_13_gram241_right.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram241_right :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram241_right

private def box12133_13_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram241_right 0 0 4 8 (51505009467393) false).map Grid.toRows)
private def box12133_13_gram245_left : Option (Grid 12) := box12133_13_gram245_leftRows.map Grid.ofRows
private theorem box12133_13_gram245_left_eq : splitChild? row12133Orientation.signs box12133_13_gram241_right 0 0 4 8 (51505009467393) false = box12133_13_gram245_left := by decide +kernel

private def box12133_13_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram241_right 0 0 4 8 (51505009467393) true).map Grid.toRows)
private def box12133_13_gram245_right : Option (Grid 12) := box12133_13_gram245_rightRows.map Grid.ofRows
private theorem box12133_13_gram245_right_eq : splitChild? row12133Orientation.signs box12133_13_gram241_right 0 0 4 8 (51505009467393) true = box12133_13_gram245_right := by decide +kernel

private def box12133_13_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram245_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_13_gram246_run0 : Option (Grid 12) := box12133_13_gram246_run0Rows.map Grid.ofRows
private theorem box12133_13_gram246_run0_eq : (box12133_13_gram245_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_13_gram246_run0 := by decide +kernel

private theorem box12133_13_gram246_run : box12133_13_gram245_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_13_gram246_run0 :=
  box12133_13_gram246_run0_eq

def box12133_13_gram246 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_13_gram246_checked : box12133_13_gram246.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram245_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram246_run (by decide +kernel)

private def box12133_13_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram245_right.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b8b498))).map Grid.toRows)
private def box12133_13_gram247_run0 : Option (Grid 12) := box12133_13_gram247_run0Rows.map Grid.ofRows
private theorem box12133_13_gram247_run0_eq : (box12133_13_gram245_right.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b8b498)) = box12133_13_gram247_run0 := by decide +kernel

private theorem box12133_13_gram247_run : box12133_13_gram245_right.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b8b498) = box12133_13_gram247_run0 :=
  box12133_13_gram247_run0_eq

def box12133_13_gram247 : Tree 12 := .close 6 0x805151a951a4a94154b8b498
private theorem box12133_13_gram247_checked : box12133_13_gram247.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram245_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram247_run (by decide +kernel)

def box12133_13_gram245 : Tree 12 := .split 0 0x0 4 8 (51505009467393) box12133_13_gram246 box12133_13_gram247
private theorem box12133_13_gram245_checked : box12133_13_gram245.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram241_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram245_run box12133_13_gram245_left_eq box12133_13_gram245_right_eq box12133_13_gram246_checked box12133_13_gram247_checked

def box12133_13_gram241 : Tree 12 := .split 9 0xb580b0318031b19881434381918481434381 1 10 (95661427252294) box12133_13_gram242 box12133_13_gram245
private theorem box12133_13_gram241_checked : box12133_13_gram241.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram240_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram241_run box12133_13_gram241_left_eq box12133_13_gram241_right_eq box12133_13_gram242_checked box12133_13_gram245_checked

private def box12133_13_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram240_right.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_13_gram248_run0 : Option (Grid 12) := box12133_13_gram248_run0Rows.map Grid.ofRows
private theorem box12133_13_gram248_run0_eq : (box12133_13_gram240_right.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_13_gram248_run0 := by decide +kernel

private theorem box12133_13_gram248_run : box12133_13_gram240_right.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_13_gram248_run0 :=
  box12133_13_gram248_run0_eq

private def box12133_13_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram248_run0 0 0 1 10 (95661427252294) false).map Grid.toRows)
private def box12133_13_gram248_left : Option (Grid 12) := box12133_13_gram248_leftRows.map Grid.ofRows
private theorem box12133_13_gram248_left_eq : splitChild? row12133Orientation.signs box12133_13_gram248_run0 0 0 1 10 (95661427252294) false = box12133_13_gram248_left := by decide +kernel

private def box12133_13_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram248_run0 0 0 1 10 (95661427252294) true).map Grid.toRows)
private def box12133_13_gram248_right : Option (Grid 12) := box12133_13_gram248_rightRows.map Grid.ofRows
private theorem box12133_13_gram248_right_eq : splitChild? row12133Orientation.signs box12133_13_gram248_run0 0 0 1 10 (95661427252294) true = box12133_13_gram248_right := by decide +kernel

private theorem box12133_13_gram249_run : box12133_13_gram248_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram248_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram248_left

private def box12133_13_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram248_left 0 0 1 8 (186800457873884) false).map Grid.toRows)
private def box12133_13_gram249_left : Option (Grid 12) := box12133_13_gram249_leftRows.map Grid.ofRows
private theorem box12133_13_gram249_left_eq : splitChild? row12133Orientation.signs box12133_13_gram248_left 0 0 1 8 (186800457873884) false = box12133_13_gram249_left := by decide +kernel

private def box12133_13_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram248_left 0 0 1 8 (186800457873884) true).map Grid.toRows)
private def box12133_13_gram249_right : Option (Grid 12) := box12133_13_gram249_rightRows.map Grid.ofRows
private theorem box12133_13_gram249_right_eq : splitChild? row12133Orientation.signs box12133_13_gram248_left 0 0 1 8 (186800457873884) true = box12133_13_gram249_right := by decide +kernel

private def box12133_13_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram249_left.bind (run row12133Orientation.signs 6 0xb580b0844031ba8443818031))).map Grid.toRows)
private def box12133_13_gram250_run0 : Option (Grid 12) := box12133_13_gram250_run0Rows.map Grid.ofRows
private theorem box12133_13_gram250_run0_eq : (box12133_13_gram249_left.bind (run row12133Orientation.signs 6 0xb580b0844031ba8443818031)) = box12133_13_gram250_run0 := by decide +kernel

private theorem box12133_13_gram250_run : box12133_13_gram249_left.bind (run row12133Orientation.signs 6 0xb580b0844031ba8443818031) = box12133_13_gram250_run0 :=
  box12133_13_gram250_run0_eq

private def box12133_13_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram250_run0 0 0 4 8 (85906717444540) false).map Grid.toRows)
private def box12133_13_gram250_left : Option (Grid 12) := box12133_13_gram250_leftRows.map Grid.ofRows
private theorem box12133_13_gram250_left_eq : splitChild? row12133Orientation.signs box12133_13_gram250_run0 0 0 4 8 (85906717444540) false = box12133_13_gram250_left := by decide +kernel

private def box12133_13_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram250_run0 0 0 4 8 (85906717444540) true).map Grid.toRows)
private def box12133_13_gram250_right : Option (Grid 12) := box12133_13_gram250_rightRows.map Grid.ofRows
private theorem box12133_13_gram250_right_eq : splitChild? row12133Orientation.signs box12133_13_gram250_run0 0 0 4 8 (85906717444540) true = box12133_13_gram250_right := by decide +kernel

private def box12133_13_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram250_left.bind (run row12133Orientation.signs 25 0xba51ba4151bab1a5ba85b1a451a45183b5a1ba4154b85398ba85b1a451a49384b1845183b58054b8b498ba85b0844081a841))).map Grid.toRows)
private def box12133_13_gram251_run0 : Option (Grid 12) := box12133_13_gram251_run0Rows.map Grid.ofRows
private theorem box12133_13_gram251_run0_eq : (box12133_13_gram250_left.bind (run row12133Orientation.signs 25 0xba51ba4151bab1a5ba85b1a451a45183b5a1ba4154b85398ba85b1a451a49384b1845183b58054b8b498ba85b0844081a841)) = box12133_13_gram251_run0 := by decide +kernel

private theorem box12133_13_gram251_run : box12133_13_gram250_left.bind (run row12133Orientation.signs 25 0xba51ba4151bab1a5ba85b1a451a45183b5a1ba4154b85398ba85b1a451a49384b1845183b58054b8b498ba85b0844081a841) = box12133_13_gram251_run0 :=
  box12133_13_gram251_run0_eq

def box12133_13_gram251 : Tree 12 := .close 25 0xba51ba4151bab1a5ba85b1a451a45183b5a1ba4154b85398ba85b1a451a49384b1845183b58054b8b498ba85b0844081a841
private theorem box12133_13_gram251_checked : box12133_13_gram251.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram250_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram251_run (by decide +kernel)

private def box12133_13_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram250_right.bind (run row12133Orientation.signs 25 0xb1a5a1b451a4ba4154b8ba85b1a4a8b1b5a1ba41ba85a8b4b1a45183b580b4985398b198ba8593849184b08443814081a841))).map Grid.toRows)
private def box12133_13_gram252_run0 : Option (Grid 12) := box12133_13_gram252_run0Rows.map Grid.ofRows
private theorem box12133_13_gram252_run0_eq : (box12133_13_gram250_right.bind (run row12133Orientation.signs 25 0xb1a5a1b451a4ba4154b8ba85b1a4a8b1b5a1ba41ba85a8b4b1a45183b580b4985398b198ba8593849184b08443814081a841)) = box12133_13_gram252_run0 := by decide +kernel

private theorem box12133_13_gram252_run : box12133_13_gram250_right.bind (run row12133Orientation.signs 25 0xb1a5a1b451a4ba4154b8ba85b1a4a8b1b5a1ba41ba85a8b4b1a45183b580b4985398b198ba8593849184b08443814081a841) = box12133_13_gram252_run0 :=
  box12133_13_gram252_run0_eq

def box12133_13_gram252 : Tree 12 := .close 25 0xb1a5a1b451a4ba4154b8ba85b1a4a8b1b5a1ba41ba85a8b4b1a45183b580b4985398b198ba8593849184b08443814081a841
private theorem box12133_13_gram252_checked : box12133_13_gram252.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram250_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram252_run (by decide +kernel)

def box12133_13_gram250 : Tree 12 := .split 6 0xb580b0844031ba8443818031 4 8 (85906717444540) box12133_13_gram251 box12133_13_gram252
private theorem box12133_13_gram250_checked : box12133_13_gram250.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram249_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram250_run box12133_13_gram250_left_eq box12133_13_gram250_right_eq box12133_13_gram251_checked box12133_13_gram252_checked

private def box12133_13_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram249_right.bind (run row12133Orientation.signs 19 0xb58051a4b043403154b8b38443b1b580ba94b384b08443b1a9414031b1989184408343818031))).map Grid.toRows)
private def box12133_13_gram253_run0 : Option (Grid 12) := box12133_13_gram253_run0Rows.map Grid.ofRows
private theorem box12133_13_gram253_run0_eq : (box12133_13_gram249_right.bind (run row12133Orientation.signs 19 0xb58051a4b043403154b8b38443b1b580ba94b384b08443b1a9414031b1989184408343818031)) = box12133_13_gram253_run0 := by decide +kernel

private theorem box12133_13_gram253_run : box12133_13_gram249_right.bind (run row12133Orientation.signs 19 0xb58051a4b043403154b8b38443b1b580ba94b384b08443b1a9414031b1989184408343818031) = box12133_13_gram253_run0 :=
  box12133_13_gram253_run0_eq

private def box12133_13_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram253_run0 0 0 4 8 (85906717444540) false).map Grid.toRows)
private def box12133_13_gram253_left : Option (Grid 12) := box12133_13_gram253_leftRows.map Grid.ofRows
private theorem box12133_13_gram253_left_eq : splitChild? row12133Orientation.signs box12133_13_gram253_run0 0 0 4 8 (85906717444540) false = box12133_13_gram253_left := by decide +kernel

private def box12133_13_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram253_run0 0 0 4 8 (85906717444540) true).map Grid.toRows)
private def box12133_13_gram253_right : Option (Grid 12) := box12133_13_gram253_rightRows.map Grid.ofRows
private theorem box12133_13_gram253_right_eq : splitChild? row12133Orientation.signs box12133_13_gram253_run0 0 0 4 8 (85906717444540) true = box12133_13_gram253_right := by decide +kernel

private def box12133_13_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram253_left.bind (run row12133Orientation.signs 14 0xb1a5ba85b1a451a4ba41a84154b8b498b1985198ba8591848143a841))).map Grid.toRows)
private def box12133_13_gram254_run0 : Option (Grid 12) := box12133_13_gram254_run0Rows.map Grid.ofRows
private theorem box12133_13_gram254_run0_eq : (box12133_13_gram253_left.bind (run row12133Orientation.signs 14 0xb1a5ba85b1a451a4ba41a84154b8b498b1985198ba8591848143a841)) = box12133_13_gram254_run0 := by decide +kernel

private theorem box12133_13_gram254_run : box12133_13_gram253_left.bind (run row12133Orientation.signs 14 0xb1a5ba85b1a451a4ba41a84154b8b498b1985198ba8591848143a841) = box12133_13_gram254_run0 :=
  box12133_13_gram254_run0_eq

def box12133_13_gram254 : Tree 12 := .close 14 0xb1a5ba85b1a451a4ba41a84154b8b498b1985198ba8591848143a841
private theorem box12133_13_gram254_checked : box12133_13_gram254.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram253_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram254_run (by decide +kernel)

private def box12133_13_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram253_right.bind (run row12133Orientation.signs 18 0xb894b4a1b198ba85a8b4a1b481b4b1a4b5a1ba41b580b498b1985198ba859184b084a841))).map Grid.toRows)
private def box12133_13_gram255_run0 : Option (Grid 12) := box12133_13_gram255_run0Rows.map Grid.ofRows
private theorem box12133_13_gram255_run0_eq : (box12133_13_gram253_right.bind (run row12133Orientation.signs 18 0xb894b4a1b198ba85a8b4a1b481b4b1a4b5a1ba41b580b498b1985198ba859184b084a841)) = box12133_13_gram255_run0 := by decide +kernel

private theorem box12133_13_gram255_run : box12133_13_gram253_right.bind (run row12133Orientation.signs 18 0xb894b4a1b198ba85a8b4a1b481b4b1a4b5a1ba41b580b498b1985198ba859184b084a841) = box12133_13_gram255_run0 :=
  box12133_13_gram255_run0_eq

def box12133_13_gram255 : Tree 12 := .close 18 0xb894b4a1b198ba85a8b4a1b481b4b1a4b5a1ba41b580b498b1985198ba859184b084a841
private theorem box12133_13_gram255_checked : box12133_13_gram255.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram253_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram255_run (by decide +kernel)

def box12133_13_gram253 : Tree 12 := .split 19 0xb58051a4b043403154b8b38443b1b580ba94b384b08443b1a9414031b1989184408343818031 4 8 (85906717444540) box12133_13_gram254 box12133_13_gram255
private theorem box12133_13_gram253_checked : box12133_13_gram253.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram249_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram253_run box12133_13_gram253_left_eq box12133_13_gram253_right_eq box12133_13_gram254_checked box12133_13_gram255_checked

def box12133_13_gram249 : Tree 12 := .split 0 0x0 1 8 (186800457873884) box12133_13_gram250 box12133_13_gram253
private theorem box12133_13_gram249_checked : box12133_13_gram249.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram248_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram249_run box12133_13_gram249_left_eq box12133_13_gram249_right_eq box12133_13_gram250_checked box12133_13_gram253_checked

private def box12133_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram248_right.bind (run row12133Orientation.signs 2 0xba94a941))).map Grid.toRows)
private def box12133_13_gram256_run0 : Option (Grid 12) := box12133_13_gram256_run0Rows.map Grid.ofRows
private theorem box12133_13_gram256_run0_eq : (box12133_13_gram248_right.bind (run row12133Orientation.signs 2 0xba94a941)) = box12133_13_gram256_run0 := by decide +kernel

private theorem box12133_13_gram256_run : box12133_13_gram248_right.bind (run row12133Orientation.signs 2 0xba94a941) = box12133_13_gram256_run0 :=
  box12133_13_gram256_run0_eq

private def box12133_13_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram256_run0 0 0 1 8 (186800457873884) false).map Grid.toRows)
private def box12133_13_gram256_left : Option (Grid 12) := box12133_13_gram256_leftRows.map Grid.ofRows
private theorem box12133_13_gram256_left_eq : splitChild? row12133Orientation.signs box12133_13_gram256_run0 0 0 1 8 (186800457873884) false = box12133_13_gram256_left := by decide +kernel

private def box12133_13_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram256_run0 0 0 1 8 (186800457873884) true).map Grid.toRows)
private def box12133_13_gram256_right : Option (Grid 12) := box12133_13_gram256_rightRows.map Grid.ofRows
private theorem box12133_13_gram256_right_eq : splitChild? row12133Orientation.signs box12133_13_gram256_run0 0 0 1 8 (186800457873884) true = box12133_13_gram256_right := by decide +kernel

private def box12133_13_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram256_left.bind (run row12133Orientation.signs 5 0xb1a4b580b08440818031))).map Grid.toRows)
private def box12133_13_gram257_run0 : Option (Grid 12) := box12133_13_gram257_run0Rows.map Grid.ofRows
private theorem box12133_13_gram257_run0_eq : (box12133_13_gram256_left.bind (run row12133Orientation.signs 5 0xb1a4b580b08440818031)) = box12133_13_gram257_run0 := by decide +kernel

private theorem box12133_13_gram257_run : box12133_13_gram256_left.bind (run row12133Orientation.signs 5 0xb1a4b580b08440818031) = box12133_13_gram257_run0 :=
  box12133_13_gram257_run0_eq

private def box12133_13_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram257_run0 0 0 4 8 (85906717444540) false).map Grid.toRows)
private def box12133_13_gram257_left : Option (Grid 12) := box12133_13_gram257_leftRows.map Grid.ofRows
private theorem box12133_13_gram257_left_eq : splitChild? row12133Orientation.signs box12133_13_gram257_run0 0 0 4 8 (85906717444540) false = box12133_13_gram257_left := by decide +kernel

private def box12133_13_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram257_run0 0 0 4 8 (85906717444540) true).map Grid.toRows)
private def box12133_13_gram257_right : Option (Grid 12) := box12133_13_gram257_rightRows.map Grid.ofRows
private theorem box12133_13_gram257_right_eq : splitChild? row12133Orientation.signs box12133_13_gram257_run0 0 0 4 8 (85906717444540) true = box12133_13_gram257_right := by decide +kernel

private def box12133_13_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram257_left.bind (run row12133Orientation.signs 12 0xb1a5a1b4b5a4b1a451a45183ba4154b8b498ba85b184a841))).map Grid.toRows)
private def box12133_13_gram258_run0 : Option (Grid 12) := box12133_13_gram258_run0Rows.map Grid.ofRows
private theorem box12133_13_gram258_run0_eq : (box12133_13_gram257_left.bind (run row12133Orientation.signs 12 0xb1a5a1b4b5a4b1a451a45183ba4154b8b498ba85b184a841)) = box12133_13_gram258_run0 := by decide +kernel

private theorem box12133_13_gram258_run : box12133_13_gram257_left.bind (run row12133Orientation.signs 12 0xb1a5a1b4b5a4b1a451a45183ba4154b8b498ba85b184a841) = box12133_13_gram258_run0 :=
  box12133_13_gram258_run0_eq

def box12133_13_gram258 : Tree 12 := .close 12 0xb1a5a1b4b5a4b1a451a45183ba4154b8b498ba85b184a841
private theorem box12133_13_gram258_checked : box12133_13_gram258.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram257_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram258_run (by decide +kernel)

private def box12133_13_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram257_right.bind (run row12133Orientation.signs 6 0xb1a4b498b198ba859184a841))).map Grid.toRows)
private def box12133_13_gram259_run0 : Option (Grid 12) := box12133_13_gram259_run0Rows.map Grid.ofRows
private theorem box12133_13_gram259_run0_eq : (box12133_13_gram257_right.bind (run row12133Orientation.signs 6 0xb1a4b498b198ba859184a841)) = box12133_13_gram259_run0 := by decide +kernel

private theorem box12133_13_gram259_run : box12133_13_gram257_right.bind (run row12133Orientation.signs 6 0xb1a4b498b198ba859184a841) = box12133_13_gram259_run0 :=
  box12133_13_gram259_run0_eq

def box12133_13_gram259 : Tree 12 := .close 6 0xb1a4b498b198ba859184a841
private theorem box12133_13_gram259_checked : box12133_13_gram259.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram257_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram259_run (by decide +kernel)

def box12133_13_gram257 : Tree 12 := .split 5 0xb1a4b580b08440818031 4 8 (85906717444540) box12133_13_gram258 box12133_13_gram259
private theorem box12133_13_gram257_checked : box12133_13_gram257.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram256_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram257_run box12133_13_gram257_left_eq box12133_13_gram257_right_eq box12133_13_gram258_checked box12133_13_gram259_checked

private def box12133_13_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram256_right.bind (run row12133Orientation.signs 29 0x51a4519454a154b8519891a4a951b54151a454a154b851a4b58054b8b0434031b580b384b04343b14031b38443b1b1985198b384918443818031))).map Grid.toRows)
private def box12133_13_gram260_run0 : Option (Grid 12) := box12133_13_gram260_run0Rows.map Grid.ofRows
private theorem box12133_13_gram260_run0_eq : (box12133_13_gram256_right.bind (run row12133Orientation.signs 29 0x51a4519454a154b8519891a4a951b54151a454a154b851a4b58054b8b0434031b580b384b04343b14031b38443b1b1985198b384918443818031)) = box12133_13_gram260_run0 := by decide +kernel

private theorem box12133_13_gram260_run : box12133_13_gram256_right.bind (run row12133Orientation.signs 29 0x51a4519454a154b8519891a4a951b54151a454a154b851a4b58054b8b0434031b580b384b04343b14031b38443b1b1985198b384918443818031) = box12133_13_gram260_run0 :=
  box12133_13_gram260_run0_eq

def box12133_13_gram260 : Tree 12 := .close 29 0x51a4519454a154b8519891a4a951b54151a454a154b851a4b58054b8b0434031b580b384b04343b14031b38443b1b1985198b384918443818031
private theorem box12133_13_gram260_checked : box12133_13_gram260.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram256_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram260_run (by decide +kernel)

def box12133_13_gram256 : Tree 12 := .split 2 0xba94a941 1 8 (186800457873884) box12133_13_gram257 box12133_13_gram260
private theorem box12133_13_gram256_checked : box12133_13_gram256.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram248_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram256_run box12133_13_gram256_left_eq box12133_13_gram256_right_eq box12133_13_gram257_checked box12133_13_gram260_checked

def box12133_13_gram248 : Tree 12 := .split 2 0xb4989184 1 10 (95661427252294) box12133_13_gram249 box12133_13_gram256
private theorem box12133_13_gram248_checked : box12133_13_gram248.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram240_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram248_run box12133_13_gram248_left_eq box12133_13_gram248_right_eq box12133_13_gram249_checked box12133_13_gram256_checked

def box12133_13_gram240 : Tree 12 := .split 1 0x8431 4 8 (68705863455967) box12133_13_gram241 box12133_13_gram248
theorem box12133_13_gram240_checked : box12133_13_gram240.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram196_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram240_run box12133_13_gram240_left_eq box12133_13_gram240_right_eq box12133_13_gram241_checked box12133_13_gram248_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

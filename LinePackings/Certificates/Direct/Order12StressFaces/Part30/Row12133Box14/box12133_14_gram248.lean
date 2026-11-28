module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram204_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_14_gram248_run0 : Option (Grid 12) := box12133_14_gram248_run0Rows.map Grid.ofRows
private theorem box12133_14_gram248_run0_eq : (box12133_14_gram204_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_14_gram248_run0 := by decide +kernel

private theorem box12133_14_gram248_run : box12133_14_gram204_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_14_gram248_run0 :=
  box12133_14_gram248_run0_eq

private def box12133_14_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram248_run0 0 0 4 8 (69531806080851) false).map Grid.toRows)
private def box12133_14_gram248_left : Option (Grid 12) := box12133_14_gram248_leftRows.map Grid.ofRows
private theorem box12133_14_gram248_left_eq : splitChild? row12133Orientation.signs box12133_14_gram248_run0 0 0 4 8 (69531806080851) false = box12133_14_gram248_left := by decide +kernel

private def box12133_14_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram248_run0 0 0 4 8 (69531806080851) true).map Grid.toRows)
private def box12133_14_gram248_right : Option (Grid 12) := box12133_14_gram248_rightRows.map Grid.ofRows
private theorem box12133_14_gram248_right_eq : splitChild? row12133Orientation.signs box12133_14_gram248_run0 0 0 4 8 (69531806080851) true = box12133_14_gram248_right := by decide +kernel

private def box12133_14_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram248_left.bind (run row12133Orientation.signs 15 0xb580b0318031b1988143438181434381b18481434381b498918481434381))).map Grid.toRows)
private def box12133_14_gram249_run0 : Option (Grid 12) := box12133_14_gram249_run0Rows.map Grid.ofRows
private theorem box12133_14_gram249_run0_eq : (box12133_14_gram248_left.bind (run row12133Orientation.signs 15 0xb580b0318031b1988143438181434381b18481434381b498918481434381)) = box12133_14_gram249_run0 := by decide +kernel

private theorem box12133_14_gram249_run : box12133_14_gram248_left.bind (run row12133Orientation.signs 15 0xb580b0318031b1988143438181434381b18481434381b498918481434381) = box12133_14_gram249_run0 :=
  box12133_14_gram249_run0_eq

private def box12133_14_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram249_run0 0 0 1 10 (96485009565133) false).map Grid.toRows)
private def box12133_14_gram249_left : Option (Grid 12) := box12133_14_gram249_leftRows.map Grid.ofRows
private theorem box12133_14_gram249_left_eq : splitChild? row12133Orientation.signs box12133_14_gram249_run0 0 0 1 10 (96485009565133) false = box12133_14_gram249_left := by decide +kernel

private def box12133_14_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram249_run0 0 0 1 10 (96485009565133) true).map Grid.toRows)
private def box12133_14_gram249_right : Option (Grid 12) := box12133_14_gram249_rightRows.map Grid.ofRows
private theorem box12133_14_gram249_right_eq : splitChild? row12133Orientation.signs box12133_14_gram249_run0 0 0 1 10 (96485009565133) true = box12133_14_gram249_right := by decide +kernel

private theorem box12133_14_gram250_run : box12133_14_gram249_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram249_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram249_left

private def box12133_14_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram249_left 0 0 4 8 (52345657356925) false).map Grid.toRows)
private def box12133_14_gram250_left : Option (Grid 12) := box12133_14_gram250_leftRows.map Grid.ofRows
private theorem box12133_14_gram250_left_eq : splitChild? row12133Orientation.signs box12133_14_gram249_left 0 0 4 8 (52345657356925) false = box12133_14_gram250_left := by decide +kernel

private def box12133_14_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram249_left 0 0 4 8 (52345657356925) true).map Grid.toRows)
private def box12133_14_gram250_right : Option (Grid 12) := box12133_14_gram250_rightRows.map Grid.ofRows
private theorem box12133_14_gram250_right_eq : splitChild? row12133Orientation.signs box12133_14_gram249_left 0 0 4 8 (52345657356925) true = box12133_14_gram250_right := by decide +kernel

private def box12133_14_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram250_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184))).map Grid.toRows)
private def box12133_14_gram251_run0 : Option (Grid 12) := box12133_14_gram251_run0Rows.map Grid.ofRows
private theorem box12133_14_gram251_run0_eq : (box12133_14_gram250_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184)) = box12133_14_gram251_run0 := by decide +kernel

private theorem box12133_14_gram251_run : box12133_14_gram250_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184) = box12133_14_gram251_run0 :=
  box12133_14_gram251_run0_eq

def box12133_14_gram251 : Tree 12 := .close 6 0x805151a951a4a94154b89184
private theorem box12133_14_gram251_checked : box12133_14_gram251.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram250_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram251_run (by decide +kernel)

private def box12133_14_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram250_right.bind (run row12133Orientation.signs 16 0x51a4518354b85398938443b1b5a1ba41ba8551a4ba84b1845183a84154b8b498))).map Grid.toRows)
private def box12133_14_gram252_run0 : Option (Grid 12) := box12133_14_gram252_run0Rows.map Grid.ofRows
private theorem box12133_14_gram252_run0_eq : (box12133_14_gram250_right.bind (run row12133Orientation.signs 16 0x51a4518354b85398938443b1b5a1ba41ba8551a4ba84b1845183a84154b8b498)) = box12133_14_gram252_run0 := by decide +kernel

private theorem box12133_14_gram252_run : box12133_14_gram250_right.bind (run row12133Orientation.signs 16 0x51a4518354b85398938443b1b5a1ba41ba8551a4ba84b1845183a84154b8b498) = box12133_14_gram252_run0 :=
  box12133_14_gram252_run0_eq

def box12133_14_gram252 : Tree 12 := .close 16 0x51a4518354b85398938443b1b5a1ba41ba8551a4ba84b1845183a84154b8b498
private theorem box12133_14_gram252_checked : box12133_14_gram252.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram250_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram252_run (by decide +kernel)

def box12133_14_gram250 : Tree 12 := .split 0 0x0 4 8 (52345657356925) box12133_14_gram251 box12133_14_gram252
private theorem box12133_14_gram250_checked : box12133_14_gram250.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram249_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram250_run box12133_14_gram250_left_eq box12133_14_gram250_right_eq box12133_14_gram251_checked box12133_14_gram252_checked

private theorem box12133_14_gram253_run : box12133_14_gram249_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram249_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram249_right

private def box12133_14_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram249_right 0 0 4 8 (52345657356925) false).map Grid.toRows)
private def box12133_14_gram253_left : Option (Grid 12) := box12133_14_gram253_leftRows.map Grid.ofRows
private theorem box12133_14_gram253_left_eq : splitChild? row12133Orientation.signs box12133_14_gram249_right 0 0 4 8 (52345657356925) false = box12133_14_gram253_left := by decide +kernel

private def box12133_14_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram249_right 0 0 4 8 (52345657356925) true).map Grid.toRows)
private def box12133_14_gram253_right : Option (Grid 12) := box12133_14_gram253_rightRows.map Grid.ofRows
private theorem box12133_14_gram253_right_eq : splitChild? row12133Orientation.signs box12133_14_gram249_right 0 0 4 8 (52345657356925) true = box12133_14_gram253_right := by decide +kernel

private def box12133_14_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram253_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_14_gram254_run0 : Option (Grid 12) := box12133_14_gram254_run0Rows.map Grid.ofRows
private theorem box12133_14_gram254_run0_eq : (box12133_14_gram253_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_14_gram254_run0 := by decide +kernel

private theorem box12133_14_gram254_run : box12133_14_gram253_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_14_gram254_run0 :=
  box12133_14_gram254_run0_eq

def box12133_14_gram254 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_14_gram254_checked : box12133_14_gram254.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram253_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram254_run (by decide +kernel)

private def box12133_14_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram253_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_14_gram255_run0 : Option (Grid 12) := box12133_14_gram255_run0Rows.map Grid.ofRows
private theorem box12133_14_gram255_run0_eq : (box12133_14_gram253_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_14_gram255_run0 := by decide +kernel

private theorem box12133_14_gram255_run : box12133_14_gram253_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_14_gram255_run0 :=
  box12133_14_gram255_run0_eq

def box12133_14_gram255 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_14_gram255_checked : box12133_14_gram255.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram253_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram255_run (by decide +kernel)

def box12133_14_gram253 : Tree 12 := .split 0 0x0 4 8 (52345657356925) box12133_14_gram254 box12133_14_gram255
private theorem box12133_14_gram253_checked : box12133_14_gram253.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram249_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram253_run box12133_14_gram253_left_eq box12133_14_gram253_right_eq box12133_14_gram254_checked box12133_14_gram255_checked

def box12133_14_gram249 : Tree 12 := .split 15 0xb580b0318031b1988143438181434381b18481434381b498918481434381 1 10 (96485009565133) box12133_14_gram250 box12133_14_gram253
private theorem box12133_14_gram249_checked : box12133_14_gram249.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram248_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram249_run box12133_14_gram249_left_eq box12133_14_gram249_right_eq box12133_14_gram250_checked box12133_14_gram253_checked

private def box12133_14_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram248_right.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_14_gram256_run0 : Option (Grid 12) := box12133_14_gram256_run0Rows.map Grid.ofRows
private theorem box12133_14_gram256_run0_eq : (box12133_14_gram248_right.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_14_gram256_run0 := by decide +kernel

private theorem box12133_14_gram256_run : box12133_14_gram248_right.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_14_gram256_run0 :=
  box12133_14_gram256_run0_eq

private def box12133_14_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram256_run0 0 0 1 10 (96485009565133) false).map Grid.toRows)
private def box12133_14_gram256_left : Option (Grid 12) := box12133_14_gram256_leftRows.map Grid.ofRows
private theorem box12133_14_gram256_left_eq : splitChild? row12133Orientation.signs box12133_14_gram256_run0 0 0 1 10 (96485009565133) false = box12133_14_gram256_left := by decide +kernel

private def box12133_14_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram256_run0 0 0 1 10 (96485009565133) true).map Grid.toRows)
private def box12133_14_gram256_right : Option (Grid 12) := box12133_14_gram256_rightRows.map Grid.ofRows
private theorem box12133_14_gram256_right_eq : splitChild? row12133Orientation.signs box12133_14_gram256_run0 0 0 1 10 (96485009565133) true = box12133_14_gram256_right := by decide +kernel

private theorem box12133_14_gram257_run : box12133_14_gram256_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram256_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram256_left

private def box12133_14_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram256_left 0 0 1 8 (187252933878527) false).map Grid.toRows)
private def box12133_14_gram257_left : Option (Grid 12) := box12133_14_gram257_leftRows.map Grid.ofRows
private theorem box12133_14_gram257_left_eq : splitChild? row12133Orientation.signs box12133_14_gram256_left 0 0 1 8 (187252933878527) false = box12133_14_gram257_left := by decide +kernel

private def box12133_14_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram256_left 0 0 1 8 (187252933878527) true).map Grid.toRows)
private def box12133_14_gram257_right : Option (Grid 12) := box12133_14_gram257_rightRows.map Grid.ofRows
private theorem box12133_14_gram257_right_eq : splitChild? row12133Orientation.signs box12133_14_gram256_left 0 0 1 8 (187252933878527) true = box12133_14_gram257_right := by decide +kernel

private def box12133_14_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram257_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031))).map Grid.toRows)
private def box12133_14_gram258_run0 : Option (Grid 12) := box12133_14_gram258_run0Rows.map Grid.ofRows
private theorem box12133_14_gram258_run0_eq : (box12133_14_gram257_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031)) = box12133_14_gram258_run0 := by decide +kernel

private theorem box12133_14_gram258_run : box12133_14_gram257_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031) = box12133_14_gram258_run0 :=
  box12133_14_gram258_run0_eq

private def box12133_14_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram258_run0 0 0 4 8 (86717954804777) false).map Grid.toRows)
private def box12133_14_gram258_left : Option (Grid 12) := box12133_14_gram258_leftRows.map Grid.ofRows
private theorem box12133_14_gram258_left_eq : splitChild? row12133Orientation.signs box12133_14_gram258_run0 0 0 4 8 (86717954804777) false = box12133_14_gram258_left := by decide +kernel

private def box12133_14_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram258_run0 0 0 4 8 (86717954804777) true).map Grid.toRows)
private def box12133_14_gram258_right : Option (Grid 12) := box12133_14_gram258_rightRows.map Grid.ofRows
private theorem box12133_14_gram258_right_eq : splitChild? row12133Orientation.signs box12133_14_gram258_run0 0 0 4 8 (86717954804777) true = box12133_14_gram258_right := by decide +kernel

private def box12133_14_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram258_left.bind (run row12133Orientation.signs 31 0x51a45183531054b85398509851a49384908443b1b5a1ba41903154b8ba85b1a451a4b384b1845183b58054b8b4985398ba85ba8493849184b0844381a841))).map Grid.toRows)
private def box12133_14_gram259_run0 : Option (Grid 12) := box12133_14_gram259_run0Rows.map Grid.ofRows
private theorem box12133_14_gram259_run0_eq : (box12133_14_gram258_left.bind (run row12133Orientation.signs 31 0x51a45183531054b85398509851a49384908443b1b5a1ba41903154b8ba85b1a451a4b384b1845183b58054b8b4985398ba85ba8493849184b0844381a841)) = box12133_14_gram259_run0 := by decide +kernel

private theorem box12133_14_gram259_run : box12133_14_gram258_left.bind (run row12133Orientation.signs 31 0x51a45183531054b85398509851a49384908443b1b5a1ba41903154b8ba85b1a451a4b384b1845183b58054b8b4985398ba85ba8493849184b0844381a841) = box12133_14_gram259_run0 :=
  box12133_14_gram259_run0_eq

def box12133_14_gram259 : Tree 12 := .close 31 0x51a45183531054b85398509851a49384908443b1b5a1ba41903154b8ba85b1a451a4b384b1845183b58054b8b4985398ba85ba8493849184b0844381a841
private theorem box12133_14_gram259_checked : box12133_14_gram259.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram258_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram259_run (by decide +kernel)

private def box12133_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram258_right.bind (run row12133Orientation.signs 32 0x705275b172b1b7a1b2a1ba51a251b731215051bab1a5ba85a8b4a1b451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba85ba8493849184b08443814081a841))).map Grid.toRows)
private def box12133_14_gram260_run0 : Option (Grid 12) := box12133_14_gram260_run0Rows.map Grid.ofRows
private theorem box12133_14_gram260_run0_eq : (box12133_14_gram258_right.bind (run row12133Orientation.signs 32 0x705275b172b1b7a1b2a1ba51a251b731215051bab1a5ba85a8b4a1b451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba85ba8493849184b08443814081a841)) = box12133_14_gram260_run0 := by decide +kernel

private def box12133_14_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram260_run0.bind (run row12133Orientation.signs 7 0x705275b172b1b7a1b2a1ba51a251))).map Grid.toRows)
private def box12133_14_gram260_run32 : Option (Grid 12) := box12133_14_gram260_run32Rows.map Grid.ofRows
private theorem box12133_14_gram260_run32_eq : (box12133_14_gram260_run0.bind (run row12133Orientation.signs 7 0x705275b172b1b7a1b2a1ba51a251)) = box12133_14_gram260_run32 := by decide +kernel

private theorem box12133_14_gram260_run : box12133_14_gram258_right.bind (run row12133Orientation.signs 39 0x705275b172b1b7a1b2a1ba51a251b731215051bab1a5ba85a8b4a1b451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba85ba8493849184b08443814081a841) = box12133_14_gram260_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0x705275b172b1b7a1b2a1ba51a251b731215051bab1a5ba85a8b4a1b451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba85ba8493849184b08443814081a841 box12133_14_gram260_run0_eq (box12133_14_gram260_run32_eq)

def box12133_14_gram260 : Tree 12 := .close 39 0x705275b172b1b7a1b2a1ba51a251b731215051bab1a5ba85a8b4a1b451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba85ba8493849184b08443814081a841
private theorem box12133_14_gram260_checked : box12133_14_gram260.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram258_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram260_run (by decide +kernel)

def box12133_14_gram258 : Tree 12 := .split 5 0xb580b084403143818031 4 8 (86717954804777) box12133_14_gram259 box12133_14_gram260
private theorem box12133_14_gram258_checked : box12133_14_gram258.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram257_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram258_run box12133_14_gram258_left_eq box12133_14_gram258_right_eq box12133_14_gram259_checked box12133_14_gram260_checked

private def box12133_14_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram257_right.bind (run row12133Orientation.signs 13 0xb580b04343b14031ba94b38443b1a941b198b384918443818031))).map Grid.toRows)
private def box12133_14_gram261_run0 : Option (Grid 12) := box12133_14_gram261_run0Rows.map Grid.ofRows
private theorem box12133_14_gram261_run0_eq : (box12133_14_gram257_right.bind (run row12133Orientation.signs 13 0xb580b04343b14031ba94b38443b1a941b198b384918443818031)) = box12133_14_gram261_run0 := by decide +kernel

private theorem box12133_14_gram261_run : box12133_14_gram257_right.bind (run row12133Orientation.signs 13 0xb580b04343b14031ba94b38443b1a941b198b384918443818031) = box12133_14_gram261_run0 :=
  box12133_14_gram261_run0_eq

private def box12133_14_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram261_run0 0 0 4 8 (86717954804777) false).map Grid.toRows)
private def box12133_14_gram261_left : Option (Grid 12) := box12133_14_gram261_leftRows.map Grid.ofRows
private theorem box12133_14_gram261_left_eq : splitChild? row12133Orientation.signs box12133_14_gram261_run0 0 0 4 8 (86717954804777) false = box12133_14_gram261_left := by decide +kernel

private def box12133_14_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram261_run0 0 0 4 8 (86717954804777) true).map Grid.toRows)
private def box12133_14_gram261_right : Option (Grid 12) := box12133_14_gram261_rightRows.map Grid.ofRows
private theorem box12133_14_gram261_right_eq : splitChild? row12133Orientation.signs box12133_14_gram261_run0 0 0 4 8 (86717954804777) true = box12133_14_gram261_right := by decide +kernel

private def box12133_14_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram261_left.bind (run row12133Orientation.signs 17 0xb1a5ba85b1a451a4ba41a841b58054b8b498b1985198ba859184b08440838143a841))).map Grid.toRows)
private def box12133_14_gram262_run0 : Option (Grid 12) := box12133_14_gram262_run0Rows.map Grid.ofRows
private theorem box12133_14_gram262_run0_eq : (box12133_14_gram261_left.bind (run row12133Orientation.signs 17 0xb1a5ba85b1a451a4ba41a841b58054b8b498b1985198ba859184b08440838143a841)) = box12133_14_gram262_run0 := by decide +kernel

private theorem box12133_14_gram262_run : box12133_14_gram261_left.bind (run row12133Orientation.signs 17 0xb1a5ba85b1a451a4ba41a841b58054b8b498b1985198ba859184b08440838143a841) = box12133_14_gram262_run0 :=
  box12133_14_gram262_run0_eq

def box12133_14_gram262 : Tree 12 := .close 17 0xb1a5ba85b1a451a4ba41a841b58054b8b498b1985198ba859184b08440838143a841
private theorem box12133_14_gram262_checked : box12133_14_gram262.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram261_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram262_run (by decide +kernel)

private def box12133_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram261_right.bind (run row12133Orientation.signs 8 0xba85a8b4a8b1ba41b1a4b498ba85a841))).map Grid.toRows)
private def box12133_14_gram263_run0 : Option (Grid 12) := box12133_14_gram263_run0Rows.map Grid.ofRows
private theorem box12133_14_gram263_run0_eq : (box12133_14_gram261_right.bind (run row12133Orientation.signs 8 0xba85a8b4a8b1ba41b1a4b498ba85a841)) = box12133_14_gram263_run0 := by decide +kernel

private theorem box12133_14_gram263_run : box12133_14_gram261_right.bind (run row12133Orientation.signs 8 0xba85a8b4a8b1ba41b1a4b498ba85a841) = box12133_14_gram263_run0 :=
  box12133_14_gram263_run0_eq

def box12133_14_gram263 : Tree 12 := .close 8 0xba85a8b4a8b1ba41b1a4b498ba85a841
private theorem box12133_14_gram263_checked : box12133_14_gram263.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram261_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram263_run (by decide +kernel)

def box12133_14_gram261 : Tree 12 := .split 13 0xb580b04343b14031ba94b38443b1a941b198b384918443818031 4 8 (86717954804777) box12133_14_gram262 box12133_14_gram263
private theorem box12133_14_gram261_checked : box12133_14_gram261.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram257_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram261_run box12133_14_gram261_left_eq box12133_14_gram261_right_eq box12133_14_gram262_checked box12133_14_gram263_checked

def box12133_14_gram257 : Tree 12 := .split 0 0x0 1 8 (187252933878527) box12133_14_gram258 box12133_14_gram261
private theorem box12133_14_gram257_checked : box12133_14_gram257.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram256_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram257_run box12133_14_gram257_left_eq box12133_14_gram257_right_eq box12133_14_gram258_checked box12133_14_gram261_checked

private def box12133_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram256_right.bind (run row12133Orientation.signs 2 0xba94a941))).map Grid.toRows)
private def box12133_14_gram264_run0 : Option (Grid 12) := box12133_14_gram264_run0Rows.map Grid.ofRows
private theorem box12133_14_gram264_run0_eq : (box12133_14_gram256_right.bind (run row12133Orientation.signs 2 0xba94a941)) = box12133_14_gram264_run0 := by decide +kernel

private theorem box12133_14_gram264_run : box12133_14_gram256_right.bind (run row12133Orientation.signs 2 0xba94a941) = box12133_14_gram264_run0 :=
  box12133_14_gram264_run0_eq

private def box12133_14_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram264_run0 0 0 1 8 (187252933878527) false).map Grid.toRows)
private def box12133_14_gram264_left : Option (Grid 12) := box12133_14_gram264_leftRows.map Grid.ofRows
private theorem box12133_14_gram264_left_eq : splitChild? row12133Orientation.signs box12133_14_gram264_run0 0 0 1 8 (187252933878527) false = box12133_14_gram264_left := by decide +kernel

private def box12133_14_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram264_run0 0 0 1 8 (187252933878527) true).map Grid.toRows)
private def box12133_14_gram264_right : Option (Grid 12) := box12133_14_gram264_rightRows.map Grid.ofRows
private theorem box12133_14_gram264_right_eq : splitChild? row12133Orientation.signs box12133_14_gram264_run0 0 0 1 8 (187252933878527) true = box12133_14_gram264_right := by decide +kernel

private def box12133_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram264_left.bind (run row12133Orientation.signs 7 0xb1a4ba85b580b0844081a8418031))).map Grid.toRows)
private def box12133_14_gram265_run0 : Option (Grid 12) := box12133_14_gram265_run0Rows.map Grid.ofRows
private theorem box12133_14_gram265_run0_eq : (box12133_14_gram264_left.bind (run row12133Orientation.signs 7 0xb1a4ba85b580b0844081a8418031)) = box12133_14_gram265_run0 := by decide +kernel

private theorem box12133_14_gram265_run : box12133_14_gram264_left.bind (run row12133Orientation.signs 7 0xb1a4ba85b580b0844081a8418031) = box12133_14_gram265_run0 :=
  box12133_14_gram265_run0_eq

private def box12133_14_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram265_run0 0 0 4 8 (86717954804777) false).map Grid.toRows)
private def box12133_14_gram265_left : Option (Grid 12) := box12133_14_gram265_leftRows.map Grid.ofRows
private theorem box12133_14_gram265_left_eq : splitChild? row12133Orientation.signs box12133_14_gram265_run0 0 0 4 8 (86717954804777) false = box12133_14_gram265_left := by decide +kernel

private def box12133_14_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram265_run0 0 0 4 8 (86717954804777) true).map Grid.toRows)
private def box12133_14_gram265_right : Option (Grid 12) := box12133_14_gram265_rightRows.map Grid.ofRows
private theorem box12133_14_gram265_right_eq : splitChild? row12133Orientation.signs box12133_14_gram265_run0 0 0 4 8 (86717954804777) true = box12133_14_gram265_right := by decide +kernel

private def box12133_14_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram265_left.bind (run row12133Orientation.signs 12 0xb1a5a1b4b5a4b1a451a45183ba4154b8b498ba85b184a841))).map Grid.toRows)
private def box12133_14_gram266_run0 : Option (Grid 12) := box12133_14_gram266_run0Rows.map Grid.ofRows
private theorem box12133_14_gram266_run0_eq : (box12133_14_gram265_left.bind (run row12133Orientation.signs 12 0xb1a5a1b4b5a4b1a451a45183ba4154b8b498ba85b184a841)) = box12133_14_gram266_run0 := by decide +kernel

private theorem box12133_14_gram266_run : box12133_14_gram265_left.bind (run row12133Orientation.signs 12 0xb1a5a1b4b5a4b1a451a45183ba4154b8b498ba85b184a841) = box12133_14_gram266_run0 :=
  box12133_14_gram266_run0_eq

def box12133_14_gram266 : Tree 12 := .close 12 0xb1a5a1b4b5a4b1a451a45183ba4154b8b498ba85b184a841
private theorem box12133_14_gram266_checked : box12133_14_gram266.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram265_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram266_run (by decide +kernel)

private def box12133_14_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram265_right.bind (run row12133Orientation.signs 6 0xb19881b4b1a4b498ba85a841))).map Grid.toRows)
private def box12133_14_gram267_run0 : Option (Grid 12) := box12133_14_gram267_run0Rows.map Grid.ofRows
private theorem box12133_14_gram267_run0_eq : (box12133_14_gram265_right.bind (run row12133Orientation.signs 6 0xb19881b4b1a4b498ba85a841)) = box12133_14_gram267_run0 := by decide +kernel

private theorem box12133_14_gram267_run : box12133_14_gram265_right.bind (run row12133Orientation.signs 6 0xb19881b4b1a4b498ba85a841) = box12133_14_gram267_run0 :=
  box12133_14_gram267_run0_eq

def box12133_14_gram267 : Tree 12 := .close 6 0xb19881b4b1a4b498ba85a841
private theorem box12133_14_gram267_checked : box12133_14_gram267.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram265_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram267_run (by decide +kernel)

def box12133_14_gram265 : Tree 12 := .split 7 0xb1a4ba85b580b0844081a8418031 4 8 (86717954804777) box12133_14_gram266 box12133_14_gram267
private theorem box12133_14_gram265_checked : box12133_14_gram265.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram264_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram265_run box12133_14_gram265_left_eq box12133_14_gram265_right_eq box12133_14_gram266_checked box12133_14_gram267_checked

private def box12133_14_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram264_right.bind (run row12133Orientation.signs 21 0x108551a454b8b5a151a454b8b580b04343b1ba414031b1a4b38443b1ba71b1985198b384918443818031))).map Grid.toRows)
private def box12133_14_gram268_run0 : Option (Grid 12) := box12133_14_gram268_run0Rows.map Grid.ofRows
private theorem box12133_14_gram268_run0_eq : (box12133_14_gram264_right.bind (run row12133Orientation.signs 21 0x108551a454b8b5a151a454b8b580b04343b1ba414031b1a4b38443b1ba71b1985198b384918443818031)) = box12133_14_gram268_run0 := by decide +kernel

private theorem box12133_14_gram268_run : box12133_14_gram264_right.bind (run row12133Orientation.signs 21 0x108551a454b8b5a151a454b8b580b04343b1ba414031b1a4b38443b1ba71b1985198b384918443818031) = box12133_14_gram268_run0 :=
  box12133_14_gram268_run0_eq

def box12133_14_gram268 : Tree 12 := .close 21 0x108551a454b8b5a151a454b8b580b04343b1ba414031b1a4b38443b1ba71b1985198b384918443818031
private theorem box12133_14_gram268_checked : box12133_14_gram268.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram264_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram268_run (by decide +kernel)

def box12133_14_gram264 : Tree 12 := .split 2 0xba94a941 1 8 (187252933878527) box12133_14_gram265 box12133_14_gram268
private theorem box12133_14_gram264_checked : box12133_14_gram264.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram256_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram264_run box12133_14_gram264_left_eq box12133_14_gram264_right_eq box12133_14_gram265_checked box12133_14_gram268_checked

def box12133_14_gram256 : Tree 12 := .split 2 0xb4989184 1 10 (96485009565133) box12133_14_gram257 box12133_14_gram264
private theorem box12133_14_gram256_checked : box12133_14_gram256.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram248_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram256_run box12133_14_gram256_left_eq box12133_14_gram256_right_eq box12133_14_gram257_checked box12133_14_gram264_checked

def box12133_14_gram248 : Tree 12 := .split 1 0x8431 4 8 (69531806080851) box12133_14_gram249 box12133_14_gram256
theorem box12133_14_gram248_checked : box12133_14_gram248.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram204_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram248_run box12133_14_gram248_left_eq box12133_14_gram248_right_eq box12133_14_gram249_checked box12133_14_gram256_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

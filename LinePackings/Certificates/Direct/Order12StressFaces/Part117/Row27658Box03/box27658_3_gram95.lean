module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

/-! # Gram checks for row 27658 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram94_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_3_gram95_run0 : Option (Grid 12) := box27658_3_gram95_run0Rows.map Grid.ofRows
private theorem box27658_3_gram95_run0_eq : (box27658_3_gram94_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_3_gram95_run0 := by decide +kernel

private theorem box27658_3_gram95_run : box27658_3_gram94_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_3_gram95_run0 :=
  box27658_3_gram95_run0_eq

private def box27658_3_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram95_run0 0 0 0 7 (153438697653457) false).map Grid.toRows)
private def box27658_3_gram95_left : Option (Grid 12) := box27658_3_gram95_leftRows.map Grid.ofRows
private theorem box27658_3_gram95_left_eq : splitChild? row27658Orientation.signs box27658_3_gram95_run0 0 0 0 7 (153438697653457) false = box27658_3_gram95_left := by decide +kernel

private def box27658_3_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram95_run0 0 0 0 7 (153438697653457) true).map Grid.toRows)
private def box27658_3_gram95_right : Option (Grid 12) := box27658_3_gram95_rightRows.map Grid.ofRows
private theorem box27658_3_gram95_right_eq : splitChild? row27658Orientation.signs box27658_3_gram95_run0 0 0 0 7 (153438697653457) true = box27658_3_gram95_right := by decide +kernel

private theorem box27658_3_gram96_run : box27658_3_gram95_left.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram95_left :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram95_left

private def box27658_3_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram95_left 0 0 1 7 (-99332081973885) false).map Grid.toRows)
private def box27658_3_gram96_left : Option (Grid 12) := box27658_3_gram96_leftRows.map Grid.ofRows
private theorem box27658_3_gram96_left_eq : splitChild? row27658Orientation.signs box27658_3_gram95_left 0 0 1 7 (-99332081973885) false = box27658_3_gram96_left := by decide +kernel

private def box27658_3_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram95_left 0 0 1 7 (-99332081973885) true).map Grid.toRows)
private def box27658_3_gram96_right : Option (Grid 12) := box27658_3_gram96_rightRows.map Grid.ofRows
private theorem box27658_3_gram96_right_eq : splitChild? row27658Orientation.signs box27658_3_gram95_left 0 0 1 7 (-99332081973885) true = box27658_3_gram96_right := by decide +kernel

private def box27658_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram96_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_3_gram97_run0 : Option (Grid 12) := box27658_3_gram97_run0Rows.map Grid.ofRows
private theorem box27658_3_gram97_run0_eq : (box27658_3_gram96_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_3_gram97_run0 := by decide +kernel

private theorem box27658_3_gram97_run : box27658_3_gram96_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_3_gram97_run0 :=
  box27658_3_gram97_run0_eq

def box27658_3_gram97 : Tree 12 := .close 1 0x7210
private theorem box27658_3_gram97_checked : box27658_3_gram97.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram96_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram97_run (by decide +kernel)

private def box27658_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram96_right.bind (run row27658Orientation.signs 4 0xb083b38443505071))).map Grid.toRows)
private def box27658_3_gram98_run0 : Option (Grid 12) := box27658_3_gram98_run0Rows.map Grid.ofRows
private theorem box27658_3_gram98_run0_eq : (box27658_3_gram96_right.bind (run row27658Orientation.signs 4 0xb083b38443505071)) = box27658_3_gram98_run0 := by decide +kernel

private theorem box27658_3_gram98_run : box27658_3_gram96_right.bind (run row27658Orientation.signs 4 0xb083b38443505071) = box27658_3_gram98_run0 :=
  box27658_3_gram98_run0_eq

private def box27658_3_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram98_run0 0 0 0 7 (132242821807450) false).map Grid.toRows)
private def box27658_3_gram98_left : Option (Grid 12) := box27658_3_gram98_leftRows.map Grid.ofRows
private theorem box27658_3_gram98_left_eq : splitChild? row27658Orientation.signs box27658_3_gram98_run0 0 0 0 7 (132242821807450) false = box27658_3_gram98_left := by decide +kernel

private def box27658_3_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram98_run0 0 0 0 7 (132242821807450) true).map Grid.toRows)
private def box27658_3_gram98_right : Option (Grid 12) := box27658_3_gram98_rightRows.map Grid.ofRows
private theorem box27658_3_gram98_right_eq : splitChild? row27658Orientation.signs box27658_3_gram98_run0 0 0 0 7 (132242821807450) true = box27658_3_gram98_right := by decide +kernel

private theorem box27658_3_gram99_run : box27658_3_gram98_left.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram98_left :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram98_left

private def box27658_3_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram98_left 0 0 1 7 (-88263613334505) false).map Grid.toRows)
private def box27658_3_gram99_left : Option (Grid 12) := box27658_3_gram99_leftRows.map Grid.ofRows
private theorem box27658_3_gram99_left_eq : splitChild? row27658Orientation.signs box27658_3_gram98_left 0 0 1 7 (-88263613334505) false = box27658_3_gram99_left := by decide +kernel

private def box27658_3_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram98_left 0 0 1 7 (-88263613334505) true).map Grid.toRows)
private def box27658_3_gram99_right : Option (Grid 12) := box27658_3_gram99_rightRows.map Grid.ofRows
private theorem box27658_3_gram99_right_eq : splitChild? row27658Orientation.signs box27658_3_gram98_left 0 0 1 7 (-88263613334505) true = box27658_3_gram99_right := by decide +kernel

private def box27658_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram99_left.bind (run row27658Orientation.signs 23 0x65bab5939540905395409053b384503143509540b084975390535341504140319540547143718271807150717310))).map Grid.toRows)
private def box27658_3_gram100_run0 : Option (Grid 12) := box27658_3_gram100_run0Rows.map Grid.ofRows
private theorem box27658_3_gram100_run0_eq : (box27658_3_gram99_left.bind (run row27658Orientation.signs 23 0x65bab5939540905395409053b384503143509540b084975390535341504140319540547143718271807150717310)) = box27658_3_gram100_run0 := by decide +kernel

private theorem box27658_3_gram100_run : box27658_3_gram99_left.bind (run row27658Orientation.signs 23 0x65bab5939540905395409053b384503143509540b084975390535341504140319540547143718271807150717310) = box27658_3_gram100_run0 :=
  box27658_3_gram100_run0_eq

private def box27658_3_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram100_run0 0 0 0 7 (121644883884446) false).map Grid.toRows)
private def box27658_3_gram100_left : Option (Grid 12) := box27658_3_gram100_leftRows.map Grid.ofRows
private theorem box27658_3_gram100_left_eq : splitChild? row27658Orientation.signs box27658_3_gram100_run0 0 0 0 7 (121644883884446) false = box27658_3_gram100_left := by decide +kernel

private def box27658_3_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram100_run0 0 0 0 7 (121644883884446) true).map Grid.toRows)
private def box27658_3_gram100_right : Option (Grid 12) := box27658_3_gram100_rightRows.map Grid.ofRows
private theorem box27658_3_gram100_right_eq : splitChild? row27658Orientation.signs box27658_3_gram100_run0 0 0 0 7 (121644883884446) true = box27658_3_gram100_right := by decide +kernel

private def box27658_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram100_left.bind (run row27658Orientation.signs 32 0xb2a3b253b5a2a352a3b9b287a296b2a5b593b763b352a950b287a296b2a5b763a052a9b6a296b6a565baa9b6b6a5b593a0626532b3845273607376324371927082703270b74097407310))).map Grid.toRows)
private def box27658_3_gram101_run0 : Option (Grid 12) := box27658_3_gram101_run0Rows.map Grid.ofRows
private theorem box27658_3_gram101_run0_eq : (box27658_3_gram100_left.bind (run row27658Orientation.signs 32 0xb2a3b253b5a2a352a3b9b287a296b2a5b593b763b352a950b287a296b2a5b763a052a9b6a296b6a565baa9b6b6a5b593a0626532b3845273607376324371927082703270b74097407310)) = box27658_3_gram101_run0 := by decide +kernel

private def box27658_3_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram101_run0.bind (run row27658Orientation.signs 5 0xb2a3b253b5a2a352a3b9))).map Grid.toRows)
private def box27658_3_gram101_run32 : Option (Grid 12) := box27658_3_gram101_run32Rows.map Grid.ofRows
private theorem box27658_3_gram101_run32_eq : (box27658_3_gram101_run0.bind (run row27658Orientation.signs 5 0xb2a3b253b5a2a352a3b9)) = box27658_3_gram101_run32 := by decide +kernel

private theorem box27658_3_gram101_run : box27658_3_gram100_left.bind (run row27658Orientation.signs 37 0xb2a3b253b5a2a352a3b9b287a296b2a5b593b763b352a950b287a296b2a5b763a052a9b6a296b6a565baa9b6b6a5b593a0626532b3845273607376324371927082703270b74097407310) = box27658_3_gram101_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb2a3b253b5a2a352a3b9b287a296b2a5b593b763b352a950b287a296b2a5b763a052a9b6a296b6a565baa9b6b6a5b593a0626532b3845273607376324371927082703270b74097407310 box27658_3_gram101_run0_eq (box27658_3_gram101_run32_eq)

def box27658_3_gram101 : Tree 12 := .close 37 0xb2a3b253b5a2a352a3b9b287a296b2a5b593b763b352a950b287a296b2a5b763a052a9b6a296b6a565baa9b6b6a5b593a0626532b3845273607376324371927082703270b74097407310
private theorem box27658_3_gram101_checked : box27658_3_gram101.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram100_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram101_run (by decide +kernel)

private def box27658_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram100_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_3_gram102_run0 : Option (Grid 12) := box27658_3_gram102_run0Rows.map Grid.ofRows
private theorem box27658_3_gram102_run0_eq : (box27658_3_gram100_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_3_gram102_run0 := by decide +kernel

private theorem box27658_3_gram102_run : box27658_3_gram100_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_3_gram102_run0 :=
  box27658_3_gram102_run0_eq

def box27658_3_gram102 : Tree 12 := .close 1 0x7210
private theorem box27658_3_gram102_checked : box27658_3_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram100_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram102_run (by decide +kernel)

def box27658_3_gram100 : Tree 12 := .split 23 0x65bab5939540905395409053b384503143509540b084975390535341504140319540547143718271807150717310 0 7 (121644883884446) box27658_3_gram101 box27658_3_gram102
private theorem box27658_3_gram100_checked : box27658_3_gram100.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram99_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram100_run box27658_3_gram100_left_eq box27658_3_gram100_right_eq box27658_3_gram101_checked box27658_3_gram102_checked

private def box27658_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram99_right.bind (run row27658Orientation.signs 9 0x954097535341403143509540547143715071))).map Grid.toRows)
private def box27658_3_gram103_run0 : Option (Grid 12) := box27658_3_gram103_run0Rows.map Grid.ofRows
private theorem box27658_3_gram103_run0_eq : (box27658_3_gram99_right.bind (run row27658Orientation.signs 9 0x954097535341403143509540547143715071)) = box27658_3_gram103_run0 := by decide +kernel

private theorem box27658_3_gram103_run : box27658_3_gram99_right.bind (run row27658Orientation.signs 9 0x954097535341403143509540547143715071) = box27658_3_gram103_run0 :=
  box27658_3_gram103_run0_eq

private def box27658_3_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram103_run0 0 0 0 7 (121644883884446) false).map Grid.toRows)
private def box27658_3_gram103_left : Option (Grid 12) := box27658_3_gram103_leftRows.map Grid.ofRows
private theorem box27658_3_gram103_left_eq : splitChild? row27658Orientation.signs box27658_3_gram103_run0 0 0 0 7 (121644883884446) false = box27658_3_gram103_left := by decide +kernel

private def box27658_3_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram103_run0 0 0 0 7 (121644883884446) true).map Grid.toRows)
private def box27658_3_gram103_right : Option (Grid 12) := box27658_3_gram103_rightRows.map Grid.ofRows
private theorem box27658_3_gram103_right_eq : splitChild? row27658Orientation.signs box27658_3_gram103_run0 0 0 0 7 (121644883884446) true = box27658_3_gram103_right := by decide +kernel

private theorem box27658_3_gram104_run : box27658_3_gram103_left.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram103_left :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram103_left

private def box27658_3_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram103_left 0 0 1 7 (-82729379014815) false).map Grid.toRows)
private def box27658_3_gram104_left : Option (Grid 12) := box27658_3_gram104_leftRows.map Grid.ofRows
private theorem box27658_3_gram104_left_eq : splitChild? row27658Orientation.signs box27658_3_gram103_left 0 0 1 7 (-82729379014815) false = box27658_3_gram104_left := by decide +kernel

private def box27658_3_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram103_left 0 0 1 7 (-82729379014815) true).map Grid.toRows)
private def box27658_3_gram104_right : Option (Grid 12) := box27658_3_gram104_rightRows.map Grid.ofRows
private theorem box27658_3_gram104_right_eq : splitChild? row27658Orientation.signs box27658_3_gram103_left 0 0 1 7 (-82729379014815) true = box27658_3_gram104_right := by decide +kernel

private def box27658_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram104_left.bind (run row27658Orientation.signs 21 0x9540b184b19365ba9174b59390535031974095409053534140319540b384905384715471437150717310))).map Grid.toRows)
private def box27658_3_gram105_run0 : Option (Grid 12) := box27658_3_gram105_run0Rows.map Grid.ofRows
private theorem box27658_3_gram105_run0_eq : (box27658_3_gram104_left.bind (run row27658Orientation.signs 21 0x9540b184b19365ba9174b59390535031974095409053534140319540b384905384715471437150717310)) = box27658_3_gram105_run0 := by decide +kernel

private theorem box27658_3_gram105_run : box27658_3_gram104_left.bind (run row27658Orientation.signs 21 0x9540b184b19365ba9174b59390535031974095409053534140319540b384905384715471437150717310) = box27658_3_gram105_run0 :=
  box27658_3_gram105_run0_eq

private def box27658_3_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram105_run0 0 0 0 7 (116345914922944) false).map Grid.toRows)
private def box27658_3_gram105_left : Option (Grid 12) := box27658_3_gram105_leftRows.map Grid.ofRows
private theorem box27658_3_gram105_left_eq : splitChild? row27658Orientation.signs box27658_3_gram105_run0 0 0 0 7 (116345914922944) false = box27658_3_gram105_left := by decide +kernel

private def box27658_3_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram105_run0 0 0 0 7 (116345914922944) true).map Grid.toRows)
private def box27658_3_gram105_right : Option (Grid 12) := box27658_3_gram105_rightRows.map Grid.ofRows
private theorem box27658_3_gram105_right_eq : splitChild? row27658Orientation.signs box27658_3_gram105_run0 0 0 0 7 (116345914922944) true = box27658_3_gram105_right := by decide +kernel

private def box27658_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram105_left.bind (run row27658Orientation.signs 21 0x21755263635265bab593b6735273b7815341b7409540b384b08421738073763243714071327021707310))).map Grid.toRows)
private def box27658_3_gram106_run0 : Option (Grid 12) := box27658_3_gram106_run0Rows.map Grid.ofRows
private theorem box27658_3_gram106_run0_eq : (box27658_3_gram105_left.bind (run row27658Orientation.signs 21 0x21755263635265bab593b6735273b7815341b7409540b384b08421738073763243714071327021707310)) = box27658_3_gram106_run0 := by decide +kernel

private theorem box27658_3_gram106_run : box27658_3_gram105_left.bind (run row27658Orientation.signs 21 0x21755263635265bab593b6735273b7815341b7409540b384b08421738073763243714071327021707310) = box27658_3_gram106_run0 :=
  box27658_3_gram106_run0_eq

def box27658_3_gram106 : Tree 12 := .close 21 0x21755263635265bab593b6735273b7815341b7409540b384b08421738073763243714071327021707310
private theorem box27658_3_gram106_checked : box27658_3_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram105_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram106_run (by decide +kernel)

private def box27658_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram105_right.bind (run row27658Orientation.signs 20 0x659395636352954065bab695b59390536532534140319540b3845273905343715071407132707310))).map Grid.toRows)
private def box27658_3_gram107_run0 : Option (Grid 12) := box27658_3_gram107_run0Rows.map Grid.ofRows
private theorem box27658_3_gram107_run0_eq : (box27658_3_gram105_right.bind (run row27658Orientation.signs 20 0x659395636352954065bab695b59390536532534140319540b3845273905343715071407132707310)) = box27658_3_gram107_run0 := by decide +kernel

private theorem box27658_3_gram107_run : box27658_3_gram105_right.bind (run row27658Orientation.signs 20 0x659395636352954065bab695b59390536532534140319540b3845273905343715071407132707310) = box27658_3_gram107_run0 :=
  box27658_3_gram107_run0_eq

def box27658_3_gram107 : Tree 12 := .close 20 0x659395636352954065bab695b59390536532534140319540b3845273905343715071407132707310
private theorem box27658_3_gram107_checked : box27658_3_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram105_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram107_run (by decide +kernel)

def box27658_3_gram105 : Tree 12 := .split 21 0x9540b184b19365ba9174b59390535031974095409053534140319540b384905384715471437150717310 0 7 (116345914922944) box27658_3_gram106 box27658_3_gram107
private theorem box27658_3_gram105_checked : box27658_3_gram105.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram104_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram105_run box27658_3_gram105_left_eq box27658_3_gram105_right_eq box27658_3_gram106_checked box27658_3_gram107_checked

private def box27658_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram104_right.bind (run row27658Orientation.signs 27 0xb184b193b540954061979174217490535041427097409540b08490534071534140319540b38442537632847154714371507132707310))).map Grid.toRows)
private def box27658_3_gram108_run0 : Option (Grid 12) := box27658_3_gram108_run0Rows.map Grid.ofRows
private theorem box27658_3_gram108_run0_eq : (box27658_3_gram104_right.bind (run row27658Orientation.signs 27 0xb184b193b540954061979174217490535041427097409540b08490534071534140319540b38442537632847154714371507132707310)) = box27658_3_gram108_run0 := by decide +kernel

private theorem box27658_3_gram108_run : box27658_3_gram104_right.bind (run row27658Orientation.signs 27 0xb184b193b540954061979174217490535041427097409540b08490534071534140319540b38442537632847154714371507132707310) = box27658_3_gram108_run0 :=
  box27658_3_gram108_run0_eq

private def box27658_3_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram108_run0 0 0 0 7 (116345914922944) false).map Grid.toRows)
private def box27658_3_gram108_left : Option (Grid 12) := box27658_3_gram108_leftRows.map Grid.ofRows
private theorem box27658_3_gram108_left_eq : splitChild? row27658Orientation.signs box27658_3_gram108_run0 0 0 0 7 (116345914922944) false = box27658_3_gram108_left := by decide +kernel

private def box27658_3_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram108_run0 0 0 0 7 (116345914922944) true).map Grid.toRows)
private def box27658_3_gram108_right : Option (Grid 12) := box27658_3_gram108_rightRows.map Grid.ofRows
private theorem box27658_3_gram108_right_eq : splitChild? row27658Orientation.signs box27658_3_gram108_run0 0 0 0 7 (116345914922944) true = box27658_3_gram108_right := by decide +kernel

private def box27658_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram108_left.bind (run row27658Orientation.signs 24 0xb296b6a5b28492536532b281b671534182704270b740b540b084807376326132437152714071b2909270327021707310))).map Grid.toRows)
private def box27658_3_gram109_run0 : Option (Grid 12) := box27658_3_gram109_run0Rows.map Grid.ofRows
private theorem box27658_3_gram109_run0_eq : (box27658_3_gram108_left.bind (run row27658Orientation.signs 24 0xb296b6a5b28492536532b281b671534182704270b740b540b084807376326132437152714071b2909270327021707310)) = box27658_3_gram109_run0 := by decide +kernel

private theorem box27658_3_gram109_run : box27658_3_gram108_left.bind (run row27658Orientation.signs 24 0xb296b6a5b28492536532b281b671534182704270b740b540b084807376326132437152714071b2909270327021707310) = box27658_3_gram109_run0 :=
  box27658_3_gram109_run0_eq

def box27658_3_gram109 : Tree 12 := .close 24 0xb296b6a5b28492536532b281b671534182704270b740b540b084807376326132437152714071b2909270327021707310
private theorem box27658_3_gram109_checked : box27658_3_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram108_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram109_run (by decide +kernel)

private def box27658_3_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram108_right.bind (run row27658Orientation.signs 32 0x60b2b062b0526052b281b26165ba61b96097b5a6b296b176b6a591742174b59352736532b6715341b2909270827042709740954065ba6197b384b08491745074b67352738073905376326132b7814371827180715071407132702170b74097407310))).map Grid.toRows)
private def box27658_3_gram110_run0 : Option (Grid 12) := box27658_3_gram110_run0Rows.map Grid.ofRows
private theorem box27658_3_gram110_run0_eq : (box27658_3_gram108_right.bind (run row27658Orientation.signs 32 0x60b2b062b0526052b281b26165ba61b96097b5a6b296b176b6a591742174b59352736532b6715341b2909270827042709740954065ba6197b384b08491745074b67352738073905376326132b7814371827180715071407132702170b74097407310)) = box27658_3_gram110_run0 := by decide +kernel

private def box27658_3_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram110_run0.bind (run row27658Orientation.signs 17 0x60b2b062b0526052b281b26165ba61b96097b5a6b296b176b6a591742174b5935273))).map Grid.toRows)
private def box27658_3_gram110_run32 : Option (Grid 12) := box27658_3_gram110_run32Rows.map Grid.ofRows
private theorem box27658_3_gram110_run32_eq : (box27658_3_gram110_run0.bind (run row27658Orientation.signs 17 0x60b2b062b0526052b281b26165ba61b96097b5a6b296b176b6a591742174b5935273)) = box27658_3_gram110_run32 := by decide +kernel

private theorem box27658_3_gram110_run : box27658_3_gram108_right.bind (run row27658Orientation.signs 49 0x60b2b062b0526052b281b26165ba61b96097b5a6b296b176b6a591742174b59352736532b6715341b2909270827042709740954065ba6197b384b08491745074b67352738073905376326132b7814371827180715071407132702170b74097407310) = box27658_3_gram110_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0x60b2b062b0526052b281b26165ba61b96097b5a6b296b176b6a591742174b59352736532b6715341b2909270827042709740954065ba6197b384b08491745074b67352738073905376326132b7814371827180715071407132702170b74097407310 box27658_3_gram110_run0_eq (box27658_3_gram110_run32_eq)

def box27658_3_gram110 : Tree 12 := .close 49 0x60b2b062b0526052b281b26165ba61b96097b5a6b296b176b6a591742174b59352736532b6715341b2909270827042709740954065ba6197b384b08491745074b67352738073905376326132b7814371827180715071407132702170b74097407310
private theorem box27658_3_gram110_checked : box27658_3_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram108_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram110_run (by decide +kernel)

def box27658_3_gram108 : Tree 12 := .split 27 0xb184b193b540954061979174217490535041427097409540b08490534071534140319540b38442537632847154714371507132707310 0 7 (116345914922944) box27658_3_gram109 box27658_3_gram110
private theorem box27658_3_gram108_checked : box27658_3_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram104_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram108_run box27658_3_gram108_left_eq box27658_3_gram108_right_eq box27658_3_gram109_checked box27658_3_gram110_checked

def box27658_3_gram104 : Tree 12 := .split 0 0x0 1 7 (-82729379014815) box27658_3_gram105 box27658_3_gram108
private theorem box27658_3_gram104_checked : box27658_3_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram103_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram104_run box27658_3_gram104_left_eq box27658_3_gram104_right_eq box27658_3_gram105_checked box27658_3_gram108_checked

private def box27658_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram103_right.bind (run row27658Orientation.signs 16 0xb19395409140917440319740b384617390538672763243718071507132707310))).map Grid.toRows)
private def box27658_3_gram111_run0 : Option (Grid 12) := box27658_3_gram111_run0Rows.map Grid.ofRows
private theorem box27658_3_gram111_run0_eq : (box27658_3_gram103_right.bind (run row27658Orientation.signs 16 0xb19395409140917440319740b384617390538672763243718071507132707310)) = box27658_3_gram111_run0 := by decide +kernel

private theorem box27658_3_gram111_run : box27658_3_gram103_right.bind (run row27658Orientation.signs 16 0xb19395409140917440319740b384617390538672763243718071507132707310) = box27658_3_gram111_run0 :=
  box27658_3_gram111_run0_eq

private def box27658_3_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram111_run0 0 0 1 7 (-82729379014815) false).map Grid.toRows)
private def box27658_3_gram111_left : Option (Grid 12) := box27658_3_gram111_leftRows.map Grid.ofRows
private theorem box27658_3_gram111_left_eq : splitChild? row27658Orientation.signs box27658_3_gram111_run0 0 0 1 7 (-82729379014815) false = box27658_3_gram111_left := by decide +kernel

private def box27658_3_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram111_run0 0 0 1 7 (-82729379014815) true).map Grid.toRows)
private def box27658_3_gram111_right : Option (Grid 12) := box27658_3_gram111_rightRows.map Grid.ofRows
private theorem box27658_3_gram111_right_eq : splitChild? row27658Orientation.signs box27658_3_gram111_run0 0 0 1 7 (-82729379014815) true = box27658_3_gram111_right := by decide +kernel

private def box27658_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram111_left.bind (run row27658Orientation.signs 16 0x65bab6a5b695657376325341b59032509540b084527390535471807150717310))).map Grid.toRows)
private def box27658_3_gram112_run0 : Option (Grid 12) := box27658_3_gram112_run0Rows.map Grid.ofRows
private theorem box27658_3_gram112_run0_eq : (box27658_3_gram111_left.bind (run row27658Orientation.signs 16 0x65bab6a5b695657376325341b59032509540b084527390535471807150717310)) = box27658_3_gram112_run0 := by decide +kernel

private theorem box27658_3_gram112_run : box27658_3_gram111_left.bind (run row27658Orientation.signs 16 0x65bab6a5b695657376325341b59032509540b084527390535471807150717310) = box27658_3_gram112_run0 :=
  box27658_3_gram112_run0_eq

def box27658_3_gram112 : Tree 12 := .close 16 0x65bab6a5b695657376325341b59032509540b084527390535471807150717310
private theorem box27658_3_gram112_checked : box27658_3_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram111_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram112_run (by decide +kernel)

private def box27658_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram111_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b684b593b683b7638671647165ba86b964b961b9b376b6a5b695b790b590984097409540914065bab695905365325031b590954065bab084b59352739053534140319540b384b1849053613284715471437150712170))).map Grid.toRows)
private def box27658_3_gram113_run0 : Option (Grid 12) := box27658_3_gram113_run0Rows.map Grid.ofRows
private theorem box27658_3_gram113_run0_eq : (box27658_3_gram111_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b684b593b683b7638671647165ba86b964b961b9b376b6a5b695b790b590984097409540914065bab695905365325031b590954065bab084b59352739053534140319540b384b1849053613284715471437150712170)) = box27658_3_gram113_run0 := by decide +kernel

private def box27658_3_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram113_run0.bind (run row27658Orientation.signs 16 0xb186b176b6a5617586b4b684b593b683b7638671647165ba86b964b961b9b376))).map Grid.toRows)
private def box27658_3_gram113_run32 : Option (Grid 12) := box27658_3_gram113_run32Rows.map Grid.ofRows
private theorem box27658_3_gram113_run32_eq : (box27658_3_gram113_run0.bind (run row27658Orientation.signs 16 0xb186b176b6a5617586b4b684b593b683b7638671647165ba86b964b961b9b376)) = box27658_3_gram113_run32 := by decide +kernel

private theorem box27658_3_gram113_run : box27658_3_gram111_right.bind (run row27658Orientation.signs 48 0xb186b176b6a5617586b4b684b593b683b7638671647165ba86b964b961b9b376b6a5b695b790b590984097409540914065bab695905365325031b590954065bab084b59352739053534140319540b384b1849053613284715471437150712170) = box27658_3_gram113_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0xb186b176b6a5617586b4b684b593b683b7638671647165ba86b964b961b9b376b6a5b695b790b590984097409540914065bab695905365325031b590954065bab084b59352739053534140319540b384b1849053613284715471437150712170 box27658_3_gram113_run0_eq (box27658_3_gram113_run32_eq)

def box27658_3_gram113 : Tree 12 := .close 48 0xb186b176b6a5617586b4b684b593b683b7638671647165ba86b964b961b9b376b6a5b695b790b590984097409540914065bab695905365325031b590954065bab084b59352739053534140319540b384b1849053613284715471437150712170
private theorem box27658_3_gram113_checked : box27658_3_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram111_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram113_run (by decide +kernel)

def box27658_3_gram111 : Tree 12 := .split 16 0xb19395409140917440319740b384617390538672763243718071507132707310 1 7 (-82729379014815) box27658_3_gram112 box27658_3_gram113
private theorem box27658_3_gram111_checked : box27658_3_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram103_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram111_run box27658_3_gram111_left_eq box27658_3_gram111_right_eq box27658_3_gram112_checked box27658_3_gram113_checked

def box27658_3_gram103 : Tree 12 := .split 9 0x954097535341403143509540547143715071 0 7 (121644883884446) box27658_3_gram104 box27658_3_gram111
private theorem box27658_3_gram103_checked : box27658_3_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram99_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram103_run box27658_3_gram103_left_eq box27658_3_gram103_right_eq box27658_3_gram104_checked box27658_3_gram111_checked

def box27658_3_gram99 : Tree 12 := .split 0 0x0 1 7 (-88263613334505) box27658_3_gram100 box27658_3_gram103
private theorem box27658_3_gram99_checked : box27658_3_gram99.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram98_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram99_run box27658_3_gram99_left_eq box27658_3_gram99_right_eq box27658_3_gram100_checked box27658_3_gram103_checked

private def box27658_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram98_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_3_gram114_run0 : Option (Grid 12) := box27658_3_gram114_run0Rows.map Grid.ofRows
private theorem box27658_3_gram114_run0_eq : (box27658_3_gram98_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_3_gram114_run0 := by decide +kernel

private theorem box27658_3_gram114_run : box27658_3_gram98_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_3_gram114_run0 :=
  box27658_3_gram114_run0_eq

def box27658_3_gram114 : Tree 12 := .close 1 0x7210
private theorem box27658_3_gram114_checked : box27658_3_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram98_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram114_run (by decide +kernel)

def box27658_3_gram98 : Tree 12 := .split 4 0xb083b38443505071 0 7 (132242821807450) box27658_3_gram99 box27658_3_gram114
private theorem box27658_3_gram98_checked : box27658_3_gram98.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram96_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram98_run box27658_3_gram98_left_eq box27658_3_gram98_right_eq box27658_3_gram99_checked box27658_3_gram114_checked

def box27658_3_gram96 : Tree 12 := .split 0 0x0 1 7 (-99332081973885) box27658_3_gram97 box27658_3_gram98
private theorem box27658_3_gram96_checked : box27658_3_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram95_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram96_run box27658_3_gram96_left_eq box27658_3_gram96_right_eq box27658_3_gram97_checked box27658_3_gram98_checked

private def box27658_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram95_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_3_gram115_run0 : Option (Grid 12) := box27658_3_gram115_run0Rows.map Grid.ofRows
private theorem box27658_3_gram115_run0_eq : (box27658_3_gram95_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_3_gram115_run0 := by decide +kernel

private theorem box27658_3_gram115_run : box27658_3_gram95_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_3_gram115_run0 :=
  box27658_3_gram115_run0_eq

def box27658_3_gram115 : Tree 12 := .close 1 0x7210
private theorem box27658_3_gram115_checked : box27658_3_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram95_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram115_run (by decide +kernel)

def box27658_3_gram95 : Tree 12 := .split 1 0x8071 0 7 (153438697653457) box27658_3_gram96 box27658_3_gram115
theorem box27658_3_gram95_checked : box27658_3_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram94_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram95_run box27658_3_gram95_left_eq box27658_3_gram95_right_eq box27658_3_gram96_checked box27658_3_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds

/-! # Gram checks for row 27658 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram76_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_0_gram77_run0 : Option (Grid 12) := box27658_0_gram77_run0Rows.map Grid.ofRows
private theorem box27658_0_gram77_run0_eq : (box27658_0_gram76_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_0_gram77_run0 := by decide +kernel

private theorem box27658_0_gram77_run : box27658_0_gram76_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_0_gram77_run0 :=
  box27658_0_gram77_run0_eq

private def box27658_0_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram77_run0 0 0 0 7 (152451567741255) false).map Grid.toRows)
private def box27658_0_gram77_left : Option (Grid 12) := box27658_0_gram77_leftRows.map Grid.ofRows
private theorem box27658_0_gram77_left_eq : splitChild? row27658Orientation.signs box27658_0_gram77_run0 0 0 0 7 (152451567741255) false = box27658_0_gram77_left := by decide +kernel

private def box27658_0_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram77_run0 0 0 0 7 (152451567741255) true).map Grid.toRows)
private def box27658_0_gram77_right : Option (Grid 12) := box27658_0_gram77_rightRows.map Grid.ofRows
private theorem box27658_0_gram77_right_eq : splitChild? row27658Orientation.signs box27658_0_gram77_run0 0 0 0 7 (152451567741255) true = box27658_0_gram77_right := by decide +kernel

private theorem box27658_0_gram78_run : box27658_0_gram77_left.bind (run row27658Orientation.signs 0 0x0) = box27658_0_gram77_left :=
  run_from_zero row27658Orientation.signs 0 box27658_0_gram77_left

private def box27658_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram77_left 0 0 1 7 (-101728864415349) false).map Grid.toRows)
private def box27658_0_gram78_left : Option (Grid 12) := box27658_0_gram78_leftRows.map Grid.ofRows
private theorem box27658_0_gram78_left_eq : splitChild? row27658Orientation.signs box27658_0_gram77_left 0 0 1 7 (-101728864415349) false = box27658_0_gram78_left := by decide +kernel

private def box27658_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram77_left 0 0 1 7 (-101728864415349) true).map Grid.toRows)
private def box27658_0_gram78_right : Option (Grid 12) := box27658_0_gram78_rightRows.map Grid.ofRows
private theorem box27658_0_gram78_right_eq : splitChild? row27658Orientation.signs box27658_0_gram77_left 0 0 1 7 (-101728864415349) true = box27658_0_gram78_right := by decide +kernel

private def box27658_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram78_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_0_gram79_run0 : Option (Grid 12) := box27658_0_gram79_run0Rows.map Grid.ofRows
private theorem box27658_0_gram79_run0_eq : (box27658_0_gram78_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_0_gram79_run0 := by decide +kernel

private theorem box27658_0_gram79_run : box27658_0_gram78_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_0_gram79_run0 :=
  box27658_0_gram79_run0_eq

def box27658_0_gram79 : Tree 12 := .close 1 0x7210
private theorem box27658_0_gram79_checked : box27658_0_gram79.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram78_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram79_run (by decide +kernel)

private def box27658_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram78_right.bind (run row27658Orientation.signs 5 0xb3848541435054715071))).map Grid.toRows)
private def box27658_0_gram80_run0 : Option (Grid 12) := box27658_0_gram80_run0Rows.map Grid.ofRows
private theorem box27658_0_gram80_run0_eq : (box27658_0_gram78_right.bind (run row27658Orientation.signs 5 0xb3848541435054715071)) = box27658_0_gram80_run0 := by decide +kernel

private theorem box27658_0_gram80_run : box27658_0_gram78_right.bind (run row27658Orientation.signs 5 0xb3848541435054715071) = box27658_0_gram80_run0 :=
  box27658_0_gram80_run0_eq

private def box27658_0_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram80_run0 0 0 0 7 (130667583150466) false).map Grid.toRows)
private def box27658_0_gram80_left : Option (Grid 12) := box27658_0_gram80_leftRows.map Grid.ofRows
private theorem box27658_0_gram80_left_eq : splitChild? row27658Orientation.signs box27658_0_gram80_run0 0 0 0 7 (130667583150466) false = box27658_0_gram80_left := by decide +kernel

private def box27658_0_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram80_run0 0 0 0 7 (130667583150466) true).map Grid.toRows)
private def box27658_0_gram80_right : Option (Grid 12) := box27658_0_gram80_rightRows.map Grid.ofRows
private theorem box27658_0_gram80_right_eq : splitChild? row27658Orientation.signs box27658_0_gram80_run0 0 0 0 7 (130667583150466) true = box27658_0_gram80_right := by decide +kernel

private def box27658_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram80_left.bind (run row27658Orientation.signs 1 0x7653))).map Grid.toRows)
private def box27658_0_gram81_run0 : Option (Grid 12) := box27658_0_gram81_run0Rows.map Grid.ofRows
private theorem box27658_0_gram81_run0_eq : (box27658_0_gram80_left.bind (run row27658Orientation.signs 1 0x7653)) = box27658_0_gram81_run0 := by decide +kernel

private theorem box27658_0_gram81_run : box27658_0_gram80_left.bind (run row27658Orientation.signs 1 0x7653) = box27658_0_gram81_run0 :=
  box27658_0_gram81_run0_eq

private def box27658_0_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram81_run0 0 0 1 7 (-89695120751237) false).map Grid.toRows)
private def box27658_0_gram81_left : Option (Grid 12) := box27658_0_gram81_leftRows.map Grid.ofRows
private theorem box27658_0_gram81_left_eq : splitChild? row27658Orientation.signs box27658_0_gram81_run0 0 0 1 7 (-89695120751237) false = box27658_0_gram81_left := by decide +kernel

private def box27658_0_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram81_run0 0 0 1 7 (-89695120751237) true).map Grid.toRows)
private def box27658_0_gram81_right : Option (Grid 12) := box27658_0_gram81_rightRows.map Grid.ofRows
private theorem box27658_0_gram81_right_eq : splitChild? row27658Orientation.signs box27658_0_gram81_run0 0 0 1 7 (-89695120751237) true = box27658_0_gram81_right := by decide +kernel

private def box27658_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram81_left.bind (run row27658Orientation.signs 18 0x9053954065ba9053b540b084975353415041403143509540b08385715471437180715071))).map Grid.toRows)
private def box27658_0_gram82_run0 : Option (Grid 12) := box27658_0_gram82_run0Rows.map Grid.ofRows
private theorem box27658_0_gram82_run0_eq : (box27658_0_gram81_left.bind (run row27658Orientation.signs 18 0x9053954065ba9053b540b084975353415041403143509540b08385715471437180715071)) = box27658_0_gram82_run0 := by decide +kernel

private theorem box27658_0_gram82_run : box27658_0_gram81_left.bind (run row27658Orientation.signs 18 0x9053954065ba9053b540b084975353415041403143509540b08385715471437180715071) = box27658_0_gram82_run0 :=
  box27658_0_gram82_run0_eq

private def box27658_0_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram82_run0 0 0 0 7 (119775590855072) false).map Grid.toRows)
private def box27658_0_gram82_left : Option (Grid 12) := box27658_0_gram82_leftRows.map Grid.ofRows
private theorem box27658_0_gram82_left_eq : splitChild? row27658Orientation.signs box27658_0_gram82_run0 0 0 0 7 (119775590855072) false = box27658_0_gram82_left := by decide +kernel

private def box27658_0_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram82_run0 0 0 0 7 (119775590855072) true).map Grid.toRows)
private def box27658_0_gram82_right : Option (Grid 12) := box27658_0_gram82_rightRows.map Grid.ofRows
private theorem box27658_0_gram82_right_eq : splitChild? row27658Orientation.signs box27658_0_gram82_run0 0 0 0 7 (119775590855072) true = box27658_0_gram82_right := by decide +kernel

private def box27658_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram82_left.bind (run row27658Orientation.signs 30 0x65a3a352a310a3b9a0b9a9b6b6a5b0a5b593b352a05265bab587b287b2a6a296b763a9b6b6a5a0626532b38452736073763292708270327097407310))).map Grid.toRows)
private def box27658_0_gram83_run0 : Option (Grid 12) := box27658_0_gram83_run0Rows.map Grid.ofRows
private theorem box27658_0_gram83_run0_eq : (box27658_0_gram82_left.bind (run row27658Orientation.signs 30 0x65a3a352a310a3b9a0b9a9b6b6a5b0a5b593b352a05265bab587b287b2a6a296b763a9b6b6a5a0626532b38452736073763292708270327097407310)) = box27658_0_gram83_run0 := by decide +kernel

private theorem box27658_0_gram83_run : box27658_0_gram82_left.bind (run row27658Orientation.signs 30 0x65a3a352a310a3b9a0b9a9b6b6a5b0a5b593b352a05265bab587b287b2a6a296b763a9b6b6a5a0626532b38452736073763292708270327097407310) = box27658_0_gram83_run0 :=
  box27658_0_gram83_run0_eq

def box27658_0_gram83 : Tree 12 := .close 30 0x65a3a352a310a3b9a0b9a9b6b6a5b0a5b593b352a05265bab587b287b2a6a296b763a9b6b6a5a0626532b38452736073763292708270327097407310
private theorem box27658_0_gram83_checked : box27658_0_gram83.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram82_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram83_run (by decide +kernel)

private def box27658_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram82_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_0_gram84_run0 : Option (Grid 12) := box27658_0_gram84_run0Rows.map Grid.ofRows
private theorem box27658_0_gram84_run0_eq : (box27658_0_gram82_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_0_gram84_run0 := by decide +kernel

private theorem box27658_0_gram84_run : box27658_0_gram82_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_0_gram84_run0 :=
  box27658_0_gram84_run0_eq

def box27658_0_gram84 : Tree 12 := .close 1 0x7210
private theorem box27658_0_gram84_checked : box27658_0_gram84.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram82_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram84_run (by decide +kernel)

def box27658_0_gram82 : Tree 12 := .split 18 0x9053954065ba9053b540b084975353415041403143509540b08385715471437180715071 0 7 (119775590855072) box27658_0_gram83 box27658_0_gram84
private theorem box27658_0_gram82_checked : box27658_0_gram82.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram81_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram82_run box27658_0_gram82_left_eq box27658_0_gram82_right_eq box27658_0_gram83_checked box27658_0_gram84_checked

private def box27658_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram81_right.bind (run row27658Orientation.signs 3 0x975395405471))).map Grid.toRows)
private def box27658_0_gram85_run0 : Option (Grid 12) := box27658_0_gram85_run0Rows.map Grid.ofRows
private theorem box27658_0_gram85_run0_eq : (box27658_0_gram81_right.bind (run row27658Orientation.signs 3 0x975395405471)) = box27658_0_gram85_run0 := by decide +kernel

private theorem box27658_0_gram85_run : box27658_0_gram81_right.bind (run row27658Orientation.signs 3 0x975395405471) = box27658_0_gram85_run0 :=
  box27658_0_gram85_run0_eq

private def box27658_0_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram85_run0 0 0 0 7 (119775590855072) false).map Grid.toRows)
private def box27658_0_gram85_left : Option (Grid 12) := box27658_0_gram85_leftRows.map Grid.ofRows
private theorem box27658_0_gram85_left_eq : splitChild? row27658Orientation.signs box27658_0_gram85_run0 0 0 0 7 (119775590855072) false = box27658_0_gram85_left := by decide +kernel

private def box27658_0_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram85_run0 0 0 0 7 (119775590855072) true).map Grid.toRows)
private def box27658_0_gram85_right : Option (Grid 12) := box27658_0_gram85_rightRows.map Grid.ofRows
private theorem box27658_0_gram85_right_eq : splitChild? row27658Orientation.signs box27658_0_gram85_run0 0 0 0 7 (119775590855072) true = box27658_0_gram85_right := by decide +kernel

private def box27658_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram85_left.bind (run row27658Orientation.signs 2 0x61528270))).map Grid.toRows)
private def box27658_0_gram86_run0 : Option (Grid 12) := box27658_0_gram86_run0Rows.map Grid.ofRows
private theorem box27658_0_gram86_run0_eq : (box27658_0_gram85_left.bind (run row27658Orientation.signs 2 0x61528270)) = box27658_0_gram86_run0 := by decide +kernel

private theorem box27658_0_gram86_run : box27658_0_gram85_left.bind (run row27658Orientation.signs 2 0x61528270) = box27658_0_gram86_run0 :=
  box27658_0_gram86_run0_eq

private def box27658_0_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram86_run0 0 0 1 7 (-83678248919181) false).map Grid.toRows)
private def box27658_0_gram86_left : Option (Grid 12) := box27658_0_gram86_leftRows.map Grid.ofRows
private theorem box27658_0_gram86_left_eq : splitChild? row27658Orientation.signs box27658_0_gram86_run0 0 0 1 7 (-83678248919181) false = box27658_0_gram86_left := by decide +kernel

private def box27658_0_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram86_run0 0 0 1 7 (-83678248919181) true).map Grid.toRows)
private def box27658_0_gram86_right : Option (Grid 12) := box27658_0_gram86_rightRows.map Grid.ofRows
private theorem box27658_0_gram86_right_eq : splitChild? row27658Orientation.signs box27658_0_gram86_run0 0 0 1 7 (-83678248919181) true = box27658_0_gram86_right := by decide +kernel

private def box27658_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram86_left.bind (run row27658Orientation.signs 17 0xb184b19365ba9174b593974095409053534140319540b38484715471437150717310))).map Grid.toRows)
private def box27658_0_gram87_run0 : Option (Grid 12) := box27658_0_gram87_run0Rows.map Grid.ofRows
private theorem box27658_0_gram87_run0_eq : (box27658_0_gram86_left.bind (run row27658Orientation.signs 17 0xb184b19365ba9174b593974095409053534140319540b38484715471437150717310)) = box27658_0_gram87_run0 := by decide +kernel

private theorem box27658_0_gram87_run : box27658_0_gram86_left.bind (run row27658Orientation.signs 17 0xb184b19365ba9174b593974095409053534140319540b38484715471437150717310) = box27658_0_gram87_run0 :=
  box27658_0_gram87_run0_eq

private def box27658_0_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram87_run0 0 0 0 7 (114329594707375) false).map Grid.toRows)
private def box27658_0_gram87_left : Option (Grid 12) := box27658_0_gram87_leftRows.map Grid.ofRows
private theorem box27658_0_gram87_left_eq : splitChild? row27658Orientation.signs box27658_0_gram87_run0 0 0 0 7 (114329594707375) false = box27658_0_gram87_left := by decide +kernel

private def box27658_0_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram87_run0 0 0 0 7 (114329594707375) true).map Grid.toRows)
private def box27658_0_gram87_right : Option (Grid 12) := box27658_0_gram87_rightRows.map Grid.ofRows
private theorem box27658_0_gram87_right_eq : splitChild? row27658Orientation.signs box27658_0_gram87_run0 0 0 0 7 (114329594707375) true = box27658_0_gram87_right := by decide +kernel

private def box27658_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram87_left.bind (run row27658Orientation.signs 27 0x50b6b5a6b076b6a5b7636532b6715271507153412170b740b5402130b6a5b0845074b083617380736073763265324371407132707310))).map Grid.toRows)
private def box27658_0_gram88_run0 : Option (Grid 12) := box27658_0_gram88_run0Rows.map Grid.ofRows
private theorem box27658_0_gram88_run0_eq : (box27658_0_gram87_left.bind (run row27658Orientation.signs 27 0x50b6b5a6b076b6a5b7636532b6715271507153412170b740b5402130b6a5b0845074b083617380736073763265324371407132707310)) = box27658_0_gram88_run0 := by decide +kernel

private theorem box27658_0_gram88_run : box27658_0_gram87_left.bind (run row27658Orientation.signs 27 0x50b6b5a6b076b6a5b7636532b6715271507153412170b740b5402130b6a5b0845074b083617380736073763265324371407132707310) = box27658_0_gram88_run0 :=
  box27658_0_gram88_run0_eq

def box27658_0_gram88 : Tree 12 := .close 27 0x50b6b5a6b076b6a5b7636532b6715271507153412170b740b5402130b6a5b0845074b083617380736073763265324371407132707310
private theorem box27658_0_gram88_checked : box27658_0_gram88.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram87_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram88_run (by decide +kernel)

private def box27658_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram87_right.bind (run row27658Orientation.signs 15 0x52a6a253a3b9a397a9b6b6a5b59365329540b38452739053437132707310))).map Grid.toRows)
private def box27658_0_gram89_run0 : Option (Grid 12) := box27658_0_gram89_run0Rows.map Grid.ofRows
private theorem box27658_0_gram89_run0_eq : (box27658_0_gram87_right.bind (run row27658Orientation.signs 15 0x52a6a253a3b9a397a9b6b6a5b59365329540b38452739053437132707310)) = box27658_0_gram89_run0 := by decide +kernel

private theorem box27658_0_gram89_run : box27658_0_gram87_right.bind (run row27658Orientation.signs 15 0x52a6a253a3b9a397a9b6b6a5b59365329540b38452739053437132707310) = box27658_0_gram89_run0 :=
  box27658_0_gram89_run0_eq

def box27658_0_gram89 : Tree 12 := .close 15 0x52a6a253a3b9a397a9b6b6a5b59365329540b38452739053437132707310
private theorem box27658_0_gram89_checked : box27658_0_gram89.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram87_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram89_run (by decide +kernel)

def box27658_0_gram87 : Tree 12 := .split 17 0xb184b19365ba9174b593974095409053534140319540b38484715471437150717310 0 7 (114329594707375) box27658_0_gram88 box27658_0_gram89
private theorem box27658_0_gram87_checked : box27658_0_gram87.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram86_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram87_run box27658_0_gram87_left_eq box27658_0_gram87_right_eq box27658_0_gram88_checked box27658_0_gram89_checked

private def box27658_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram86_right.bind (run row27658Orientation.signs 32 0xb186b176b6a586b4b184b593b193b683b7636471954086b9b376b6a58632653261328671827152712170984065ba619791742174b6734270b7409740b540b084407153414031b384b0838073425386727632847154714371507132707310))).map Grid.toRows)
private def box27658_0_gram90_run0 : Option (Grid 12) := box27658_0_gram90_run0Rows.map Grid.ofRows
private theorem box27658_0_gram90_run0_eq : (box27658_0_gram86_right.bind (run row27658Orientation.signs 32 0xb186b176b6a586b4b184b593b193b683b7636471954086b9b376b6a58632653261328671827152712170984065ba619791742174b6734270b7409740b540b084407153414031b384b0838073425386727632847154714371507132707310)) = box27658_0_gram90_run0 := by decide +kernel

private def box27658_0_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram90_run0.bind (run row27658Orientation.signs 15 0xb186b176b6a586b4b184b593b193b683b7636471954086b9b376b6a58632))).map Grid.toRows)
private def box27658_0_gram90_run32 : Option (Grid 12) := box27658_0_gram90_run32Rows.map Grid.ofRows
private theorem box27658_0_gram90_run32_eq : (box27658_0_gram90_run0.bind (run row27658Orientation.signs 15 0xb186b176b6a586b4b184b593b193b683b7636471954086b9b376b6a58632)) = box27658_0_gram90_run32 := by decide +kernel

private theorem box27658_0_gram90_run : box27658_0_gram86_right.bind (run row27658Orientation.signs 47 0xb186b176b6a586b4b184b593b193b683b7636471954086b9b376b6a58632653261328671827152712170984065ba619791742174b6734270b7409740b540b084407153414031b384b0838073425386727632847154714371507132707310) = box27658_0_gram90_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0xb186b176b6a586b4b184b593b193b683b7636471954086b9b376b6a58632653261328671827152712170984065ba619791742174b6734270b7409740b540b084407153414031b384b0838073425386727632847154714371507132707310 box27658_0_gram90_run0_eq (box27658_0_gram90_run32_eq)

def box27658_0_gram90 : Tree 12 := .close 47 0xb186b176b6a586b4b184b593b193b683b7636471954086b9b376b6a58632653261328671827152712170984065ba619791742174b6734270b7409740b540b084407153414031b384b0838073425386727632847154714371507132707310
private theorem box27658_0_gram90_checked : box27658_0_gram90.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram86_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram90_run (by decide +kernel)

def box27658_0_gram86 : Tree 12 := .split 2 0x61528270 1 7 (-83678248919181) box27658_0_gram87 box27658_0_gram90
private theorem box27658_0_gram86_checked : box27658_0_gram86.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram85_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram86_run box27658_0_gram86_left_eq box27658_0_gram86_right_eq box27658_0_gram87_checked box27658_0_gram90_checked

private def box27658_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram85_right.bind (run row27658Orientation.signs 19 0x974090539540914065bab54053414031b384b084b08386726152763243718071507132707310))).map Grid.toRows)
private def box27658_0_gram91_run0 : Option (Grid 12) := box27658_0_gram91_run0Rows.map Grid.ofRows
private theorem box27658_0_gram91_run0_eq : (box27658_0_gram85_right.bind (run row27658Orientation.signs 19 0x974090539540914065bab54053414031b384b084b08386726152763243718071507132707310)) = box27658_0_gram91_run0 := by decide +kernel

private theorem box27658_0_gram91_run : box27658_0_gram85_right.bind (run row27658Orientation.signs 19 0x974090539540914065bab54053414031b384b084b08386726152763243718071507132707310) = box27658_0_gram91_run0 :=
  box27658_0_gram91_run0_eq

private def box27658_0_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram91_run0 0 0 1 7 (-83678248919181) false).map Grid.toRows)
private def box27658_0_gram91_left : Option (Grid 12) := box27658_0_gram91_leftRows.map Grid.ofRows
private theorem box27658_0_gram91_left_eq : splitChild? row27658Orientation.signs box27658_0_gram91_run0 0 0 1 7 (-83678248919181) false = box27658_0_gram91_left := by decide +kernel

private def box27658_0_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram91_run0 0 0 1 7 (-83678248919181) true).map Grid.toRows)
private def box27658_0_gram91_right : Option (Grid 12) := box27658_0_gram91_rightRows.map Grid.ofRows
private theorem box27658_0_gram91_right_eq : splitChild? row27658Orientation.signs box27658_0_gram91_run0 0 0 1 7 (-83678248919181) true = box27658_0_gram91_right := by decide +kernel

private def box27658_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram91_left.bind (run row27658Orientation.signs 32 0x86b4b68464936352867165ba86b964b961b9b6a5b69552739853653264515341b59095409140b184b084b19365735273617390539143763284715471437180715071407132707310))).map Grid.toRows)
private def box27658_0_gram92_run0 : Option (Grid 12) := box27658_0_gram92_run0Rows.map Grid.ofRows
private theorem box27658_0_gram92_run0_eq : (box27658_0_gram91_left.bind (run row27658Orientation.signs 32 0x86b4b68464936352867165ba86b964b961b9b6a5b69552739853653264515341b59095409140b184b084b19365735273617390539143763284715471437180715071407132707310)) = box27658_0_gram92_run0 := by decide +kernel

private def box27658_0_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram92_run0.bind (run row27658Orientation.signs 4 0x86b4b68464936352))).map Grid.toRows)
private def box27658_0_gram92_run32 : Option (Grid 12) := box27658_0_gram92_run32Rows.map Grid.ofRows
private theorem box27658_0_gram92_run32_eq : (box27658_0_gram92_run0.bind (run row27658Orientation.signs 4 0x86b4b68464936352)) = box27658_0_gram92_run32 := by decide +kernel

private theorem box27658_0_gram92_run : box27658_0_gram91_left.bind (run row27658Orientation.signs 36 0x86b4b68464936352867165ba86b964b961b9b6a5b69552739853653264515341b59095409140b184b084b19365735273617390539143763284715471437180715071407132707310) = box27658_0_gram92_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x86b4b68464936352867165ba86b964b961b9b6a5b69552739853653264515341b59095409140b184b084b19365735273617390539143763284715471437180715071407132707310 box27658_0_gram92_run0_eq (box27658_0_gram92_run32_eq)

def box27658_0_gram92 : Tree 12 := .close 36 0x86b4b68464936352867165ba86b964b961b9b6a5b69552739853653264515341b59095409140b184b084b19365735273617390539143763284715471437180715071407132707310
private theorem box27658_0_gram92_checked : box27658_0_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram91_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram92_run (by decide +kernel)

private def box27658_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram91_right.bind (run row27658Orientation.signs 21 0xb6a565bab590954090539540b184b084b19390536532534140319540b384917485718471547143715071))).map Grid.toRows)
private def box27658_0_gram93_run0 : Option (Grid 12) := box27658_0_gram93_run0Rows.map Grid.ofRows
private theorem box27658_0_gram93_run0_eq : (box27658_0_gram91_right.bind (run row27658Orientation.signs 21 0xb6a565bab590954090539540b184b084b19390536532534140319540b384917485718471547143715071)) = box27658_0_gram93_run0 := by decide +kernel

private theorem box27658_0_gram93_run : box27658_0_gram91_right.bind (run row27658Orientation.signs 21 0xb6a565bab590954090539540b184b084b19390536532534140319540b384917485718471547143715071) = box27658_0_gram93_run0 :=
  box27658_0_gram93_run0_eq

private def box27658_0_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram93_run0 0 0 0 7 (125221587002769) false).map Grid.toRows)
private def box27658_0_gram93_left : Option (Grid 12) := box27658_0_gram93_leftRows.map Grid.ofRows
private theorem box27658_0_gram93_left_eq : splitChild? row27658Orientation.signs box27658_0_gram93_run0 0 0 0 7 (125221587002769) false = box27658_0_gram93_left := by decide +kernel

private def box27658_0_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram93_run0 0 0 0 7 (125221587002769) true).map Grid.toRows)
private def box27658_0_gram93_right : Option (Grid 12) := box27658_0_gram93_rightRows.map Grid.ofRows
private theorem box27658_0_gram93_right_eq : splitChild? row27658Orientation.signs box27658_0_gram93_run0 0 0 0 7 (125221587002769) true = box27658_0_gram93_right := by decide +kernel

private def box27658_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram93_left.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b684b593b683b673b352b7818671647165ba86b961b9b587b187b2a6a296b6a5b593b76392536532b67161b9a9b6b6a5b384917452736173b763763265324371b290987092703270b74097407310))).map Grid.toRows)
private def box27658_0_gram94_run0 : Option (Grid 12) := box27658_0_gram94_run0Rows.map Grid.ofRows
private theorem box27658_0_gram94_run0_eq : (box27658_0_gram93_left.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b684b593b683b673b352b7818671647165ba86b961b9b587b187b2a6a296b6a5b593b76392536532b67161b9a9b6b6a5b384917452736173b763763265324371b290987092703270b74097407310)) = box27658_0_gram94_run0 := by decide +kernel

private def box27658_0_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram94_run0.bind (run row27658Orientation.signs 11 0xb186b176b6a56175b684b593b683b673b352b7818671))).map Grid.toRows)
private def box27658_0_gram94_run32 : Option (Grid 12) := box27658_0_gram94_run32Rows.map Grid.ofRows
private theorem box27658_0_gram94_run32_eq : (box27658_0_gram94_run0.bind (run row27658Orientation.signs 11 0xb186b176b6a56175b684b593b683b673b352b7818671)) = box27658_0_gram94_run32 := by decide +kernel

private theorem box27658_0_gram94_run : box27658_0_gram93_left.bind (run row27658Orientation.signs 43 0xb186b176b6a56175b684b593b683b673b352b7818671647165ba86b961b9b587b187b2a6a296b6a5b593b76392536532b67161b9a9b6b6a5b384917452736173b763763265324371b290987092703270b74097407310) = box27658_0_gram94_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0xb186b176b6a56175b684b593b683b673b352b7818671647165ba86b961b9b587b187b2a6a296b6a5b593b76392536532b67161b9a9b6b6a5b384917452736173b763763265324371b290987092703270b74097407310 box27658_0_gram94_run0_eq (box27658_0_gram94_run32_eq)

def box27658_0_gram94 : Tree 12 := .close 43 0xb186b176b6a56175b684b593b683b673b352b7818671647165ba86b961b9b587b187b2a6a296b6a5b593b76392536532b67161b9a9b6b6a5b384917452736173b763763265324371b290987092703270b74097407310
private theorem box27658_0_gram94_checked : box27658_0_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram93_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram94_run (by decide +kernel)

private def box27658_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram93_right.bind (run row27658Orientation.signs 9 0x65bab5a6b67365737632b7813270b7407310))).map Grid.toRows)
private def box27658_0_gram95_run0 : Option (Grid 12) := box27658_0_gram95_run0Rows.map Grid.ofRows
private theorem box27658_0_gram95_run0_eq : (box27658_0_gram93_right.bind (run row27658Orientation.signs 9 0x65bab5a6b67365737632b7813270b7407310)) = box27658_0_gram95_run0 := by decide +kernel

private theorem box27658_0_gram95_run : box27658_0_gram93_right.bind (run row27658Orientation.signs 9 0x65bab5a6b67365737632b7813270b7407310) = box27658_0_gram95_run0 :=
  box27658_0_gram95_run0_eq

def box27658_0_gram95 : Tree 12 := .close 9 0x65bab5a6b67365737632b7813270b7407310
private theorem box27658_0_gram95_checked : box27658_0_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram93_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram95_run (by decide +kernel)

def box27658_0_gram93 : Tree 12 := .split 21 0xb6a565bab590954090539540b184b084b19390536532534140319540b384917485718471547143715071 0 7 (125221587002769) box27658_0_gram94 box27658_0_gram95
private theorem box27658_0_gram93_checked : box27658_0_gram93.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram91_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram93_run box27658_0_gram93_left_eq box27658_0_gram93_right_eq box27658_0_gram94_checked box27658_0_gram95_checked

def box27658_0_gram91 : Tree 12 := .split 19 0x974090539540914065bab54053414031b384b084b08386726152763243718071507132707310 1 7 (-83678248919181) box27658_0_gram92 box27658_0_gram93
private theorem box27658_0_gram91_checked : box27658_0_gram91.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram85_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram91_run box27658_0_gram91_left_eq box27658_0_gram91_right_eq box27658_0_gram92_checked box27658_0_gram93_checked

def box27658_0_gram85 : Tree 12 := .split 3 0x975395405471 0 7 (119775590855072) box27658_0_gram86 box27658_0_gram91
private theorem box27658_0_gram85_checked : box27658_0_gram85.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram81_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram85_run box27658_0_gram85_left_eq box27658_0_gram85_right_eq box27658_0_gram86_checked box27658_0_gram91_checked

def box27658_0_gram81 : Tree 12 := .split 1 0x7653 1 7 (-89695120751237) box27658_0_gram82 box27658_0_gram85
private theorem box27658_0_gram81_checked : box27658_0_gram81.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram80_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram81_run box27658_0_gram81_left_eq box27658_0_gram81_right_eq box27658_0_gram82_checked box27658_0_gram85_checked

private def box27658_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram80_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_0_gram96_run0 : Option (Grid 12) := box27658_0_gram96_run0Rows.map Grid.ofRows
private theorem box27658_0_gram96_run0_eq : (box27658_0_gram80_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_0_gram96_run0 := by decide +kernel

private theorem box27658_0_gram96_run : box27658_0_gram80_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_0_gram96_run0 :=
  box27658_0_gram96_run0_eq

def box27658_0_gram96 : Tree 12 := .close 1 0x7210
private theorem box27658_0_gram96_checked : box27658_0_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram80_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram96_run (by decide +kernel)

def box27658_0_gram80 : Tree 12 := .split 5 0xb3848541435054715071 0 7 (130667583150466) box27658_0_gram81 box27658_0_gram96
private theorem box27658_0_gram80_checked : box27658_0_gram80.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram78_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram80_run box27658_0_gram80_left_eq box27658_0_gram80_right_eq box27658_0_gram81_checked box27658_0_gram96_checked

def box27658_0_gram78 : Tree 12 := .split 0 0x0 1 7 (-101728864415349) box27658_0_gram79 box27658_0_gram80
private theorem box27658_0_gram78_checked : box27658_0_gram78.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram77_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram78_run box27658_0_gram78_left_eq box27658_0_gram78_right_eq box27658_0_gram79_checked box27658_0_gram80_checked

private def box27658_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram77_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_0_gram97_run0 : Option (Grid 12) := box27658_0_gram97_run0Rows.map Grid.ofRows
private theorem box27658_0_gram97_run0_eq : (box27658_0_gram77_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_0_gram97_run0 := by decide +kernel

private theorem box27658_0_gram97_run : box27658_0_gram77_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_0_gram97_run0 :=
  box27658_0_gram97_run0_eq

def box27658_0_gram97 : Tree 12 := .close 1 0x7210
private theorem box27658_0_gram97_checked : box27658_0_gram97.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram77_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram97_run (by decide +kernel)

def box27658_0_gram77 : Tree 12 := .split 1 0x8071 0 7 (152451567741255) box27658_0_gram78 box27658_0_gram97
theorem box27658_0_gram77_checked : box27658_0_gram77.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram76_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram77_run box27658_0_gram77_left_eq box27658_0_gram77_right_eq box27658_0_gram78_checked box27658_0_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

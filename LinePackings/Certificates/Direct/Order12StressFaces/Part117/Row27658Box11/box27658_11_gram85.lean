module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

/-! # Gram checks for row 27658 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram53_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_11_gram85_run0 : Option (Grid 12) := box27658_11_gram85_run0Rows.map Grid.ofRows
private theorem box27658_11_gram85_run0_eq : (box27658_11_gram53_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_11_gram85_run0 := by decide +kernel

private theorem box27658_11_gram85_run : box27658_11_gram53_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_11_gram85_run0 :=
  box27658_11_gram85_run0_eq

private def box27658_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram85_run0 0 0 1 7 (-103857954392577) false).map Grid.toRows)
private def box27658_11_gram85_left : Option (Grid 12) := box27658_11_gram85_leftRows.map Grid.ofRows
private theorem box27658_11_gram85_left_eq : splitChild? row27658Orientation.signs box27658_11_gram85_run0 0 0 1 7 (-103857954392577) false = box27658_11_gram85_left := by decide +kernel

private def box27658_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram85_run0 0 0 1 7 (-103857954392577) true).map Grid.toRows)
private def box27658_11_gram85_right : Option (Grid 12) := box27658_11_gram85_rightRows.map Grid.ofRows
private theorem box27658_11_gram85_right_eq : splitChild? row27658Orientation.signs box27658_11_gram85_run0 0 0 1 7 (-103857954392577) true = box27658_11_gram85_right := by decide +kernel

private def box27658_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram85_left.bind (run row27658Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27658_11_gram86_run0 : Option (Grid 12) := box27658_11_gram86_run0Rows.map Grid.ofRows
private theorem box27658_11_gram86_run0_eq : (box27658_11_gram85_left.bind (run row27658Orientation.signs 3 0x435054715071)) = box27658_11_gram86_run0 := by decide +kernel

private theorem box27658_11_gram86_run : box27658_11_gram85_left.bind (run row27658Orientation.signs 3 0x435054715071) = box27658_11_gram86_run0 :=
  box27658_11_gram86_run0_eq

private def box27658_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram86_run0 0 0 0 7 (102608086506629) false).map Grid.toRows)
private def box27658_11_gram86_left : Option (Grid 12) := box27658_11_gram86_leftRows.map Grid.ofRows
private theorem box27658_11_gram86_left_eq : splitChild? row27658Orientation.signs box27658_11_gram86_run0 0 0 0 7 (102608086506629) false = box27658_11_gram86_left := by decide +kernel

private def box27658_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram86_run0 0 0 0 7 (102608086506629) true).map Grid.toRows)
private def box27658_11_gram86_right : Option (Grid 12) := box27658_11_gram86_rightRows.map Grid.ofRows
private theorem box27658_11_gram86_right_eq : splitChild? row27658Orientation.signs box27658_11_gram86_run0 0 0 0 7 (102608086506629) true = box27658_11_gram86_right := by decide +kernel

private def box27658_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram86_left.bind (run row27658Orientation.signs 17 0x954065bab5939053954050739053534140319540b384827321737632437132707310))).map Grid.toRows)
private def box27658_11_gram87_run0 : Option (Grid 12) := box27658_11_gram87_run0Rows.map Grid.ofRows
private theorem box27658_11_gram87_run0_eq : (box27658_11_gram86_left.bind (run row27658Orientation.signs 17 0x954065bab5939053954050739053534140319540b384827321737632437132707310)) = box27658_11_gram87_run0 := by decide +kernel

private theorem box27658_11_gram87_run : box27658_11_gram86_left.bind (run row27658Orientation.signs 17 0x954065bab5939053954050739053534140319540b384827321737632437132707310) = box27658_11_gram87_run0 :=
  box27658_11_gram87_run0_eq

private def box27658_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram87_run0 0 0 1 7 (-109455238963111) false).map Grid.toRows)
private def box27658_11_gram87_left : Option (Grid 12) := box27658_11_gram87_leftRows.map Grid.ofRows
private theorem box27658_11_gram87_left_eq : splitChild? row27658Orientation.signs box27658_11_gram87_run0 0 0 1 7 (-109455238963111) false = box27658_11_gram87_left := by decide +kernel

private def box27658_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram87_run0 0 0 1 7 (-109455238963111) true).map Grid.toRows)
private def box27658_11_gram87_right : Option (Grid 12) := box27658_11_gram87_rightRows.map Grid.ofRows
private theorem box27658_11_gram87_right_eq : splitChild? row27658Orientation.signs box27658_11_gram87_run0 0 0 1 7 (-109455238963111) true = box27658_11_gram87_right := by decide +kernel

private def box27658_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram87_left.bind (run row27658Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27658_11_gram88_run0 : Option (Grid 12) := box27658_11_gram88_run0Rows.map Grid.ofRows
private theorem box27658_11_gram88_run0_eq : (box27658_11_gram87_left.bind (run row27658Orientation.signs 1 0x3071)) = box27658_11_gram88_run0 := by decide +kernel

private theorem box27658_11_gram88_run : box27658_11_gram87_left.bind (run row27658Orientation.signs 1 0x3071) = box27658_11_gram88_run0 :=
  box27658_11_gram88_run0_eq

def box27658_11_gram88 : Tree 12 := .close 1 0x3071
private theorem box27658_11_gram88_checked : box27658_11_gram88.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram87_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram88_run (by decide +kernel)

private def box27658_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram87_right.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b193a763a7537653a352635265baa3b9a397a9b6b6a5b695a2659174b593b7909740954065bab6a5b695b593b0836573527390535341504140319540b3849053547143715071))).map Grid.toRows)
private def box27658_11_gram89_run0 : Option (Grid 12) := box27658_11_gram89_run0Rows.map Grid.ofRows
private theorem box27658_11_gram89_run0_eq : (box27658_11_gram87_right.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b193a763a7537653a352635265baa3b9a397a9b6b6a5b695a2659174b593b7909740954065bab6a5b695b593b0836573527390535341504140319540b3849053547143715071)) = box27658_11_gram89_run0 := by decide +kernel

private def box27658_11_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram89_run0.bind (run row27658Orientation.signs 13 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b193a763a753))).map Grid.toRows)
private def box27658_11_gram89_run32 : Option (Grid 12) := box27658_11_gram89_run32Rows.map Grid.ofRows
private theorem box27658_11_gram89_run32_eq : (box27658_11_gram89_run0.bind (run row27658Orientation.signs 13 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b193a763a753)) = box27658_11_gram89_run32 := by decide +kernel

private theorem box27658_11_gram89_run : box27658_11_gram87_right.bind (run row27658Orientation.signs 45 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b193a763a7537653a352635265baa3b9a397a9b6b6a5b695a2659174b593b7909740954065bab6a5b695b593b0836573527390535341504140319540b3849053547143715071) = box27658_11_gram89_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b193a763a7537653a352635265baa3b9a397a9b6b6a5b695a2659174b593b7909740954065bab6a5b695b593b0836573527390535341504140319540b3849053547143715071 box27658_11_gram89_run0_eq (box27658_11_gram89_run32_eq)

def box27658_11_gram89 : Tree 12 := .close 45 0x21b8b1a7b287a796b7a5b2a5a975a175a26565a3b193a763a7537653a352635265baa3b9a397a9b6b6a5b695a2659174b593b7909740954065bab6a5b695b593b0836573527390535341504140319540b3849053547143715071
private theorem box27658_11_gram89_checked : box27658_11_gram89.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram87_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram89_run (by decide +kernel)

def box27658_11_gram87 : Tree 12 := .split 17 0x954065bab5939053954050739053534140319540b384827321737632437132707310 1 7 (-109455238963111) box27658_11_gram88 box27658_11_gram89
private theorem box27658_11_gram87_checked : box27658_11_gram87.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram86_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram87_run box27658_11_gram87_left_eq box27658_11_gram87_right_eq box27658_11_gram88_checked box27658_11_gram89_checked

private def box27658_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram86_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_11_gram90_run0 : Option (Grid 12) := box27658_11_gram90_run0Rows.map Grid.ofRows
private theorem box27658_11_gram90_run0_eq : (box27658_11_gram86_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_11_gram90_run0 := by decide +kernel

private theorem box27658_11_gram90_run : box27658_11_gram86_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_11_gram90_run0 :=
  box27658_11_gram90_run0_eq

def box27658_11_gram90 : Tree 12 := .close 1 0x7210
private theorem box27658_11_gram90_checked : box27658_11_gram90.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram86_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram90_run (by decide +kernel)

def box27658_11_gram86 : Tree 12 := .split 3 0x435054715071 0 7 (102608086506629) box27658_11_gram87 box27658_11_gram90
private theorem box27658_11_gram86_checked : box27658_11_gram86.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram85_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram86_run box27658_11_gram86_left_eq box27658_11_gram86_right_eq box27658_11_gram87_checked box27658_11_gram90_checked

private def box27658_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram85_right.bind (run row27658Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27658_11_gram91_run0 : Option (Grid 12) := box27658_11_gram91_run0Rows.map Grid.ofRows
private theorem box27658_11_gram91_run0_eq : (box27658_11_gram85_right.bind (run row27658Orientation.signs 3 0x435054715071)) = box27658_11_gram91_run0 := by decide +kernel

private theorem box27658_11_gram91_run : box27658_11_gram85_right.bind (run row27658Orientation.signs 3 0x435054715071) = box27658_11_gram91_run0 :=
  box27658_11_gram91_run0_eq

private def box27658_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram91_run0 0 0 0 7 (102608086506629) false).map Grid.toRows)
private def box27658_11_gram91_left : Option (Grid 12) := box27658_11_gram91_leftRows.map Grid.ofRows
private theorem box27658_11_gram91_left_eq : splitChild? row27658Orientation.signs box27658_11_gram91_run0 0 0 0 7 (102608086506629) false = box27658_11_gram91_left := by decide +kernel

private def box27658_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram91_run0 0 0 0 7 (102608086506629) true).map Grid.toRows)
private def box27658_11_gram91_right : Option (Grid 12) := box27658_11_gram91_rightRows.map Grid.ofRows
private theorem box27658_11_gram91_right_eq : splitChild? row27658Orientation.signs box27658_11_gram91_run0 0 0 0 7 (102608086506629) true = box27658_11_gram91_right := by decide +kernel

private def box27658_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram91_left.bind (run row27658Orientation.signs 6 0x423140312130437132707310))).map Grid.toRows)
private def box27658_11_gram92_run0 : Option (Grid 12) := box27658_11_gram92_run0Rows.map Grid.ofRows
private theorem box27658_11_gram92_run0_eq : (box27658_11_gram91_left.bind (run row27658Orientation.signs 6 0x423140312130437132707310)) = box27658_11_gram92_run0 := by decide +kernel

private theorem box27658_11_gram92_run : box27658_11_gram91_left.bind (run row27658Orientation.signs 6 0x423140312130437132707310) = box27658_11_gram92_run0 :=
  box27658_11_gram92_run0_eq

private def box27658_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram92_run0 0 0 1 7 (-98260669822043) false).map Grid.toRows)
private def box27658_11_gram92_left : Option (Grid 12) := box27658_11_gram92_leftRows.map Grid.ofRows
private theorem box27658_11_gram92_left_eq : splitChild? row27658Orientation.signs box27658_11_gram92_run0 0 0 1 7 (-98260669822043) false = box27658_11_gram92_left := by decide +kernel

private def box27658_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram92_run0 0 0 1 7 (-98260669822043) true).map Grid.toRows)
private def box27658_11_gram92_right : Option (Grid 12) := box27658_11_gram92_rightRows.map Grid.ofRows
private theorem box27658_11_gram92_right_eq : splitChild? row27658Orientation.signs box27658_11_gram92_run0 0 0 1 7 (-98260669822043) true = box27658_11_gram92_right := by decide +kernel

private def box27658_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram92_left.bind (run row27658Orientation.signs 11 0x9540b0839053534140319540b3845471437150717310))).map Grid.toRows)
private def box27658_11_gram93_run0 : Option (Grid 12) := box27658_11_gram93_run0Rows.map Grid.ofRows
private theorem box27658_11_gram93_run0_eq : (box27658_11_gram92_left.bind (run row27658Orientation.signs 11 0x9540b0839053534140319540b3845471437150717310)) = box27658_11_gram93_run0 := by decide +kernel

private theorem box27658_11_gram93_run : box27658_11_gram92_left.bind (run row27658Orientation.signs 11 0x9540b0839053534140319540b3845471437150717310) = box27658_11_gram93_run0 :=
  box27658_11_gram93_run0_eq

private def box27658_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram93_run0 0 0 0 7 (97100078213662) false).map Grid.toRows)
private def box27658_11_gram93_left : Option (Grid 12) := box27658_11_gram93_leftRows.map Grid.ofRows
private theorem box27658_11_gram93_left_eq : splitChild? row27658Orientation.signs box27658_11_gram93_run0 0 0 0 7 (97100078213662) false = box27658_11_gram93_left := by decide +kernel

private def box27658_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram93_run0 0 0 0 7 (97100078213662) true).map Grid.toRows)
private def box27658_11_gram93_right : Option (Grid 12) := box27658_11_gram93_rightRows.map Grid.ofRows
private theorem box27658_11_gram93_right_eq : splitChild? row27658Orientation.signs box27658_11_gram93_run0 0 0 0 7 (97100078213662) true = box27658_11_gram93_right := by decide +kernel

private def box27658_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram93_left.bind (run row27658Orientation.signs 32 0x65bab69565bab69565bab695b19365ba9174b593954090539270974095409053653295405273905350715341403195402130b38450734371b2909270327097407310))).map Grid.toRows)
private def box27658_11_gram94_run0 : Option (Grid 12) := box27658_11_gram94_run0Rows.map Grid.ofRows
private theorem box27658_11_gram94_run0_eq : (box27658_11_gram93_left.bind (run row27658Orientation.signs 32 0x65bab69565bab69565bab695b19365ba9174b593954090539270974095409053653295405273905350715341403195402130b38450734371b2909270327097407310)) = box27658_11_gram94_run0 := by decide +kernel

private def box27658_11_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram94_run0.bind (run row27658Orientation.signs 1 0x65ba))).map Grid.toRows)
private def box27658_11_gram94_run32 : Option (Grid 12) := box27658_11_gram94_run32Rows.map Grid.ofRows
private theorem box27658_11_gram94_run32_eq : (box27658_11_gram94_run0.bind (run row27658Orientation.signs 1 0x65ba)) = box27658_11_gram94_run32 := by decide +kernel

private theorem box27658_11_gram94_run : box27658_11_gram93_left.bind (run row27658Orientation.signs 33 0x65bab69565bab69565bab695b19365ba9174b593954090539270974095409053653295405273905350715341403195402130b38450734371b2909270327097407310) = box27658_11_gram94_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x65bab69565bab69565bab695b19365ba9174b593954090539270974095409053653295405273905350715341403195402130b38450734371b2909270327097407310 box27658_11_gram94_run0_eq (box27658_11_gram94_run32_eq)

private def box27658_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram94_run32 0 0 1 7 (-101059312107310) false).map Grid.toRows)
private def box27658_11_gram94_left : Option (Grid 12) := box27658_11_gram94_leftRows.map Grid.ofRows
private theorem box27658_11_gram94_left_eq : splitChild? row27658Orientation.signs box27658_11_gram94_run32 0 0 1 7 (-101059312107310) false = box27658_11_gram94_left := by decide +kernel

private def box27658_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram94_run32 0 0 1 7 (-101059312107310) true).map Grid.toRows)
private def box27658_11_gram94_right : Option (Grid 12) := box27658_11_gram94_rightRows.map Grid.ofRows
private theorem box27658_11_gram94_right_eq : splitChild? row27658Orientation.signs box27658_11_gram94_run32 0 0 1 7 (-101059312107310) true = box27658_11_gram94_right := by decide +kernel

private def box27658_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram94_left.bind (run row27658Orientation.signs 21 0x95636352954065bab6a5b695b593657352739053534140319540b3847632547143715071407132707310))).map Grid.toRows)
private def box27658_11_gram95_run0 : Option (Grid 12) := box27658_11_gram95_run0Rows.map Grid.ofRows
private theorem box27658_11_gram95_run0_eq : (box27658_11_gram94_left.bind (run row27658Orientation.signs 21 0x95636352954065bab6a5b695b593657352739053534140319540b3847632547143715071407132707310)) = box27658_11_gram95_run0 := by decide +kernel

private theorem box27658_11_gram95_run : box27658_11_gram94_left.bind (run row27658Orientation.signs 21 0x95636352954065bab6a5b695b593657352739053534140319540b3847632547143715071407132707310) = box27658_11_gram95_run0 :=
  box27658_11_gram95_run0_eq

def box27658_11_gram95 : Tree 12 := .close 21 0x95636352954065bab6a5b695b593657352739053534140319540b3847632547143715071407132707310
private theorem box27658_11_gram95_checked : box27658_11_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram94_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram95_run (by decide +kernel)

private def box27658_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram94_right.bind (run row27658Orientation.signs 32 0x9562954065bab593925390535341b6219540b296b6a5b695b384b284b184b19391739253905365326132b28184715471437182715271427150714071327021707310))).map Grid.toRows)
private def box27658_11_gram96_run0 : Option (Grid 12) := box27658_11_gram96_run0Rows.map Grid.ofRows
private theorem box27658_11_gram96_run0_eq : (box27658_11_gram94_right.bind (run row27658Orientation.signs 32 0x9562954065bab593925390535341b6219540b296b6a5b695b384b284b184b19391739253905365326132b28184715471437182715271427150714071327021707310)) = box27658_11_gram96_run0 := by decide +kernel

private def box27658_11_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram96_run0.bind (run row27658Orientation.signs 1 0x9562))).map Grid.toRows)
private def box27658_11_gram96_run32 : Option (Grid 12) := box27658_11_gram96_run32Rows.map Grid.ofRows
private theorem box27658_11_gram96_run32_eq : (box27658_11_gram96_run0.bind (run row27658Orientation.signs 1 0x9562)) = box27658_11_gram96_run32 := by decide +kernel

private theorem box27658_11_gram96_run : box27658_11_gram94_right.bind (run row27658Orientation.signs 33 0x9562954065bab593925390535341b6219540b296b6a5b695b384b284b184b19391739253905365326132b28184715471437182715271427150714071327021707310) = box27658_11_gram96_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x9562954065bab593925390535341b6219540b296b6a5b695b384b284b184b19391739253905365326132b28184715471437182715271427150714071327021707310 box27658_11_gram96_run0_eq (box27658_11_gram96_run32_eq)

def box27658_11_gram96 : Tree 12 := .close 33 0x9562954065bab593925390535341b6219540b296b6a5b695b384b284b184b19391739253905365326132b28184715471437182715271427150714071327021707310
private theorem box27658_11_gram96_checked : box27658_11_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram94_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram96_run (by decide +kernel)

def box27658_11_gram94 : Tree 12 := .split 33 0x65bab69565bab69565bab695b19365ba9174b593954090539270974095409053653295405273905350715341403195402130b38450734371b2909270327097407310 1 7 (-101059312107310) box27658_11_gram95 box27658_11_gram96
private theorem box27658_11_gram94_checked : box27658_11_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram93_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram94_run box27658_11_gram94_left_eq box27658_11_gram94_right_eq box27658_11_gram95_checked box27658_11_gram96_checked

private def box27658_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram93_right.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a56175a265b593b193b7409540914065bab6a5b695b593b08365735273534140319540b384827361732173507390539143763265324371827150714071b29092703270217097407310))).map Grid.toRows)
private def box27658_11_gram97_run0 : Option (Grid 12) := box27658_11_gram97_run0Rows.map Grid.ofRows
private theorem box27658_11_gram97_run0_eq : (box27658_11_gram93_right.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a56175a265b593b193b7409540914065bab6a5b695b593b08365735273534140319540b384827361732173507390539143763265324371827150714071b29092703270217097407310)) = box27658_11_gram97_run0 := by decide +kernel

private def box27658_11_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram97_run0.bind (run row27658Orientation.signs 8 0x21b8b176b6a5b2a56175a265b593b193))).map Grid.toRows)
private def box27658_11_gram97_run32 : Option (Grid 12) := box27658_11_gram97_run32Rows.map Grid.ofRows
private theorem box27658_11_gram97_run32_eq : (box27658_11_gram97_run0.bind (run row27658Orientation.signs 8 0x21b8b176b6a5b2a56175a265b593b193)) = box27658_11_gram97_run32 := by decide +kernel

private theorem box27658_11_gram97_run : box27658_11_gram93_right.bind (run row27658Orientation.signs 40 0x21b8b176b6a5b2a56175a265b593b193b7409540914065bab6a5b695b593b08365735273534140319540b384827361732173507390539143763265324371827150714071b29092703270217097407310) = box27658_11_gram97_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x21b8b176b6a5b2a56175a265b593b193b7409540914065bab6a5b695b593b08365735273534140319540b384827361732173507390539143763265324371827150714071b29092703270217097407310 box27658_11_gram97_run0_eq (box27658_11_gram97_run32_eq)

def box27658_11_gram97 : Tree 12 := .close 40 0x21b8b176b6a5b2a56175a265b593b193b7409540914065bab6a5b695b593b08365735273534140319540b384827361732173507390539143763265324371827150714071b29092703270217097407310
private theorem box27658_11_gram97_checked : box27658_11_gram97.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram93_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram97_run (by decide +kernel)

def box27658_11_gram93 : Tree 12 := .split 11 0x9540b0839053534140319540b3845471437150717310 0 7 (97100078213662) box27658_11_gram94 box27658_11_gram97
private theorem box27658_11_gram93_checked : box27658_11_gram93.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram92_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram93_run box27658_11_gram93_left_eq box27658_11_gram93_right_eq box27658_11_gram94_checked box27658_11_gram97_checked

private def box27658_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram92_right.bind (run row27658Orientation.signs 19 0xb184b19390539175917497409540905395409053534150419540b38484715471437150714071))).map Grid.toRows)
private def box27658_11_gram98_run0 : Option (Grid 12) := box27658_11_gram98_run0Rows.map Grid.ofRows
private theorem box27658_11_gram98_run0_eq : (box27658_11_gram92_right.bind (run row27658Orientation.signs 19 0xb184b19390539175917497409540905395409053534150419540b38484715471437150714071)) = box27658_11_gram98_run0 := by decide +kernel

private theorem box27658_11_gram98_run : box27658_11_gram92_right.bind (run row27658Orientation.signs 19 0xb184b19390539175917497409540905395409053534150419540b38484715471437150714071) = box27658_11_gram98_run0 :=
  box27658_11_gram98_run0_eq

private def box27658_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram98_run0 0 0 0 7 (97100078213662) false).map Grid.toRows)
private def box27658_11_gram98_left : Option (Grid 12) := box27658_11_gram98_leftRows.map Grid.ofRows
private theorem box27658_11_gram98_left_eq : splitChild? row27658Orientation.signs box27658_11_gram98_run0 0 0 0 7 (97100078213662) false = box27658_11_gram98_left := by decide +kernel

private def box27658_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram98_run0 0 0 0 7 (97100078213662) true).map Grid.toRows)
private def box27658_11_gram98_right : Option (Grid 12) := box27658_11_gram98_rightRows.map Grid.ofRows
private theorem box27658_11_gram98_right_eq : splitChild? row27658Orientation.signs box27658_11_gram98_run0 0 0 0 7 (97100078213662) true = box27658_11_gram98_right := by decide +kernel

private def box27658_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram98_left.bind (run row27658Orientation.signs 32 0x9563635265bab5a6b6a56395b593b621b321954065bab296b6a5b593b193925390536152b62192709740954065bab2969174b59392539053b62197409540b296b2849253905365326132b2815271427150715341b29092708270217095402130b3845074b08380734371407132707310))).map Grid.toRows)
private def box27658_11_gram99_run0 : Option (Grid 12) := box27658_11_gram99_run0Rows.map Grid.ofRows
private theorem box27658_11_gram99_run0_eq : (box27658_11_gram98_left.bind (run row27658Orientation.signs 32 0x9563635265bab5a6b6a56395b593b621b321954065bab296b6a5b593b193925390536152b62192709740954065bab2969174b59392539053b62197409540b296b2849253905365326132b2815271427150715341b29092708270217095402130b3845074b08380734371407132707310)) = box27658_11_gram99_run0 := by decide +kernel

private def box27658_11_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram99_run0.bind (run row27658Orientation.signs 24 0x9563635265bab5a6b6a56395b593b621b321954065bab296b6a5b593b193925390536152b62192709740954065bab296))).map Grid.toRows)
private def box27658_11_gram99_run32 : Option (Grid 12) := box27658_11_gram99_run32Rows.map Grid.ofRows
private theorem box27658_11_gram99_run32_eq : (box27658_11_gram99_run0.bind (run row27658Orientation.signs 24 0x9563635265bab5a6b6a56395b593b621b321954065bab296b6a5b593b193925390536152b62192709740954065bab296)) = box27658_11_gram99_run32 := by decide +kernel

private theorem box27658_11_gram99_run : box27658_11_gram98_left.bind (run row27658Orientation.signs 56 0x9563635265bab5a6b6a56395b593b621b321954065bab296b6a5b593b193925390536152b62192709740954065bab2969174b59392539053b62197409540b296b2849253905365326132b2815271427150715341b29092708270217095402130b3845074b08380734371407132707310) = box27658_11_gram99_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0x9563635265bab5a6b6a56395b593b621b321954065bab296b6a5b593b193925390536152b62192709740954065bab2969174b59392539053b62197409540b296b2849253905365326132b2815271427150715341b29092708270217095402130b3845074b08380734371407132707310 box27658_11_gram99_run0_eq (box27658_11_gram99_run32_eq)

def box27658_11_gram99 : Tree 12 := .close 56 0x9563635265bab5a6b6a56395b593b621b321954065bab296b6a5b593b193925390536152b62192709740954065bab2969174b59392539053b62197409540b296b2849253905365326132b2815271427150715341b29092708270217095402130b3845074b08380734371407132707310
private theorem box27658_11_gram99_checked : box27658_11_gram99.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram98_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram99_run (by decide +kernel)

private def box27658_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram98_right.bind (run row27658Orientation.signs 15 0xb593954090539540217450739053534142709540b3844371507140717310))).map Grid.toRows)
private def box27658_11_gram100_run0 : Option (Grid 12) := box27658_11_gram100_run0Rows.map Grid.ofRows
private theorem box27658_11_gram100_run0_eq : (box27658_11_gram98_right.bind (run row27658Orientation.signs 15 0xb593954090539540217450739053534142709540b3844371507140717310)) = box27658_11_gram100_run0 := by decide +kernel

private theorem box27658_11_gram100_run : box27658_11_gram98_right.bind (run row27658Orientation.signs 15 0xb593954090539540217450739053534142709540b3844371507140717310) = box27658_11_gram100_run0 :=
  box27658_11_gram100_run0_eq

private def box27658_11_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram100_run0 0 0 1 7 (-95462027536776) false).map Grid.toRows)
private def box27658_11_gram100_left : Option (Grid 12) := box27658_11_gram100_leftRows.map Grid.ofRows
private theorem box27658_11_gram100_left_eq : splitChild? row27658Orientation.signs box27658_11_gram100_run0 0 0 1 7 (-95462027536776) false = box27658_11_gram100_left := by decide +kernel

private def box27658_11_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram100_run0 0 0 1 7 (-95462027536776) true).map Grid.toRows)
private def box27658_11_gram100_right : Option (Grid 12) := box27658_11_gram100_rightRows.map Grid.ofRows
private theorem box27658_11_gram100_right_eq : splitChild? row27658Orientation.signs box27658_11_gram100_run0 0 0 1 7 (-95462027536776) true = box27658_11_gram100_right := by decide +kernel

private def box27658_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram100_left.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a5a265b593659395626352615282715271b790927021709740954065bab296b6a5b6952174b593b08365739253905350715341504142709540b3845073905376326532547143715071407132707310))).map Grid.toRows)
private def box27658_11_gram101_run0 : Option (Grid 12) := box27658_11_gram101_run0Rows.map Grid.ofRows
private theorem box27658_11_gram101_run0_eq : (box27658_11_gram100_left.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a5a265b593659395626352615282715271b790927021709740954065bab296b6a5b6952174b593b08365739253905350715341504142709540b3845073905376326532547143715071407132707310)) = box27658_11_gram101_run0 := by decide +kernel

private def box27658_11_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram101_run0.bind (run row27658Orientation.signs 11 0x21b8b176b6a5b2a5a265b59365939562635261528271))).map Grid.toRows)
private def box27658_11_gram101_run32 : Option (Grid 12) := box27658_11_gram101_run32Rows.map Grid.ofRows
private theorem box27658_11_gram101_run32_eq : (box27658_11_gram101_run0.bind (run row27658Orientation.signs 11 0x21b8b176b6a5b2a5a265b59365939562635261528271)) = box27658_11_gram101_run32 := by decide +kernel

private theorem box27658_11_gram101_run : box27658_11_gram100_left.bind (run row27658Orientation.signs 43 0x21b8b176b6a5b2a5a265b593659395626352615282715271b790927021709740954065bab296b6a5b6952174b593b08365739253905350715341504142709540b3845073905376326532547143715071407132707310) = box27658_11_gram101_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x21b8b176b6a5b2a5a265b593659395626352615282715271b790927021709740954065bab296b6a5b6952174b593b08365739253905350715341504142709540b3845073905376326532547143715071407132707310 box27658_11_gram101_run0_eq (box27658_11_gram101_run32_eq)

def box27658_11_gram101 : Tree 12 := .close 43 0x21b8b176b6a5b2a5a265b593659395626352615282715271b790927021709740954065bab296b6a5b6952174b593b08365739253905350715341504142709540b3845073905376326532547143715071407132707310
private theorem box27658_11_gram101_checked : box27658_11_gram101.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram100_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram101_run (by decide +kernel)

private def box27658_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram100_right.bind (run row27658Orientation.signs 26 0x965395626352954065bab6a5b695b5939253905365325341954065bab695b3849053653254714371527150714071327021707310))).map Grid.toRows)
private def box27658_11_gram102_run0 : Option (Grid 12) := box27658_11_gram102_run0Rows.map Grid.ofRows
private theorem box27658_11_gram102_run0_eq : (box27658_11_gram100_right.bind (run row27658Orientation.signs 26 0x965395626352954065bab6a5b695b5939253905365325341954065bab695b3849053653254714371527150714071327021707310)) = box27658_11_gram102_run0 := by decide +kernel

private theorem box27658_11_gram102_run : box27658_11_gram100_right.bind (run row27658Orientation.signs 26 0x965395626352954065bab6a5b695b5939253905365325341954065bab695b3849053653254714371527150714071327021707310) = box27658_11_gram102_run0 :=
  box27658_11_gram102_run0_eq

def box27658_11_gram102 : Tree 12 := .close 26 0x965395626352954065bab6a5b695b5939253905365325341954065bab695b3849053653254714371527150714071327021707310
private theorem box27658_11_gram102_checked : box27658_11_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram100_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram102_run (by decide +kernel)

def box27658_11_gram100 : Tree 12 := .split 15 0xb593954090539540217450739053534142709540b3844371507140717310 1 7 (-95462027536776) box27658_11_gram101 box27658_11_gram102
private theorem box27658_11_gram100_checked : box27658_11_gram100.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram98_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram100_run box27658_11_gram100_left_eq box27658_11_gram100_right_eq box27658_11_gram101_checked box27658_11_gram102_checked

def box27658_11_gram98 : Tree 12 := .split 19 0xb184b19390539175917497409540905395409053534150419540b38484715471437150714071 0 7 (97100078213662) box27658_11_gram99 box27658_11_gram100
private theorem box27658_11_gram98_checked : box27658_11_gram98.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram92_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram98_run box27658_11_gram98_left_eq box27658_11_gram98_right_eq box27658_11_gram99_checked box27658_11_gram100_checked

def box27658_11_gram92 : Tree 12 := .split 6 0x423140312130437132707310 1 7 (-98260669822043) box27658_11_gram93 box27658_11_gram98
private theorem box27658_11_gram92_checked : box27658_11_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram91_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram92_run box27658_11_gram92_left_eq box27658_11_gram92_right_eq box27658_11_gram93_checked box27658_11_gram98_checked

private def box27658_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram91_right.bind (run row27658Orientation.signs 12 0x954053415041403182707632437180715071327021707310))).map Grid.toRows)
private def box27658_11_gram103_run0 : Option (Grid 12) := box27658_11_gram103_run0Rows.map Grid.ofRows
private theorem box27658_11_gram103_run0_eq : (box27658_11_gram91_right.bind (run row27658Orientation.signs 12 0x954053415041403182707632437180715071327021707310)) = box27658_11_gram103_run0 := by decide +kernel

private theorem box27658_11_gram103_run : box27658_11_gram91_right.bind (run row27658Orientation.signs 12 0x954053415041403182707632437180715071327021707310) = box27658_11_gram103_run0 :=
  box27658_11_gram103_run0_eq

private def box27658_11_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram103_run0 0 0 1 7 (-98260669822043) false).map Grid.toRows)
private def box27658_11_gram103_left : Option (Grid 12) := box27658_11_gram103_leftRows.map Grid.ofRows
private theorem box27658_11_gram103_left_eq : splitChild? row27658Orientation.signs box27658_11_gram103_run0 0 0 1 7 (-98260669822043) false = box27658_11_gram103_left := by decide +kernel

private def box27658_11_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram103_run0 0 0 1 7 (-98260669822043) true).map Grid.toRows)
private def box27658_11_gram103_right : Option (Grid 12) := box27658_11_gram103_rightRows.map Grid.ofRows
private theorem box27658_11_gram103_right_eq : splitChild? row27658Orientation.signs box27658_11_gram103_run0 0 0 1 7 (-98260669822043) true = box27658_11_gram103_right := by decide +kernel

private def box27658_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram103_left.bind (run row27658Orientation.signs 17 0x65bab5a6b6a5b695b59365737632534132709540b384905354714371507140717310))).map Grid.toRows)
private def box27658_11_gram104_run0 : Option (Grid 12) := box27658_11_gram104_run0Rows.map Grid.ofRows
private theorem box27658_11_gram104_run0_eq : (box27658_11_gram103_left.bind (run row27658Orientation.signs 17 0x65bab5a6b6a5b695b59365737632534132709540b384905354714371507140717310)) = box27658_11_gram104_run0 := by decide +kernel

private theorem box27658_11_gram104_run : box27658_11_gram103_left.bind (run row27658Orientation.signs 17 0x65bab5a6b6a5b695b59365737632534132709540b384905354714371507140717310) = box27658_11_gram104_run0 :=
  box27658_11_gram104_run0_eq

def box27658_11_gram104 : Tree 12 := .close 17 0x65bab5a6b6a5b695b59365737632534132709540b384905354714371507140717310
private theorem box27658_11_gram104_checked : box27658_11_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram103_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram104_run (by decide +kernel)

private def box27658_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram103_right.bind (run row27658Orientation.signs 32 0x21bab1a7b287b187a296b7a5b2a5a175a763a953a753a352a3b9a2966395b7909270a95065bab193a052b695a2659174b5939740954065bab6a5b695b5939053954065bab695b593b0836573527390535341504140319540b3849053547143715071))).map Grid.toRows)
private def box27658_11_gram105_run0 : Option (Grid 12) := box27658_11_gram105_run0Rows.map Grid.ofRows
private theorem box27658_11_gram105_run0_eq : (box27658_11_gram103_right.bind (run row27658Orientation.signs 32 0x21bab1a7b287b187a296b7a5b2a5a175a763a953a753a352a3b9a2966395b7909270a95065bab193a052b695a2659174b5939740954065bab6a5b695b5939053954065bab695b593b0836573527390535341504140319540b3849053547143715071)) = box27658_11_gram105_run0 := by decide +kernel

private def box27658_11_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram105_run0.bind (run row27658Orientation.signs 17 0x21bab1a7b287b187a296b7a5b2a5a175a763a953a753a352a3b9a2966395b7909270))).map Grid.toRows)
private def box27658_11_gram105_run32 : Option (Grid 12) := box27658_11_gram105_run32Rows.map Grid.ofRows
private theorem box27658_11_gram105_run32_eq : (box27658_11_gram105_run0.bind (run row27658Orientation.signs 17 0x21bab1a7b287b187a296b7a5b2a5a175a763a953a753a352a3b9a2966395b7909270)) = box27658_11_gram105_run32 := by decide +kernel

private theorem box27658_11_gram105_run : box27658_11_gram103_right.bind (run row27658Orientation.signs 49 0x21bab1a7b287b187a296b7a5b2a5a175a763a953a753a352a3b9a2966395b7909270a95065bab193a052b695a2659174b5939740954065bab6a5b695b5939053954065bab695b593b0836573527390535341504140319540b3849053547143715071) = box27658_11_gram105_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0x21bab1a7b287b187a296b7a5b2a5a175a763a953a753a352a3b9a2966395b7909270a95065bab193a052b695a2659174b5939740954065bab6a5b695b5939053954065bab695b593b0836573527390535341504140319540b3849053547143715071 box27658_11_gram105_run0_eq (box27658_11_gram105_run32_eq)

def box27658_11_gram105 : Tree 12 := .close 49 0x21bab1a7b287b187a296b7a5b2a5a175a763a953a753a352a3b9a2966395b7909270a95065bab193a052b695a2659174b5939740954065bab6a5b695b5939053954065bab695b593b0836573527390535341504140319540b3849053547143715071
private theorem box27658_11_gram105_checked : box27658_11_gram105.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram103_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram105_run (by decide +kernel)

def box27658_11_gram103 : Tree 12 := .split 12 0x954053415041403182707632437180715071327021707310 1 7 (-98260669822043) box27658_11_gram104 box27658_11_gram105
private theorem box27658_11_gram103_checked : box27658_11_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram91_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram103_run box27658_11_gram103_left_eq box27658_11_gram103_right_eq box27658_11_gram104_checked box27658_11_gram105_checked

def box27658_11_gram91 : Tree 12 := .split 3 0x435054715071 0 7 (102608086506629) box27658_11_gram92 box27658_11_gram103
private theorem box27658_11_gram91_checked : box27658_11_gram91.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram85_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram91_run box27658_11_gram91_left_eq box27658_11_gram91_right_eq box27658_11_gram92_checked box27658_11_gram103_checked

def box27658_11_gram85 : Tree 12 := .split 1 0x8071 1 7 (-103857954392577) box27658_11_gram86 box27658_11_gram91
theorem box27658_11_gram85_checked : box27658_11_gram85.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram85_run box27658_11_gram85_left_eq box27658_11_gram85_right_eq box27658_11_gram86_checked box27658_11_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram92_left.bind (run row27686Orientation.signs 2 0x75a3a073))).map Grid.toRows)
private def box27686_13_gram93_run0 : Option (Grid 12) := box27686_13_gram93_run0Rows.map Grid.ofRows
private theorem box27686_13_gram93_run0_eq : (box27686_13_gram92_left.bind (run row27686Orientation.signs 2 0x75a3a073)) = box27686_13_gram93_run0 := by decide +kernel

private theorem box27686_13_gram93_run : box27686_13_gram92_left.bind (run row27686Orientation.signs 2 0x75a3a073) = box27686_13_gram93_run0 :=
  box27686_13_gram93_run0_eq

private def box27686_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram93_run0 0 0 1 10 (159931728949547) false).map Grid.toRows)
private def box27686_13_gram93_left : Option (Grid 12) := box27686_13_gram93_leftRows.map Grid.ofRows
private theorem box27686_13_gram93_left_eq : splitChild? row27686Orientation.signs box27686_13_gram93_run0 0 0 1 10 (159931728949547) false = box27686_13_gram93_left := by decide +kernel

private def box27686_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram93_run0 0 0 1 10 (159931728949547) true).map Grid.toRows)
private def box27686_13_gram93_right : Option (Grid 12) := box27686_13_gram93_rightRows.map Grid.ofRows
private theorem box27686_13_gram93_right_eq : splitChild? row27686Orientation.signs box27686_13_gram93_run0 0 0 1 10 (159931728949547) true = box27686_13_gram93_right := by decide +kernel

private theorem box27686_13_gram94_run : box27686_13_gram93_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram93_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram93_left

private def box27686_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram93_left 0 0 1 7 (-159931728949548) false).map Grid.toRows)
private def box27686_13_gram94_left : Option (Grid 12) := box27686_13_gram94_leftRows.map Grid.ofRows
private theorem box27686_13_gram94_left_eq : splitChild? row27686Orientation.signs box27686_13_gram93_left 0 0 1 7 (-159931728949548) false = box27686_13_gram94_left := by decide +kernel

private def box27686_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram93_left 0 0 1 7 (-159931728949548) true).map Grid.toRows)
private def box27686_13_gram94_right : Option (Grid 12) := box27686_13_gram94_rightRows.map Grid.ofRows
private theorem box27686_13_gram94_right_eq : splitChild? row27686Orientation.signs box27686_13_gram93_left 0 0 1 7 (-159931728949548) true = box27686_13_gram94_right := by decide +kernel

private def box27686_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram94_left.bind (run row27686Orientation.signs 4 0x4391917497407031))).map Grid.toRows)
private def box27686_13_gram95_run0 : Option (Grid 12) := box27686_13_gram95_run0Rows.map Grid.ofRows
private theorem box27686_13_gram95_run0_eq : (box27686_13_gram94_left.bind (run row27686Orientation.signs 4 0x4391917497407031)) = box27686_13_gram95_run0 := by decide +kernel

private theorem box27686_13_gram95_run : box27686_13_gram94_left.bind (run row27686Orientation.signs 4 0x4391917497407031) = box27686_13_gram95_run0 :=
  box27686_13_gram95_run0_eq

private def box27686_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram95_run0 0 0 3 7 (-57183195583917) false).map Grid.toRows)
private def box27686_13_gram95_left : Option (Grid 12) := box27686_13_gram95_leftRows.map Grid.ofRows
private theorem box27686_13_gram95_left_eq : splitChild? row27686Orientation.signs box27686_13_gram95_run0 0 0 3 7 (-57183195583917) false = box27686_13_gram95_left := by decide +kernel

private def box27686_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram95_run0 0 0 3 7 (-57183195583917) true).map Grid.toRows)
private def box27686_13_gram95_right : Option (Grid 12) := box27686_13_gram95_rightRows.map Grid.ofRows
private theorem box27686_13_gram95_right_eq : splitChild? row27686Orientation.signs box27686_13_gram95_run0 0 0 3 7 (-57183195583917) true = box27686_13_gram95_right := by decide +kernel

private def box27686_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram95_left.bind (run row27686Orientation.signs 32 0x73a88793734198709740713087a380a39073407380917341a04170314031a470a3709740914071309173a073407343717341a041983170314031a47071307341a041703171309173a07343717341439171309173a47170317130))).map Grid.toRows)
private def box27686_13_gram96_run0 : Option (Grid 12) := box27686_13_gram96_run0Rows.map Grid.ofRows
private theorem box27686_13_gram96_run0_eq : (box27686_13_gram95_left.bind (run row27686Orientation.signs 32 0x73a88793734198709740713087a380a39073407380917341a04170314031a470a3709740914071309173a073407343717341a041983170314031a47071307341a041703171309173a07343717341439171309173a47170317130)) = box27686_13_gram96_run0 := by decide +kernel

private def box27686_13_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram96_run0.bind (run row27686Orientation.signs 13 0x73a88793734198709740713087a380a39073407380917341a041))).map Grid.toRows)
private def box27686_13_gram96_run32 : Option (Grid 12) := box27686_13_gram96_run32Rows.map Grid.ofRows
private theorem box27686_13_gram96_run32_eq : (box27686_13_gram96_run0.bind (run row27686Orientation.signs 13 0x73a88793734198709740713087a380a39073407380917341a041)) = box27686_13_gram96_run32 := by decide +kernel

private theorem box27686_13_gram96_run : box27686_13_gram95_left.bind (run row27686Orientation.signs 45 0x73a88793734198709740713087a380a39073407380917341a04170314031a470a3709740914071309173a073407343717341a041983170314031a47071307341a041703171309173a07343717341439171309173a47170317130) = box27686_13_gram96_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x73a88793734198709740713087a380a39073407380917341a04170314031a470a3709740914071309173a073407343717341a041983170314031a47071307341a041703171309173a07343717341439171309173a47170317130 box27686_13_gram96_run0_eq (box27686_13_gram96_run32_eq)

def box27686_13_gram96 : Tree 12 := .close 45 0x73a88793734198709740713087a380a39073407380917341a04170314031a470a3709740914071309173a073407343717341a041983170314031a47071307341a041703171309173a07343717341439171309173a47170317130
private theorem box27686_13_gram96_checked : box27686_13_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram96_run (by decide +kernel)

private def box27686_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram95_right.bind (run row27686Orientation.signs 16 0x97408091a4714371703140317130917390734371703143709740713070317130))).map Grid.toRows)
private def box27686_13_gram97_run0 : Option (Grid 12) := box27686_13_gram97_run0Rows.map Grid.ofRows
private theorem box27686_13_gram97_run0_eq : (box27686_13_gram95_right.bind (run row27686Orientation.signs 16 0x97408091a4714371703140317130917390734371703143709740713070317130)) = box27686_13_gram97_run0 := by decide +kernel

private theorem box27686_13_gram97_run : box27686_13_gram95_right.bind (run row27686Orientation.signs 16 0x97408091a4714371703140317130917390734371703143709740713070317130) = box27686_13_gram97_run0 :=
  box27686_13_gram97_run0_eq

private def box27686_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram97_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram97_left : Option (Grid 12) := box27686_13_gram97_leftRows.map Grid.ofRows
private theorem box27686_13_gram97_left_eq : splitChild? row27686Orientation.signs box27686_13_gram97_run0 0 0 1 10 (136710626180799) false = box27686_13_gram97_left := by decide +kernel

private def box27686_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram97_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram97_right : Option (Grid 12) := box27686_13_gram97_rightRows.map Grid.ofRows
private theorem box27686_13_gram97_right_eq : splitChild? row27686Orientation.signs box27686_13_gram97_run0 0 0 1 10 (136710626180799) true = box27686_13_gram97_right := by decide +kernel

private def box27686_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram97_left.bind (run row27686Orientation.signs 32 0x73a88793a3419870974073a887a3879390738073437170319870713073a887a38793987073a88793807398708793807398708793987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_13_gram98_run0 : Option (Grid 12) := box27686_13_gram98_run0Rows.map Grid.ofRows
private theorem box27686_13_gram98_run0_eq : (box27686_13_gram97_left.bind (run row27686Orientation.signs 32 0x73a88793a3419870974073a887a3879390738073437170319870713073a887a38793987073a88793807398708793807398708793987087a380a3a341a041a471)) = box27686_13_gram98_run0 := by decide +kernel

private theorem box27686_13_gram98_run : box27686_13_gram97_left.bind (run row27686Orientation.signs 32 0x73a88793a3419870974073a887a3879390738073437170319870713073a887a38793987073a88793807398708793807398708793987087a380a3a341a041a471) = box27686_13_gram98_run0 :=
  box27686_13_gram98_run0_eq

def box27686_13_gram98 : Tree 12 := .close 32 0x73a88793a3419870974073a887a3879390738073437170319870713073a887a38793987073a88793807398708793807398708793987087a380a3a341a041a471
private theorem box27686_13_gram98_checked : box27686_13_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram97_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram98_run (by decide +kernel)

private def box27686_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram97_right.bind (run row27686Orientation.signs 21 0x73a88793974073a88793907370319740713073a8879390737031713073a88793987087a380a3a341a041))).map Grid.toRows)
private def box27686_13_gram99_run0 : Option (Grid 12) := box27686_13_gram99_run0Rows.map Grid.ofRows
private theorem box27686_13_gram99_run0_eq : (box27686_13_gram97_right.bind (run row27686Orientation.signs 21 0x73a88793974073a88793907370319740713073a8879390737031713073a88793987087a380a3a341a041)) = box27686_13_gram99_run0 := by decide +kernel

private theorem box27686_13_gram99_run : box27686_13_gram97_right.bind (run row27686Orientation.signs 21 0x73a88793974073a88793907370319740713073a8879390737031713073a88793987087a380a3a341a041) = box27686_13_gram99_run0 :=
  box27686_13_gram99_run0_eq

def box27686_13_gram99 : Tree 12 := .close 21 0x73a88793974073a88793907370319740713073a8879390737031713073a88793987087a380a3a341a041
private theorem box27686_13_gram99_checked : box27686_13_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram97_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram99_run (by decide +kernel)

def box27686_13_gram97 : Tree 12 := .split 16 0x97408091a4714371703140317130917390734371703143709740713070317130 1 10 (136710626180799) box27686_13_gram98 box27686_13_gram99
private theorem box27686_13_gram97_checked : box27686_13_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram95_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram97_run box27686_13_gram97_left_eq box27686_13_gram97_right_eq box27686_13_gram98_checked box27686_13_gram99_checked

def box27686_13_gram95 : Tree 12 := .split 4 0x4391917497407031 3 7 (-57183195583917) box27686_13_gram96 box27686_13_gram97
private theorem box27686_13_gram95_checked : box27686_13_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram94_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram95_run box27686_13_gram95_left_eq box27686_13_gram95_right_eq box27686_13_gram96_checked box27686_13_gram97_checked

private def box27686_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram94_right.bind (run row27686Orientation.signs 7 0x43717341437575a154a1a4719741))).map Grid.toRows)
private def box27686_13_gram100_run0 : Option (Grid 12) := box27686_13_gram100_run0Rows.map Grid.ofRows
private theorem box27686_13_gram100_run0_eq : (box27686_13_gram94_right.bind (run row27686Orientation.signs 7 0x43717341437575a154a1a4719741)) = box27686_13_gram100_run0 := by decide +kernel

private theorem box27686_13_gram100_run : box27686_13_gram94_right.bind (run row27686Orientation.signs 7 0x43717341437575a154a1a4719741) = box27686_13_gram100_run0 :=
  box27686_13_gram100_run0_eq

private def box27686_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram100_run0 0 0 1 7 (-136710626180801) false).map Grid.toRows)
private def box27686_13_gram100_left : Option (Grid 12) := box27686_13_gram100_leftRows.map Grid.ofRows
private theorem box27686_13_gram100_left_eq : splitChild? row27686Orientation.signs box27686_13_gram100_run0 0 0 1 7 (-136710626180801) false = box27686_13_gram100_left := by decide +kernel

private def box27686_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram100_run0 0 0 1 7 (-136710626180801) true).map Grid.toRows)
private def box27686_13_gram100_right : Option (Grid 12) := box27686_13_gram100_rightRows.map Grid.ofRows
private theorem box27686_13_gram100_right_eq : splitChild? row27686Orientation.signs box27686_13_gram100_run0 0 0 1 7 (-136710626180801) true = box27686_13_gram100_right := by decide +kernel

private def box27686_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram100_left.bind (run row27686Orientation.signs 14 0x8793809198319140974091739073703140319740a471437173417031))).map Grid.toRows)
private def box27686_13_gram101_run0 : Option (Grid 12) := box27686_13_gram101_run0Rows.map Grid.ofRows
private theorem box27686_13_gram101_run0_eq : (box27686_13_gram100_left.bind (run row27686Orientation.signs 14 0x8793809198319140974091739073703140319740a471437173417031)) = box27686_13_gram101_run0 := by decide +kernel

private theorem box27686_13_gram101_run : box27686_13_gram100_left.bind (run row27686Orientation.signs 14 0x8793809198319140974091739073703140319740a471437173417031) = box27686_13_gram101_run0 :=
  box27686_13_gram101_run0_eq

private def box27686_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram101_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram101_left : Option (Grid 12) := box27686_13_gram101_leftRows.map Grid.ofRows
private theorem box27686_13_gram101_left_eq : splitChild? row27686Orientation.signs box27686_13_gram101_run0 0 0 1 10 (136710626180799) false = box27686_13_gram101_left := by decide +kernel

private def box27686_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram101_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram101_right : Option (Grid 12) := box27686_13_gram101_rightRows.map Grid.ofRows
private theorem box27686_13_gram101_right_eq : splitChild? row27686Orientation.signs box27686_13_gram101_run0 0 0 1 10 (136710626180799) true = box27686_13_gram101_right := by decide +kernel

private def box27686_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram101_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_13_gram102_run0 : Option (Grid 12) := box27686_13_gram102_run0Rows.map Grid.ofRows
private theorem box27686_13_gram102_run0_eq : (box27686_13_gram101_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_13_gram102_run0 := by decide +kernel

private theorem box27686_13_gram102_run : box27686_13_gram101_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_13_gram102_run0 :=
  box27686_13_gram102_run0_eq

def box27686_13_gram102 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_13_gram102_checked : box27686_13_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram101_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram102_run (by decide +kernel)

private def box27686_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram101_right.bind (run row27686Orientation.signs 32 0xa9b8ba98a983a9739873ba81b198a38787a38793b19397839873b398a38787a398739870a38787a380a3a38787a3a3878793a0419870a94087a380a3a973a471a371a041))).map Grid.toRows)
private def box27686_13_gram103_run0 : Option (Grid 12) := box27686_13_gram103_run0Rows.map Grid.ofRows
private theorem box27686_13_gram103_run0_eq : (box27686_13_gram101_right.bind (run row27686Orientation.signs 32 0xa9b8ba98a983a9739873ba81b198a38787a38793b19397839873b398a38787a398739870a38787a380a3a38787a3a3878793a0419870a94087a380a3a973a471a371a041)) = box27686_13_gram103_run0 := by decide +kernel

private def box27686_13_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram103_run0.bind (run row27686Orientation.signs 2 0xa9b8ba98))).map Grid.toRows)
private def box27686_13_gram103_run32 : Option (Grid 12) := box27686_13_gram103_run32Rows.map Grid.ofRows
private theorem box27686_13_gram103_run32_eq : (box27686_13_gram103_run0.bind (run row27686Orientation.signs 2 0xa9b8ba98)) = box27686_13_gram103_run32 := by decide +kernel

private theorem box27686_13_gram103_run : box27686_13_gram101_right.bind (run row27686Orientation.signs 34 0xa9b8ba98a983a9739873ba81b198a38787a38793b19397839873b398a38787a398739870a38787a380a3a38787a3a3878793a0419870a94087a380a3a973a471a371a041) = box27686_13_gram103_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa9b8ba98a983a9739873ba81b198a38787a38793b19397839873b398a38787a398739870a38787a380a3a38787a3a3878793a0419870a94087a380a3a973a471a371a041 box27686_13_gram103_run0_eq (box27686_13_gram103_run32_eq)

def box27686_13_gram103 : Tree 12 := .close 34 0xa9b8ba98a983a9739873ba81b198a38787a38793b19397839873b398a38787a398739870a38787a380a3a38787a3a3878793a0419870a94087a380a3a973a471a371a041
private theorem box27686_13_gram103_checked : box27686_13_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram101_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram103_run (by decide +kernel)

def box27686_13_gram101 : Tree 12 := .split 14 0x8793809198319140974091739073703140319740a471437173417031 1 10 (136710626180799) box27686_13_gram102 box27686_13_gram103
private theorem box27686_13_gram101_checked : box27686_13_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram100_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram101_run box27686_13_gram101_left_eq box27686_13_gram101_right_eq box27686_13_gram102_checked box27686_13_gram103_checked

private def box27686_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram100_right.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_13_gram104_run0 : Option (Grid 12) := box27686_13_gram104_run0Rows.map Grid.ofRows
private theorem box27686_13_gram104_run0_eq : (box27686_13_gram100_right.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_13_gram104_run0 := by decide +kernel

private theorem box27686_13_gram104_run : box27686_13_gram100_right.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_13_gram104_run0 :=
  box27686_13_gram104_run0_eq

def box27686_13_gram104 : Tree 12 := .close 3 0x417371434371
private theorem box27686_13_gram104_checked : box27686_13_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram104_run (by decide +kernel)

def box27686_13_gram100 : Tree 12 := .split 7 0x43717341437575a154a1a4719741 1 7 (-136710626180801) box27686_13_gram101 box27686_13_gram104
private theorem box27686_13_gram100_checked : box27686_13_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram94_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram100_run box27686_13_gram100_left_eq box27686_13_gram100_right_eq box27686_13_gram101_checked box27686_13_gram104_checked

def box27686_13_gram94 : Tree 12 := .split 0 0x0 1 7 (-159931728949548) box27686_13_gram95 box27686_13_gram100
private theorem box27686_13_gram94_checked : box27686_13_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram93_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram94_run box27686_13_gram94_left_eq box27686_13_gram94_right_eq box27686_13_gram95_checked box27686_13_gram100_checked

private def box27686_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram93_right.bind (run row27686Orientation.signs 6 0xa03187a375a3a451a351a931))).map Grid.toRows)
private def box27686_13_gram105_run0 : Option (Grid 12) := box27686_13_gram105_run0Rows.map Grid.ofRows
private theorem box27686_13_gram105_run0_eq : (box27686_13_gram93_right.bind (run row27686Orientation.signs 6 0xa03187a375a3a451a351a931)) = box27686_13_gram105_run0 := by decide +kernel

private theorem box27686_13_gram105_run : box27686_13_gram93_right.bind (run row27686Orientation.signs 6 0xa03187a375a3a451a351a931) = box27686_13_gram105_run0 :=
  box27686_13_gram105_run0_eq

private def box27686_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram105_run0 0 0 1 7 (-159931728949548) false).map Grid.toRows)
private def box27686_13_gram105_left : Option (Grid 12) := box27686_13_gram105_leftRows.map Grid.ofRows
private theorem box27686_13_gram105_left_eq : splitChild? row27686Orientation.signs box27686_13_gram105_run0 0 0 1 7 (-159931728949548) false = box27686_13_gram105_left := by decide +kernel

private def box27686_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram105_run0 0 0 1 7 (-159931728949548) true).map Grid.toRows)
private def box27686_13_gram105_right : Option (Grid 12) := box27686_13_gram105_rightRows.map Grid.ofRows
private theorem box27686_13_gram105_right_eq : splitChild? row27686Orientation.signs box27686_13_gram105_run0 0 0 1 7 (-159931728949548) true = box27686_13_gram105_right := by decide +kernel

private def box27686_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram105_left.bind (run row27686Orientation.signs 12 0x9870917480a387939870a470a94097404375a47154717031))).map Grid.toRows)
private def box27686_13_gram106_run0 : Option (Grid 12) := box27686_13_gram106_run0Rows.map Grid.ofRows
private theorem box27686_13_gram106_run0_eq : (box27686_13_gram105_left.bind (run row27686Orientation.signs 12 0x9870917480a387939870a470a94097404375a47154717031)) = box27686_13_gram106_run0 := by decide +kernel

private theorem box27686_13_gram106_run : box27686_13_gram105_left.bind (run row27686Orientation.signs 12 0x9870917480a387939870a470a94097404375a47154717031) = box27686_13_gram106_run0 :=
  box27686_13_gram106_run0_eq

private def box27686_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram106_run0 0 0 3 7 (-57183195583917) false).map Grid.toRows)
private def box27686_13_gram106_left : Option (Grid 12) := box27686_13_gram106_leftRows.map Grid.ofRows
private theorem box27686_13_gram106_left_eq : splitChild? row27686Orientation.signs box27686_13_gram106_run0 0 0 3 7 (-57183195583917) false = box27686_13_gram106_left := by decide +kernel

private def box27686_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram106_run0 0 0 3 7 (-57183195583917) true).map Grid.toRows)
private def box27686_13_gram106_right : Option (Grid 12) := box27686_13_gram106_rightRows.map Grid.ofRows
private theorem box27686_13_gram106_right_eq : splitChild? row27686Orientation.signs box27686_13_gram106_run0 0 0 3 7 (-57183195583917) true = box27686_13_gram106_right := by decide +kernel

private def box27686_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram106_left.bind (run row27686Orientation.signs 9 0x73a8a37443717341a47071308793a0737031))).map Grid.toRows)
private def box27686_13_gram107_run0 : Option (Grid 12) := box27686_13_gram107_run0Rows.map Grid.ofRows
private theorem box27686_13_gram107_run0_eq : (box27686_13_gram106_left.bind (run row27686Orientation.signs 9 0x73a8a37443717341a47071308793a0737031)) = box27686_13_gram107_run0 := by decide +kernel

private theorem box27686_13_gram107_run : box27686_13_gram106_left.bind (run row27686Orientation.signs 9 0x73a8a37443717341a47071308793a0737031) = box27686_13_gram107_run0 :=
  box27686_13_gram107_run0_eq

def box27686_13_gram107 : Tree 12 := .close 9 0x73a8a37443717341a47071308793a0737031
private theorem box27686_13_gram107_checked : box27686_13_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram106_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram107_run (by decide +kernel)

private def box27686_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram106_right.bind (run row27686Orientation.signs 26 0x73a9a9b8ba81b198b193a97398739173713073a8b3988793987398709740914087a380a3879390738073a0417031403143707130))).map Grid.toRows)
private def box27686_13_gram108_run0 : Option (Grid 12) := box27686_13_gram108_run0Rows.map Grid.ofRows
private theorem box27686_13_gram108_run0_eq : (box27686_13_gram106_right.bind (run row27686Orientation.signs 26 0x73a9a9b8ba81b198b193a97398739173713073a8b3988793987398709740914087a380a3879390738073a0417031403143707130)) = box27686_13_gram108_run0 := by decide +kernel

private theorem box27686_13_gram108_run : box27686_13_gram106_right.bind (run row27686Orientation.signs 26 0x73a9a9b8ba81b198b193a97398739173713073a8b3988793987398709740914087a380a3879390738073a0417031403143707130) = box27686_13_gram108_run0 :=
  box27686_13_gram108_run0_eq

def box27686_13_gram108 : Tree 12 := .close 26 0x73a9a9b8ba81b198b193a97398739173713073a8b3988793987398709740914087a380a3879390738073a0417031403143707130
private theorem box27686_13_gram108_checked : box27686_13_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram106_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram108_run (by decide +kernel)

def box27686_13_gram106 : Tree 12 := .split 12 0x9870917480a387939870a470a94097404375a47154717031 3 7 (-57183195583917) box27686_13_gram107 box27686_13_gram108
private theorem box27686_13_gram106_checked : box27686_13_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram106_run box27686_13_gram106_left_eq box27686_13_gram106_right_eq box27686_13_gram107_checked box27686_13_gram108_checked

private def box27686_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram105_right.bind (run row27686Orientation.signs 10 0x9740974170314031807391434371734143755471))).map Grid.toRows)
private def box27686_13_gram109_run0 : Option (Grid 12) := box27686_13_gram109_run0Rows.map Grid.ofRows
private theorem box27686_13_gram109_run0_eq : (box27686_13_gram105_right.bind (run row27686Orientation.signs 10 0x9740974170314031807391434371734143755471)) = box27686_13_gram109_run0 := by decide +kernel

private theorem box27686_13_gram109_run : box27686_13_gram105_right.bind (run row27686Orientation.signs 10 0x9740974170314031807391434371734143755471) = box27686_13_gram109_run0 :=
  box27686_13_gram109_run0_eq

private def box27686_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram109_run0 0 0 1 10 (183152831718295) false).map Grid.toRows)
private def box27686_13_gram109_left : Option (Grid 12) := box27686_13_gram109_leftRows.map Grid.ofRows
private theorem box27686_13_gram109_left_eq : splitChild? row27686Orientation.signs box27686_13_gram109_run0 0 0 1 10 (183152831718295) false = box27686_13_gram109_left := by decide +kernel

private def box27686_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram109_run0 0 0 1 10 (183152831718295) true).map Grid.toRows)
private def box27686_13_gram109_right : Option (Grid 12) := box27686_13_gram109_rightRows.map Grid.ofRows
private theorem box27686_13_gram109_right_eq : splitChild? row27686Orientation.signs box27686_13_gram109_run0 0 0 1 10 (183152831718295) true = box27686_13_gram109_right := by decide +kernel

private def box27686_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram109_left.bind (run row27686Orientation.signs 6 0x80a3a031a341a940a471a451))).map Grid.toRows)
private def box27686_13_gram110_run0 : Option (Grid 12) := box27686_13_gram110_run0Rows.map Grid.ofRows
private theorem box27686_13_gram110_run0_eq : (box27686_13_gram109_left.bind (run row27686Orientation.signs 6 0x80a3a031a341a940a471a451)) = box27686_13_gram110_run0 := by decide +kernel

private theorem box27686_13_gram110_run : box27686_13_gram109_left.bind (run row27686Orientation.signs 6 0x80a3a031a341a940a471a451) = box27686_13_gram110_run0 :=
  box27686_13_gram110_run0_eq

private def box27686_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram110_run0 0 0 1 7 (-136710626180801) false).map Grid.toRows)
private def box27686_13_gram110_left : Option (Grid 12) := box27686_13_gram110_leftRows.map Grid.ofRows
private theorem box27686_13_gram110_left_eq : splitChild? row27686Orientation.signs box27686_13_gram110_run0 0 0 1 7 (-136710626180801) false = box27686_13_gram110_left := by decide +kernel

private def box27686_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram110_run0 0 0 1 7 (-136710626180801) true).map Grid.toRows)
private def box27686_13_gram110_right : Option (Grid 12) := box27686_13_gram110_rightRows.map Grid.ofRows
private theorem box27686_13_gram110_right_eq : splitChild? row27686Orientation.signs box27686_13_gram110_run0 0 0 1 7 (-136710626180801) true = box27686_13_gram110_right := by decide +kernel

private def box27686_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram110_left.bind (run row27686Orientation.signs 29 0xa17575b3b783b3a9a9b8b7a88793ba83a97398739740b398a38787a3879397839873a341703140319870974087a39073974375a1437173417031))).map Grid.toRows)
private def box27686_13_gram111_run0 : Option (Grid 12) := box27686_13_gram111_run0Rows.map Grid.ofRows
private theorem box27686_13_gram111_run0_eq : (box27686_13_gram110_left.bind (run row27686Orientation.signs 29 0xa17575b3b783b3a9a9b8b7a88793ba83a97398739740b398a38787a3879397839873a341703140319870974087a39073974375a1437173417031)) = box27686_13_gram111_run0 := by decide +kernel

private theorem box27686_13_gram111_run : box27686_13_gram110_left.bind (run row27686Orientation.signs 29 0xa17575b3b783b3a9a9b8b7a88793ba83a97398739740b398a38787a3879397839873a341703140319870974087a39073974375a1437173417031) = box27686_13_gram111_run0 :=
  box27686_13_gram111_run0_eq

def box27686_13_gram111 : Tree 12 := .close 29 0xa17575b3b783b3a9a9b8b7a88793ba83a97398739740b398a38787a3879397839873a341703140319870974087a39073974375a1437173417031
private theorem box27686_13_gram111_checked : box27686_13_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram111_run (by decide +kernel)

private def box27686_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram110_right.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_13_gram112_run0 : Option (Grid 12) := box27686_13_gram112_run0Rows.map Grid.ofRows
private theorem box27686_13_gram112_run0_eq : (box27686_13_gram110_right.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_13_gram112_run0 := by decide +kernel

private theorem box27686_13_gram112_run : box27686_13_gram110_right.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_13_gram112_run0 :=
  box27686_13_gram112_run0_eq

def box27686_13_gram112 : Tree 12 := .close 3 0x417371434371
private theorem box27686_13_gram112_checked : box27686_13_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram112_run (by decide +kernel)

def box27686_13_gram110 : Tree 12 := .split 6 0x80a3a031a341a940a471a451 1 7 (-136710626180801) box27686_13_gram111 box27686_13_gram112
private theorem box27686_13_gram110_checked : box27686_13_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram109_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram110_run box27686_13_gram110_left_eq box27686_13_gram110_right_eq box27686_13_gram111_checked box27686_13_gram112_checked

private def box27686_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram109_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_13_gram113_run0 : Option (Grid 12) := box27686_13_gram113_run0Rows.map Grid.ofRows
private theorem box27686_13_gram113_run0_eq : (box27686_13_gram109_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_13_gram113_run0 := by decide +kernel

private theorem box27686_13_gram113_run : box27686_13_gram109_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_13_gram113_run0 :=
  box27686_13_gram113_run0_eq

def box27686_13_gram113 : Tree 12 := .close 1 0xa031
private theorem box27686_13_gram113_checked : box27686_13_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram109_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram113_run (by decide +kernel)

def box27686_13_gram109 : Tree 12 := .split 10 0x9740974170314031807391434371734143755471 1 10 (183152831718295) box27686_13_gram110 box27686_13_gram113
private theorem box27686_13_gram109_checked : box27686_13_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram105_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram109_run box27686_13_gram109_left_eq box27686_13_gram109_right_eq box27686_13_gram110_checked box27686_13_gram113_checked

def box27686_13_gram105 : Tree 12 := .split 6 0xa03187a375a3a451a351a931 1 7 (-159931728949548) box27686_13_gram106 box27686_13_gram109
private theorem box27686_13_gram105_checked : box27686_13_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram93_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram105_run box27686_13_gram105_left_eq box27686_13_gram105_right_eq box27686_13_gram106_checked box27686_13_gram109_checked

def box27686_13_gram93 : Tree 12 := .split 2 0x75a3a073 1 10 (159931728949547) box27686_13_gram94 box27686_13_gram105
theorem box27686_13_gram93_checked : box27686_13_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram92_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram93_run box27686_13_gram93_left_eq box27686_13_gram93_right_eq box27686_13_gram94_checked box27686_13_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

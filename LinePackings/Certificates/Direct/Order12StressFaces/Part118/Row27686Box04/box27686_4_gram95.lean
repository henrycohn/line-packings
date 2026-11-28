module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram95_run : box27686_4_gram94_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram94_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram94_left

private def box27686_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram94_left 0 0 1 7 (-157471987160356) false).map Grid.toRows)
private def box27686_4_gram95_left : Option (Grid 12) := box27686_4_gram95_leftRows.map Grid.ofRows
private theorem box27686_4_gram95_left_eq : splitChild? row27686Orientation.signs box27686_4_gram94_left 0 0 1 7 (-157471987160356) false = box27686_4_gram95_left := by decide +kernel

private def box27686_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram94_left 0 0 1 7 (-157471987160356) true).map Grid.toRows)
private def box27686_4_gram95_right : Option (Grid 12) := box27686_4_gram95_rightRows.map Grid.ofRows
private theorem box27686_4_gram95_right_eq : splitChild? row27686Orientation.signs box27686_4_gram94_left 0 0 1 7 (-157471987160356) true = box27686_4_gram95_right := by decide +kernel

private def box27686_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram95_left.bind (run row27686Orientation.signs 3 0xa974a4719741))).map Grid.toRows)
private def box27686_4_gram96_run0 : Option (Grid 12) := box27686_4_gram96_run0Rows.map Grid.ofRows
private theorem box27686_4_gram96_run0_eq : (box27686_4_gram95_left.bind (run row27686Orientation.signs 3 0xa974a4719741)) = box27686_4_gram96_run0 := by decide +kernel

private theorem box27686_4_gram96_run : box27686_4_gram95_left.bind (run row27686Orientation.signs 3 0xa974a4719741) = box27686_4_gram96_run0 :=
  box27686_4_gram96_run0_eq

private def box27686_4_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram96_run0 0 0 3 7 (-13151546745596) false).map Grid.toRows)
private def box27686_4_gram96_left : Option (Grid 12) := box27686_4_gram96_leftRows.map Grid.ofRows
private theorem box27686_4_gram96_left_eq : splitChild? row27686Orientation.signs box27686_4_gram96_run0 0 0 3 7 (-13151546745596) false = box27686_4_gram96_left := by decide +kernel

private def box27686_4_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram96_run0 0 0 3 7 (-13151546745596) true).map Grid.toRows)
private def box27686_4_gram96_right : Option (Grid 12) := box27686_4_gram96_rightRows.map Grid.ofRows
private theorem box27686_4_gram96_right_eq : splitChild? row27686Orientation.signs box27686_4_gram96_run0 0 0 3 7 (-13151546745596) true = box27686_4_gram96_right := by decide +kernel

private def box27686_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram96_left.bind (run row27686Orientation.signs 9 0x974090737031437097407130907397407031))).map Grid.toRows)
private def box27686_4_gram97_run0 : Option (Grid 12) := box27686_4_gram97_run0Rows.map Grid.ofRows
private theorem box27686_4_gram97_run0_eq : (box27686_4_gram96_left.bind (run row27686Orientation.signs 9 0x974090737031437097407130907397407031)) = box27686_4_gram97_run0 := by decide +kernel

private theorem box27686_4_gram97_run : box27686_4_gram96_left.bind (run row27686Orientation.signs 9 0x974090737031437097407130907397407031) = box27686_4_gram97_run0 :=
  box27686_4_gram97_run0_eq

private def box27686_4_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram97_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram97_left : Option (Grid 12) := box27686_4_gram97_leftRows.map Grid.ofRows
private theorem box27686_4_gram97_left_eq : splitChild? row27686Orientation.signs box27686_4_gram97_run0 0 0 1 10 (133852244287610) false = box27686_4_gram97_left := by decide +kernel

private def box27686_4_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram97_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram97_right : Option (Grid 12) := box27686_4_gram97_rightRows.map Grid.ofRows
private theorem box27686_4_gram97_right_eq : splitChild? row27686Orientation.signs box27686_4_gram97_run0 0 0 1 10 (133852244287610) true = box27686_4_gram97_right := by decide +kernel

private def box27686_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram97_left.bind (run row27686Orientation.signs 2 0xa0515073))).map Grid.toRows)
private def box27686_4_gram98_run0 : Option (Grid 12) := box27686_4_gram98_run0Rows.map Grid.ofRows
private theorem box27686_4_gram98_run0_eq : (box27686_4_gram97_left.bind (run row27686Orientation.signs 2 0xa0515073)) = box27686_4_gram98_run0 := by decide +kernel

private theorem box27686_4_gram98_run : box27686_4_gram97_left.bind (run row27686Orientation.signs 2 0xa0515073) = box27686_4_gram98_run0 :=
  box27686_4_gram98_run0_eq

private def box27686_4_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram98_run0 0 0 1 7 (-178724086925045) false).map Grid.toRows)
private def box27686_4_gram98_left : Option (Grid 12) := box27686_4_gram98_leftRows.map Grid.ofRows
private theorem box27686_4_gram98_left_eq : splitChild? row27686Orientation.signs box27686_4_gram98_run0 0 0 1 7 (-178724086925045) false = box27686_4_gram98_left := by decide +kernel

private def box27686_4_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram98_run0 0 0 1 7 (-178724086925045) true).map Grid.toRows)
private def box27686_4_gram98_right : Option (Grid 12) := box27686_4_gram98_rightRows.map Grid.ofRows
private theorem box27686_4_gram98_right_eq : splitChild? row27686Orientation.signs box27686_4_gram98_run0 0 0 1 7 (-178724086925045) true = box27686_4_gram98_right := by decide +kernel

private def box27686_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram98_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_4_gram99_run0 : Option (Grid 12) := box27686_4_gram99_run0Rows.map Grid.ofRows
private theorem box27686_4_gram99_run0_eq : (box27686_4_gram98_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_4_gram99_run0 := by decide +kernel

private theorem box27686_4_gram99_run : box27686_4_gram98_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_4_gram99_run0 :=
  box27686_4_gram99_run0_eq

def box27686_4_gram99 : Tree 12 := .close 1 0x3071
private theorem box27686_4_gram99_checked : box27686_4_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram98_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram99_run (by decide +kernel)

private def box27686_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram98_right.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94087a380a3a983a341a04198319173a4714371))).map Grid.toRows)
private def box27686_4_gram100_run0 : Option (Grid 12) := box27686_4_gram100_run0Rows.map Grid.ofRows
private theorem box27686_4_gram100_run0_eq : (box27686_4_gram98_right.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94087a380a3a983a341a04198319173a4714371)) = box27686_4_gram100_run0 := by decide +kernel

private theorem box27686_4_gram100_run : box27686_4_gram98_right.bind (run row27686Orientation.signs 14 0xa983a341a4909870a94087a380a3a983a341a04198319173a4714371) = box27686_4_gram100_run0 :=
  box27686_4_gram100_run0_eq

def box27686_4_gram100 : Tree 12 := .close 14 0xa983a341a4909870a94087a380a3a983a341a04198319173a4714371
private theorem box27686_4_gram100_checked : box27686_4_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram100_run (by decide +kernel)

def box27686_4_gram98 : Tree 12 := .split 2 0xa0515073 1 7 (-178724086925045) box27686_4_gram99 box27686_4_gram100
private theorem box27686_4_gram98_checked : box27686_4_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram97_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram98_run box27686_4_gram98_left_eq box27686_4_gram98_right_eq box27686_4_gram99_checked box27686_4_gram100_checked

private def box27686_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram97_right.bind (run row27686Orientation.signs 32 0xa097a983a08390737031a3709740713073a880a7a38787a3879370319740713073a8879370319740713073a8879390737031713073a88793987080a780a38793a0419870a47087a380a3a051a341a041507375a1a451))).map Grid.toRows)
private def box27686_4_gram101_run0 : Option (Grid 12) := box27686_4_gram101_run0Rows.map Grid.ofRows
private theorem box27686_4_gram101_run0_eq : (box27686_4_gram97_right.bind (run row27686Orientation.signs 32 0xa097a983a08390737031a3709740713073a880a7a38787a3879370319740713073a8879370319740713073a8879390737031713073a88793987080a780a38793a0419870a47087a380a3a051a341a041507375a1a451)) = box27686_4_gram101_run0 := by decide +kernel

private def box27686_4_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram101_run0.bind (run row27686Orientation.signs 11 0xa097a983a08390737031a3709740713073a880a7a387))).map Grid.toRows)
private def box27686_4_gram101_run32 : Option (Grid 12) := box27686_4_gram101_run32Rows.map Grid.ofRows
private theorem box27686_4_gram101_run32_eq : (box27686_4_gram101_run0.bind (run row27686Orientation.signs 11 0xa097a983a08390737031a3709740713073a880a7a387)) = box27686_4_gram101_run32 := by decide +kernel

private theorem box27686_4_gram101_run : box27686_4_gram97_right.bind (run row27686Orientation.signs 43 0xa097a983a08390737031a3709740713073a880a7a38787a3879370319740713073a8879370319740713073a8879390737031713073a88793987080a780a38793a0419870a47087a380a3a051a341a041507375a1a451) = box27686_4_gram101_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa097a983a08390737031a3709740713073a880a7a38787a3879370319740713073a8879370319740713073a8879390737031713073a88793987080a780a38793a0419870a47087a380a3a051a341a041507375a1a451 box27686_4_gram101_run0_eq (box27686_4_gram101_run32_eq)

def box27686_4_gram101 : Tree 12 := .close 43 0xa097a983a08390737031a3709740713073a880a7a38787a3879370319740713073a8879370319740713073a8879390737031713073a88793987080a780a38793a0419870a47087a380a3a051a341a041507375a1a451
private theorem box27686_4_gram101_checked : box27686_4_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram97_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram101_run (by decide +kernel)

def box27686_4_gram97 : Tree 12 := .split 9 0x974090737031437097407130907397407031 1 10 (133852244287610) box27686_4_gram98 box27686_4_gram101
private theorem box27686_4_gram97_checked : box27686_4_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram96_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram97_run box27686_4_gram97_left_eq box27686_4_gram97_right_eq box27686_4_gram98_checked box27686_4_gram101_checked

private def box27686_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram96_right.bind (run row27686Orientation.signs 10 0x97409073507375a1a47170319740713075317031))).map Grid.toRows)
private def box27686_4_gram102_run0 : Option (Grid 12) := box27686_4_gram102_run0Rows.map Grid.ofRows
private theorem box27686_4_gram102_run0_eq : (box27686_4_gram96_right.bind (run row27686Orientation.signs 10 0x97409073507375a1a47170319740713075317031)) = box27686_4_gram102_run0 := by decide +kernel

private theorem box27686_4_gram102_run : box27686_4_gram96_right.bind (run row27686Orientation.signs 10 0x97409073507375a1a47170319740713075317031) = box27686_4_gram102_run0 :=
  box27686_4_gram102_run0_eq

private def box27686_4_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram102_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram102_left : Option (Grid 12) := box27686_4_gram102_leftRows.map Grid.ofRows
private theorem box27686_4_gram102_left_eq : splitChild? row27686Orientation.signs box27686_4_gram102_run0 0 0 1 10 (133852244287610) false = box27686_4_gram102_left := by decide +kernel

private def box27686_4_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram102_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram102_right : Option (Grid 12) := box27686_4_gram102_rightRows.map Grid.ofRows
private theorem box27686_4_gram102_right_eq : splitChild? row27686Orientation.signs box27686_4_gram102_run0 0 0 1 10 (133852244287610) true = box27686_4_gram102_right := by decide +kernel

private def box27686_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram102_left.bind (run row27686Orientation.signs 15 0xa983a341a490987080a987a380a3a983a041a970a470a370a073a051a341))).map Grid.toRows)
private def box27686_4_gram103_run0 : Option (Grid 12) := box27686_4_gram103_run0Rows.map Grid.ofRows
private theorem box27686_4_gram103_run0_eq : (box27686_4_gram102_left.bind (run row27686Orientation.signs 15 0xa983a341a490987080a987a380a3a983a041a970a470a370a073a051a341)) = box27686_4_gram103_run0 := by decide +kernel

private theorem box27686_4_gram103_run : box27686_4_gram102_left.bind (run row27686Orientation.signs 15 0xa983a341a490987080a987a380a3a983a041a970a470a370a073a051a341) = box27686_4_gram103_run0 :=
  box27686_4_gram103_run0_eq

def box27686_4_gram103 : Tree 12 := .close 15 0xa983a341a490987080a987a380a3a983a041a970a470a370a073a051a341
private theorem box27686_4_gram103_checked : box27686_4_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram102_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram103_run (by decide +kernel)

private def box27686_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram102_right.bind (run row27686Orientation.signs 10 0xa983a9709870a37587a380a375a1a351a051a041))).map Grid.toRows)
private def box27686_4_gram104_run0 : Option (Grid 12) := box27686_4_gram104_run0Rows.map Grid.ofRows
private theorem box27686_4_gram104_run0_eq : (box27686_4_gram102_right.bind (run row27686Orientation.signs 10 0xa983a9709870a37587a380a375a1a351a051a041)) = box27686_4_gram104_run0 := by decide +kernel

private theorem box27686_4_gram104_run : box27686_4_gram102_right.bind (run row27686Orientation.signs 10 0xa983a9709870a37587a380a375a1a351a051a041) = box27686_4_gram104_run0 :=
  box27686_4_gram104_run0_eq

def box27686_4_gram104 : Tree 12 := .close 10 0xa983a9709870a37587a380a375a1a351a051a041
private theorem box27686_4_gram104_checked : box27686_4_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram102_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram104_run (by decide +kernel)

def box27686_4_gram102 : Tree 12 := .split 10 0x97409073507375a1a47170319740713075317031 1 10 (133852244287610) box27686_4_gram103 box27686_4_gram104
private theorem box27686_4_gram102_checked : box27686_4_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram96_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram102_run box27686_4_gram102_left_eq box27686_4_gram102_right_eq box27686_4_gram103_checked box27686_4_gram104_checked

def box27686_4_gram96 : Tree 12 := .split 3 0xa974a4719741 3 7 (-13151546745596) box27686_4_gram97 box27686_4_gram102
private theorem box27686_4_gram96_checked : box27686_4_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram95_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram96_run box27686_4_gram96_left_eq box27686_4_gram96_right_eq box27686_4_gram97_checked box27686_4_gram102_checked

private def box27686_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram95_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_4_gram105_run0 : Option (Grid 12) := box27686_4_gram105_run0Rows.map Grid.ofRows
private theorem box27686_4_gram105_run0_eq : (box27686_4_gram95_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_4_gram105_run0 := by decide +kernel

private theorem box27686_4_gram105_run : box27686_4_gram95_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_4_gram105_run0 :=
  box27686_4_gram105_run0_eq

private def box27686_4_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram105_run0 0 0 3 7 (-13151546745596) false).map Grid.toRows)
private def box27686_4_gram105_left : Option (Grid 12) := box27686_4_gram105_leftRows.map Grid.ofRows
private theorem box27686_4_gram105_left_eq : splitChild? row27686Orientation.signs box27686_4_gram105_run0 0 0 3 7 (-13151546745596) false = box27686_4_gram105_left := by decide +kernel

private def box27686_4_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram105_run0 0 0 3 7 (-13151546745596) true).map Grid.toRows)
private def box27686_4_gram105_right : Option (Grid 12) := box27686_4_gram105_rightRows.map Grid.ofRows
private theorem box27686_4_gram105_right_eq : splitChild? row27686Orientation.signs box27686_4_gram105_run0 0 0 3 7 (-13151546745596) true = box27686_4_gram105_right := by decide +kernel

private def box27686_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram105_left.bind (run row27686Orientation.signs 2 0xa9419541))).map Grid.toRows)
private def box27686_4_gram106_run0 : Option (Grid 12) := box27686_4_gram106_run0Rows.map Grid.ofRows
private theorem box27686_4_gram106_run0_eq : (box27686_4_gram105_left.bind (run row27686Orientation.signs 2 0xa9419541)) = box27686_4_gram106_run0 := by decide +kernel

private theorem box27686_4_gram106_run : box27686_4_gram105_left.bind (run row27686Orientation.signs 2 0xa9419541) = box27686_4_gram106_run0 :=
  box27686_4_gram106_run0_eq

private def box27686_4_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram106_run0 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram106_left : Option (Grid 12) := box27686_4_gram106_leftRows.map Grid.ofRows
private theorem box27686_4_gram106_left_eq : splitChild? row27686Orientation.signs box27686_4_gram106_run0 0 0 1 7 (-133852244287611) false = box27686_4_gram106_left := by decide +kernel

private def box27686_4_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram106_run0 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram106_right : Option (Grid 12) := box27686_4_gram106_rightRows.map Grid.ofRows
private theorem box27686_4_gram106_right_eq : splitChild? row27686Orientation.signs box27686_4_gram106_run0 0 0 1 7 (-133852244287611) true = box27686_4_gram106_right := by decide +kernel

private def box27686_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram106_left.bind (run row27686Orientation.signs 17 0x87938493983191738091974091739073a041504140319740a4715471437197417031))).map Grid.toRows)
private def box27686_4_gram107_run0 : Option (Grid 12) := box27686_4_gram107_run0Rows.map Grid.ofRows
private theorem box27686_4_gram107_run0_eq : (box27686_4_gram106_left.bind (run row27686Orientation.signs 17 0x87938493983191738091974091739073a041504140319740a4715471437197417031)) = box27686_4_gram107_run0 := by decide +kernel

private theorem box27686_4_gram107_run : box27686_4_gram106_left.bind (run row27686Orientation.signs 17 0x87938493983191738091974091739073a041504140319740a4715471437197417031) = box27686_4_gram107_run0 :=
  box27686_4_gram107_run0_eq

private def box27686_4_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram107_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram107_left : Option (Grid 12) := box27686_4_gram107_leftRows.map Grid.ofRows
private theorem box27686_4_gram107_left_eq : splitChild? row27686Orientation.signs box27686_4_gram107_run0 0 0 1 10 (133852244287610) false = box27686_4_gram107_left := by decide +kernel

private def box27686_4_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram107_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram107_right : Option (Grid 12) := box27686_4_gram107_rightRows.map Grid.ofRows
private theorem box27686_4_gram107_right_eq : splitChild? row27686Orientation.signs box27686_4_gram107_run0 0 0 1 10 (133852244287610) true = box27686_4_gram107_right := by decide +kernel

private def box27686_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram107_left.bind (run row27686Orientation.signs 20 0xa983a341a490a940984084a7a09787a380a3a983a083a341a041a490a940a983a471a371a051a341))).map Grid.toRows)
private def box27686_4_gram108_run0 : Option (Grid 12) := box27686_4_gram108_run0Rows.map Grid.ofRows
private theorem box27686_4_gram108_run0_eq : (box27686_4_gram107_left.bind (run row27686Orientation.signs 20 0xa983a341a490a940984084a7a09787a380a3a983a083a341a041a490a940a983a471a371a051a341)) = box27686_4_gram108_run0 := by decide +kernel

private theorem box27686_4_gram108_run : box27686_4_gram107_left.bind (run row27686Orientation.signs 20 0xa983a341a490a940984084a7a09787a380a3a983a083a341a041a490a940a983a471a371a051a341) = box27686_4_gram108_run0 :=
  box27686_4_gram108_run0_eq

def box27686_4_gram108 : Tree 12 := .close 20 0xa983a341a490a940984084a7a09787a380a3a983a083a341a041a490a940a983a471a371a051a341
private theorem box27686_4_gram108_checked : box27686_4_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram107_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram108_run (by decide +kernel)

private def box27686_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram107_right.bind (run row27686Orientation.signs 23 0x9840847184a787938493984084a787a380a387938493a051a341a041984084a787a380a375a1a471a451a351a041))).map Grid.toRows)
private def box27686_4_gram109_run0 : Option (Grid 12) := box27686_4_gram109_run0Rows.map Grid.ofRows
private theorem box27686_4_gram109_run0_eq : (box27686_4_gram107_right.bind (run row27686Orientation.signs 23 0x9840847184a787938493984084a787a380a387938493a051a341a041984084a787a380a375a1a471a451a351a041)) = box27686_4_gram109_run0 := by decide +kernel

private theorem box27686_4_gram109_run : box27686_4_gram107_right.bind (run row27686Orientation.signs 23 0x9840847184a787938493984084a787a380a387938493a051a341a041984084a787a380a375a1a471a451a351a041) = box27686_4_gram109_run0 :=
  box27686_4_gram109_run0_eq

private def box27686_4_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram109_run0 0 0 3 7 (-25255047837343) false).map Grid.toRows)
private def box27686_4_gram109_left : Option (Grid 12) := box27686_4_gram109_leftRows.map Grid.ofRows
private theorem box27686_4_gram109_left_eq : splitChild? row27686Orientation.signs box27686_4_gram109_run0 0 0 3 7 (-25255047837343) false = box27686_4_gram109_left := by decide +kernel

private def box27686_4_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram109_run0 0 0 3 7 (-25255047837343) true).map Grid.toRows)
private def box27686_4_gram109_right : Option (Grid 12) := box27686_4_gram109_rightRows.map Grid.ofRows
private theorem box27686_4_gram109_right_eq : splitChild? row27686Orientation.signs box27686_4_gram109_run0 0 0 3 7 (-25255047837343) true = box27686_4_gram109_right := by decide +kernel

private def box27686_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram109_left.bind (run row27686Orientation.signs 32 0x95b885a484939873b5739573857354a1a49073a8b39885a787a375a38793a983b7839873987073a8a38787a380a38793974073a8a38787a3879390738091a0414031987097409140a38787a380a387939073a37143717031))).map Grid.toRows)
private def box27686_4_gram110_run0 : Option (Grid 12) := box27686_4_gram110_run0Rows.map Grid.ofRows
private theorem box27686_4_gram110_run0_eq : (box27686_4_gram109_left.bind (run row27686Orientation.signs 32 0x95b885a484939873b5739573857354a1a49073a8b39885a787a375a38793a983b7839873987073a8a38787a380a38793974073a8a38787a3879390738091a0414031987097409140a38787a380a387939073a37143717031)) = box27686_4_gram110_run0 := by decide +kernel

private def box27686_4_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram110_run0.bind (run row27686Orientation.signs 12 0x95b885a484939873b5739573857354a1a49073a8b39885a7))).map Grid.toRows)
private def box27686_4_gram110_run32 : Option (Grid 12) := box27686_4_gram110_run32Rows.map Grid.ofRows
private theorem box27686_4_gram110_run32_eq : (box27686_4_gram110_run0.bind (run row27686Orientation.signs 12 0x95b885a484939873b5739573857354a1a49073a8b39885a7)) = box27686_4_gram110_run32 := by decide +kernel

private theorem box27686_4_gram110_run : box27686_4_gram109_left.bind (run row27686Orientation.signs 44 0x95b885a484939873b5739573857354a1a49073a8b39885a787a375a38793a983b7839873987073a8a38787a380a38793974073a8a38787a3879390738091a0414031987097409140a38787a380a387939073a37143717031) = box27686_4_gram110_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x95b885a484939873b5739573857354a1a49073a8b39885a787a375a38793a983b7839873987073a8a38787a380a38793974073a8a38787a3879390738091a0414031987097409140a38787a380a387939073a37143717031 box27686_4_gram110_run0_eq (box27686_4_gram110_run32_eq)

def box27686_4_gram110 : Tree 12 := .close 44 0x95b885a484939873b5739573857354a1a49073a8b39885a787a375a38793a983b7839873987073a8a38787a380a38793974073a8a38787a3879390738091a0414031987097409140a38787a380a387939073a37143717031
private theorem box27686_4_gram110_checked : box27686_4_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram109_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram110_run (by decide +kernel)

private def box27686_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram109_right.bind (run row27686Orientation.signs 32 0x95b885a49873b573957385735471a490b7a8b39885a787a375a38493a98398739870a38787a3a38787a387939840a38787a380a387938493847198709740a38787a3879390737031))).map Grid.toRows)
private def box27686_4_gram111_run0 : Option (Grid 12) := box27686_4_gram111_run0Rows.map Grid.ofRows
private theorem box27686_4_gram111_run0_eq : (box27686_4_gram109_right.bind (run row27686Orientation.signs 32 0x95b885a49873b573957385735471a490b7a8b39885a787a375a38493a98398739870a38787a3a38787a387939840a38787a380a387938493847198709740a38787a3879390737031)) = box27686_4_gram111_run0 := by decide +kernel

private def box27686_4_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram111_run0.bind (run row27686Orientation.signs 4 0x95b885a49873b573))).map Grid.toRows)
private def box27686_4_gram111_run32 : Option (Grid 12) := box27686_4_gram111_run32Rows.map Grid.ofRows
private theorem box27686_4_gram111_run32_eq : (box27686_4_gram111_run0.bind (run row27686Orientation.signs 4 0x95b885a49873b573)) = box27686_4_gram111_run32 := by decide +kernel

private theorem box27686_4_gram111_run : box27686_4_gram109_right.bind (run row27686Orientation.signs 36 0x95b885a49873b573957385735471a490b7a8b39885a787a375a38493a98398739870a38787a3a38787a387939840a38787a380a387938493847198709740a38787a3879390737031) = box27686_4_gram111_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x95b885a49873b573957385735471a490b7a8b39885a787a375a38493a98398739870a38787a3a38787a387939840a38787a380a387938493847198709740a38787a3879390737031 box27686_4_gram111_run0_eq (box27686_4_gram111_run32_eq)

def box27686_4_gram111 : Tree 12 := .close 36 0x95b885a49873b573957385735471a490b7a8b39885a787a375a38493a98398739870a38787a3a38787a387939840a38787a380a387938493847198709740a38787a3879390737031
private theorem box27686_4_gram111_checked : box27686_4_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram109_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram111_run (by decide +kernel)

def box27686_4_gram109 : Tree 12 := .split 23 0x9840847184a787938493984084a787a380a387938493a051a341a041984084a787a380a375a1a471a451a351a041 3 7 (-25255047837343) box27686_4_gram110 box27686_4_gram111
private theorem box27686_4_gram109_checked : box27686_4_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram107_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram109_run box27686_4_gram109_left_eq box27686_4_gram109_right_eq box27686_4_gram110_checked box27686_4_gram111_checked

def box27686_4_gram107 : Tree 12 := .split 17 0x87938493983191738091974091739073a041504140319740a4715471437197417031 1 10 (133852244287610) box27686_4_gram108 box27686_4_gram109
private theorem box27686_4_gram107_checked : box27686_4_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram106_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram107_run box27686_4_gram107_left_eq box27686_4_gram107_right_eq box27686_4_gram108_checked box27686_4_gram109_checked

private def box27686_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram106_right.bind (run row27686Orientation.signs 10 0x8793849380919831917397404031437197417031))).map Grid.toRows)
private def box27686_4_gram112_run0 : Option (Grid 12) := box27686_4_gram112_run0Rows.map Grid.ofRows
private theorem box27686_4_gram112_run0_eq : (box27686_4_gram106_right.bind (run row27686Orientation.signs 10 0x8793849380919831917397404031437197417031)) = box27686_4_gram112_run0 := by decide +kernel

private theorem box27686_4_gram112_run : box27686_4_gram106_right.bind (run row27686Orientation.signs 10 0x8793849380919831917397404031437197417031) = box27686_4_gram112_run0 :=
  box27686_4_gram112_run0_eq

private def box27686_4_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram112_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram112_left : Option (Grid 12) := box27686_4_gram112_leftRows.map Grid.ofRows
private theorem box27686_4_gram112_left_eq : splitChild? row27686Orientation.signs box27686_4_gram112_run0 0 0 1 10 (133852244287610) false = box27686_4_gram112_left := by decide +kernel

private def box27686_4_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram112_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram112_right : Option (Grid 12) := box27686_4_gram112_rightRows.map Grid.ofRows
private theorem box27686_4_gram112_right_eq : splitChild? row27686Orientation.signs box27686_4_gram112_run0 0 0 1 10 (133852244287610) true = box27686_4_gram112_right := by decide +kernel

private def box27686_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram112_left.bind (run row27686Orientation.signs 15 0x73a88793a341a490984080a3a983a0838471a341a04184a787a3a471a371))).map Grid.toRows)
private def box27686_4_gram113_run0 : Option (Grid 12) := box27686_4_gram113_run0Rows.map Grid.ofRows
private theorem box27686_4_gram113_run0_eq : (box27686_4_gram112_left.bind (run row27686Orientation.signs 15 0x73a88793a341a490984080a3a983a0838471a341a04184a787a3a471a371)) = box27686_4_gram113_run0 := by decide +kernel

private theorem box27686_4_gram113_run : box27686_4_gram112_left.bind (run row27686Orientation.signs 15 0x73a88793a341a490984080a3a983a0838471a341a04184a787a3a471a371) = box27686_4_gram113_run0 :=
  box27686_4_gram113_run0_eq

def box27686_4_gram113 : Tree 12 := .close 15 0x73a88793a341a490984080a3a983a0838471a341a04184a787a3a471a371
private theorem box27686_4_gram113_checked : box27686_4_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram112_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram113_run (by decide +kernel)

private def box27686_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram112_right.bind (run row27686Orientation.signs 16 0x984080a384938471a051a341a0415041984084a787a380a354a1a471a371a041))).map Grid.toRows)
private def box27686_4_gram114_run0 : Option (Grid 12) := box27686_4_gram114_run0Rows.map Grid.ofRows
private theorem box27686_4_gram114_run0_eq : (box27686_4_gram112_right.bind (run row27686Orientation.signs 16 0x984080a384938471a051a341a0415041984084a787a380a354a1a471a371a041)) = box27686_4_gram114_run0 := by decide +kernel

private theorem box27686_4_gram114_run : box27686_4_gram112_right.bind (run row27686Orientation.signs 16 0x984080a384938471a051a341a0415041984084a787a380a354a1a471a371a041) = box27686_4_gram114_run0 :=
  box27686_4_gram114_run0_eq

private def box27686_4_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram114_run0 0 0 1 7 (-122042372851239) false).map Grid.toRows)
private def box27686_4_gram114_left : Option (Grid 12) := box27686_4_gram114_leftRows.map Grid.ofRows
private theorem box27686_4_gram114_left_eq : splitChild? row27686Orientation.signs box27686_4_gram114_run0 0 0 1 7 (-122042372851239) false = box27686_4_gram114_left := by decide +kernel

private def box27686_4_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram114_run0 0 0 1 7 (-122042372851239) true).map Grid.toRows)
private def box27686_4_gram114_right : Option (Grid 12) := box27686_4_gram114_rightRows.map Grid.ofRows
private theorem box27686_4_gram114_right_eq : splitChild? row27686Orientation.signs box27686_4_gram114_run0 0 0 1 7 (-122042372851239) true = box27686_4_gram114_right := by decide +kernel

private def box27686_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram114_left.bind (run row27686Orientation.signs 22 0xa094a084a4938493a98398738073a371703173a887934031a9409840974084a787a3a471a371437173417031))).map Grid.toRows)
private def box27686_4_gram115_run0 : Option (Grid 12) := box27686_4_gram115_run0Rows.map Grid.ofRows
private theorem box27686_4_gram115_run0_eq : (box27686_4_gram114_left.bind (run row27686Orientation.signs 22 0xa094a084a4938493a98398738073a371703173a887934031a9409840974084a787a3a471a371437173417031)) = box27686_4_gram115_run0 := by decide +kernel

private theorem box27686_4_gram115_run : box27686_4_gram114_left.bind (run row27686Orientation.signs 22 0xa094a084a4938493a98398738073a371703173a887934031a9409840974084a787a3a471a371437173417031) = box27686_4_gram115_run0 :=
  box27686_4_gram115_run0_eq

def box27686_4_gram115 : Tree 12 := .close 22 0xa094a084a4938493a98398738073a371703173a887934031a9409840974084a787a3a471a371437173417031
private theorem box27686_4_gram115_checked : box27686_4_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram114_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram115_run (by decide +kernel)

private def box27686_4_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram114_right.bind (run row27686Orientation.signs 32 0xb273b753b253b562b352b732b532b3a952b6b265b2a3b783b573a27352733270a940b3a9b7a8b39875a38793b7839083987380735371a041804170314031a9409840974087a387938493a98375a1a4718471a371437173417031))).map Grid.toRows)
private def box27686_4_gram116_run0 : Option (Grid 12) := box27686_4_gram116_run0Rows.map Grid.ofRows
private theorem box27686_4_gram116_run0_eq : (box27686_4_gram114_right.bind (run row27686Orientation.signs 32 0xb273b753b253b562b352b732b532b3a952b6b265b2a3b783b573a27352733270a940b3a9b7a8b39875a38793b7839083987380735371a041804170314031a9409840974087a387938493a98375a1a4718471a371437173417031)) = box27686_4_gram116_run0 := by decide +kernel

private def box27686_4_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram116_run0.bind (run row27686Orientation.signs 13 0xb273b753b253b562b352b732b532b3a952b6b265b2a3b783b573))).map Grid.toRows)
private def box27686_4_gram116_run32 : Option (Grid 12) := box27686_4_gram116_run32Rows.map Grid.ofRows
private theorem box27686_4_gram116_run32_eq : (box27686_4_gram116_run0.bind (run row27686Orientation.signs 13 0xb273b753b253b562b352b732b532b3a952b6b265b2a3b783b573)) = box27686_4_gram116_run32 := by decide +kernel

private theorem box27686_4_gram116_run : box27686_4_gram114_right.bind (run row27686Orientation.signs 45 0xb273b753b253b562b352b732b532b3a952b6b265b2a3b783b573a27352733270a940b3a9b7a8b39875a38793b7839083987380735371a041804170314031a9409840974087a387938493a98375a1a4718471a371437173417031) = box27686_4_gram116_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb273b753b253b562b352b732b532b3a952b6b265b2a3b783b573a27352733270a940b3a9b7a8b39875a38793b7839083987380735371a041804170314031a9409840974087a387938493a98375a1a4718471a371437173417031 box27686_4_gram116_run0_eq (box27686_4_gram116_run32_eq)

def box27686_4_gram116 : Tree 12 := .close 45 0xb273b753b253b562b352b732b532b3a952b6b265b2a3b783b573a27352733270a940b3a9b7a8b39875a38793b7839083987380735371a041804170314031a9409840974087a387938493a98375a1a4718471a371437173417031
private theorem box27686_4_gram116_checked : box27686_4_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram114_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram116_run (by decide +kernel)

def box27686_4_gram114 : Tree 12 := .split 16 0x984080a384938471a051a341a0415041984084a787a380a354a1a471a371a041 1 7 (-122042372851239) box27686_4_gram115 box27686_4_gram116
private theorem box27686_4_gram114_checked : box27686_4_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram112_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram114_run box27686_4_gram114_left_eq box27686_4_gram114_right_eq box27686_4_gram115_checked box27686_4_gram116_checked

def box27686_4_gram112 : Tree 12 := .split 10 0x8793849380919831917397404031437197417031 1 10 (133852244287610) box27686_4_gram113 box27686_4_gram114
private theorem box27686_4_gram112_checked : box27686_4_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram106_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram112_run box27686_4_gram112_left_eq box27686_4_gram112_right_eq box27686_4_gram113_checked box27686_4_gram114_checked

def box27686_4_gram106 : Tree 12 := .split 2 0xa9419541 1 7 (-133852244287611) box27686_4_gram107 box27686_4_gram112
private theorem box27686_4_gram106_checked : box27686_4_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram105_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram106_run box27686_4_gram106_left_eq box27686_4_gram106_right_eq box27686_4_gram107_checked box27686_4_gram112_checked

private theorem box27686_4_gram117_run : box27686_4_gram105_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram105_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram105_right

private def box27686_4_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram105_right 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram117_left : Option (Grid 12) := box27686_4_gram117_leftRows.map Grid.ofRows
private theorem box27686_4_gram117_left_eq : splitChild? row27686Orientation.signs box27686_4_gram105_right 0 0 1 7 (-133852244287611) false = box27686_4_gram117_left := by decide +kernel

private def box27686_4_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram105_right 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram117_right : Option (Grid 12) := box27686_4_gram117_rightRows.map Grid.ofRows
private theorem box27686_4_gram117_right_eq : splitChild? row27686Orientation.signs box27686_4_gram105_right 0 0 1 7 (-133852244287611) true = box27686_4_gram117_right := by decide +kernel

private def box27686_4_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram117_left.bind (run row27686Orientation.signs 12 0x90739740907340319740a974957450734371974175317031))).map Grid.toRows)
private def box27686_4_gram118_run0 : Option (Grid 12) := box27686_4_gram118_run0Rows.map Grid.ofRows
private theorem box27686_4_gram118_run0_eq : (box27686_4_gram117_left.bind (run row27686Orientation.signs 12 0x90739740907340319740a974957450734371974175317031)) = box27686_4_gram118_run0 := by decide +kernel

private theorem box27686_4_gram118_run : box27686_4_gram117_left.bind (run row27686Orientation.signs 12 0x90739740907340319740a974957450734371974175317031) = box27686_4_gram118_run0 :=
  box27686_4_gram118_run0_eq

private def box27686_4_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram118_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram118_left : Option (Grid 12) := box27686_4_gram118_leftRows.map Grid.ofRows
private theorem box27686_4_gram118_left_eq : splitChild? row27686Orientation.signs box27686_4_gram118_run0 0 0 1 10 (133852244287610) false = box27686_4_gram118_left := by decide +kernel

private def box27686_4_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram118_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram118_right : Option (Grid 12) := box27686_4_gram118_rightRows.map Grid.ofRows
private theorem box27686_4_gram118_right_eq : splitChild? row27686Orientation.signs box27686_4_gram118_run0 0 0 1 10 (133852244287610) true = box27686_4_gram118_right := by decide +kernel

private def box27686_4_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram118_left.bind (run row27686Orientation.signs 29 0xa094a983a341a490984084a787a380a387938493a983a341a490987080a987a380a3a983a341a490a940a9839853a341a041957375a1a471a051))).map Grid.toRows)
private def box27686_4_gram119_run0 : Option (Grid 12) := box27686_4_gram119_run0Rows.map Grid.ofRows
private theorem box27686_4_gram119_run0_eq : (box27686_4_gram118_left.bind (run row27686Orientation.signs 29 0xa094a983a341a490984084a787a380a387938493a983a341a490987080a987a380a3a983a341a490a940a9839853a341a041957375a1a471a051)) = box27686_4_gram119_run0 := by decide +kernel

private theorem box27686_4_gram119_run : box27686_4_gram118_left.bind (run row27686Orientation.signs 29 0xa094a983a341a490984084a787a380a387938493a983a341a490987080a987a380a3a983a341a490a940a9839853a341a041957375a1a471a051) = box27686_4_gram119_run0 :=
  box27686_4_gram119_run0_eq

def box27686_4_gram119 : Tree 12 := .close 29 0xa094a983a341a490984084a787a380a387938493a983a341a490987080a987a380a3a983a341a490a940a9839853a341a041957375a1a471a051
private theorem box27686_4_gram119_checked : box27686_4_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram118_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram119_run (by decide +kernel)

private def box27686_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram118_right.bind (run row27686Orientation.signs 24 0x84a787938493984084a787938493984084a787938493984084a787938493987087a380a3a341a04175a1a471a451a051))).map Grid.toRows)
private def box27686_4_gram120_run0 : Option (Grid 12) := box27686_4_gram120_run0Rows.map Grid.ofRows
private theorem box27686_4_gram120_run0_eq : (box27686_4_gram118_right.bind (run row27686Orientation.signs 24 0x84a787938493984084a787938493984084a787938493984084a787938493987087a380a3a341a04175a1a471a451a051)) = box27686_4_gram120_run0 := by decide +kernel

private theorem box27686_4_gram120_run : box27686_4_gram118_right.bind (run row27686Orientation.signs 24 0x84a787938493984084a787938493984084a787938493984084a787938493987087a380a3a341a04175a1a471a451a051) = box27686_4_gram120_run0 :=
  box27686_4_gram120_run0_eq

private def box27686_4_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram120_run0 0 0 3 7 (-1048045653849) false).map Grid.toRows)
private def box27686_4_gram120_left : Option (Grid 12) := box27686_4_gram120_leftRows.map Grid.ofRows
private theorem box27686_4_gram120_left_eq : splitChild? row27686Orientation.signs box27686_4_gram120_run0 0 0 3 7 (-1048045653849) false = box27686_4_gram120_left := by decide +kernel

private def box27686_4_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram120_run0 0 0 3 7 (-1048045653849) true).map Grid.toRows)
private def box27686_4_gram120_right : Option (Grid 12) := box27686_4_gram120_rightRows.map Grid.ofRows
private theorem box27686_4_gram120_right_eq : splitChild? row27686Orientation.signs box27686_4_gram120_run0 0 0 3 7 (-1048045653849) true = box27686_4_gram120_right := by decide +kernel

private def box27686_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram120_left.bind (run row27686Orientation.signs 32 0x75b3b7a3ba93b793a983978375839853ba81a94085b9b3a995b8b19885a7a387b37587a375a3b193a983b7839873b5738573a073a940b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073984080a7a38787a38793984080a7a38787938493957391739073807384719870974084a780a787a3879390738073a341a04140319870974087a3879390738073437170319840))).map Grid.toRows)
private def box27686_4_gram121_run0 : Option (Grid 12) := box27686_4_gram121_run0Rows.map Grid.ofRows
private theorem box27686_4_gram121_run0_eq : (box27686_4_gram120_left.bind (run row27686Orientation.signs 32 0x75b3b7a3ba93b793a983978375839853ba81a94085b9b3a995b8b19885a7a387b37587a375a3b193a983b7839873b5738573a073a940b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073984080a7a38787a38793984080a7a38787938493957391739073807384719870974084a780a787a3879390738073a341a04140319870974087a3879390738073437170319840)) = box27686_4_gram121_run0 := by decide +kernel

private def box27686_4_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram121_run0.bind (run row27686Orientation.signs 32 0x75b3b7a3ba93b793a983978375839853ba81a94085b9b3a995b8b19885a7a387b37587a375a3b193a983b7839873b5738573a073a940b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073984080a7a387))).map Grid.toRows)
private def box27686_4_gram121_run32 : Option (Grid 12) := box27686_4_gram121_run32Rows.map Grid.ofRows
private theorem box27686_4_gram121_run32_eq : (box27686_4_gram121_run0.bind (run row27686Orientation.signs 32 0x75b3b7a3ba93b793a983978375839853ba81a94085b9b3a995b8b19885a7a387b37587a375a3b193a983b7839873b5738573a073a940b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073984080a7a387)) = box27686_4_gram121_run32 := by decide +kernel

private def box27686_4_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram121_run32.bind (run row27686Orientation.signs 16 0x75b3b7a3ba93b793a983978375839853ba81a94085b9b3a995b8b19885a7a387))).map Grid.toRows)
private def box27686_4_gram121_run64 : Option (Grid 12) := box27686_4_gram121_run64Rows.map Grid.ofRows
private theorem box27686_4_gram121_run64_eq : (box27686_4_gram121_run32.bind (run row27686Orientation.signs 16 0x75b3b7a3ba93b793a983978375839853ba81a94085b9b3a995b8b19885a7a387)) = box27686_4_gram121_run64 := by decide +kernel

private theorem box27686_4_gram121_run : box27686_4_gram120_left.bind (run row27686Orientation.signs 80 0x75b3b7a3ba93b793a983978375839853ba81a94085b9b3a995b8b19885a7a387b37587a375a3b193a983b7839873b5738573a073a940b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073984080a7a38787a38793984080a7a38787938493957391739073807384719870974084a780a787a3879390738073a341a04140319870974087a3879390738073437170319840) = box27686_4_gram121_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x75b3b7a3ba93b793a983978375839853ba81a94085b9b3a995b8b19885a7a387b37587a375a3b193a983b7839873b5738573a073a940b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073984080a7a38787a38793984080a7a38787938493957391739073807384719870974084a780a787a3879390738073a341a04140319870974087a3879390738073437170319840 box27686_4_gram121_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x75b3b7a3ba93b793a983978375839853ba81a94085b9b3a995b8b19885a7a387b37587a375a3b193a983b7839873b5738573a073a940b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073984080a7a387 box27686_4_gram121_run32_eq (box27686_4_gram121_run64_eq))

def box27686_4_gram121 : Tree 12 := .close 80 0x75b3b7a3ba93b793a983978375839853ba81a94085b9b3a995b8b19885a7a387b37587a375a3b193a983b7839873b5738573a073a940b7a8b398a38787a38793b78398739870a38787a387938073987080a7a38787a387938073984080a7a38787a38793984080a7a38787938493957391739073807384719870974084a780a787a3879390738073a341a04140319870974087a3879390738073437170319840
private theorem box27686_4_gram121_checked : box27686_4_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram120_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram121_run (by decide +kernel)

private def box27686_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram120_right.bind (run row27686Orientation.signs 27 0x73a8a37575a3a38787a387939873a341a490987080a787a38793a98390738073a3519870a370974087a3879390738073537175317031))).map Grid.toRows)
private def box27686_4_gram122_run0 : Option (Grid 12) := box27686_4_gram122_run0Rows.map Grid.ofRows
private theorem box27686_4_gram122_run0_eq : (box27686_4_gram120_right.bind (run row27686Orientation.signs 27 0x73a8a37575a3a38787a387939873a341a490987080a787a38793a98390738073a3519870a370974087a3879390738073537175317031)) = box27686_4_gram122_run0 := by decide +kernel

private theorem box27686_4_gram122_run : box27686_4_gram120_right.bind (run row27686Orientation.signs 27 0x73a8a37575a3a38787a387939873a341a490987080a787a38793a98390738073a3519870a370974087a3879390738073537175317031) = box27686_4_gram122_run0 :=
  box27686_4_gram122_run0_eq

def box27686_4_gram122 : Tree 12 := .close 27 0x73a8a37575a3a38787a387939873a341a490987080a787a38793a98390738073a3519870a370974087a3879390738073537175317031
private theorem box27686_4_gram122_checked : box27686_4_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram120_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram122_run (by decide +kernel)

def box27686_4_gram120 : Tree 12 := .split 24 0x84a787938493984084a787938493984084a787938493984084a787938493987087a380a3a341a04175a1a471a451a051 3 7 (-1048045653849) box27686_4_gram121 box27686_4_gram122
private theorem box27686_4_gram120_checked : box27686_4_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram118_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram120_run box27686_4_gram120_left_eq box27686_4_gram120_right_eq box27686_4_gram121_checked box27686_4_gram122_checked

def box27686_4_gram118 : Tree 12 := .split 12 0x90739740907340319740a974957450734371974175317031 1 10 (133852244287610) box27686_4_gram119 box27686_4_gram120
private theorem box27686_4_gram118_checked : box27686_4_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram117_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram118_run box27686_4_gram118_left_eq box27686_4_gram118_right_eq box27686_4_gram119_checked box27686_4_gram120_checked

private def box27686_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram117_right.bind (run row27686Orientation.signs 6 0xa94140319740437197417031))).map Grid.toRows)
private def box27686_4_gram123_run0 : Option (Grid 12) := box27686_4_gram123_run0Rows.map Grid.ofRows
private theorem box27686_4_gram123_run0_eq : (box27686_4_gram117_right.bind (run row27686Orientation.signs 6 0xa94140319740437197417031)) = box27686_4_gram123_run0 := by decide +kernel

private theorem box27686_4_gram123_run : box27686_4_gram117_right.bind (run row27686Orientation.signs 6 0xa94140319740437197417031) = box27686_4_gram123_run0 :=
  box27686_4_gram123_run0_eq

private def box27686_4_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram123_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram123_left : Option (Grid 12) := box27686_4_gram123_leftRows.map Grid.ofRows
private theorem box27686_4_gram123_left_eq : splitChild? row27686Orientation.signs box27686_4_gram123_run0 0 0 1 10 (133852244287610) false = box27686_4_gram123_left := by decide +kernel

private def box27686_4_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram123_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram123_right : Option (Grid 12) := box27686_4_gram123_rightRows.map Grid.ofRows
private theorem box27686_4_gram123_right_eq : splitChild? row27686Orientation.signs box27686_4_gram123_run0 0 0 1 10 (133852244287610) true = box27686_4_gram123_right := by decide +kernel

private def box27686_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram123_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471))).map Grid.toRows)
private def box27686_4_gram124_run0 : Option (Grid 12) := box27686_4_gram124_run0Rows.map Grid.ofRows
private theorem box27686_4_gram124_run0_eq : (box27686_4_gram123_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471)) = box27686_4_gram124_run0 := by decide +kernel

private theorem box27686_4_gram124_run : box27686_4_gram123_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471) = box27686_4_gram124_run0 :=
  box27686_4_gram124_run0_eq

private def box27686_4_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram124_run0 0 0 3 7 (-1048045653849) false).map Grid.toRows)
private def box27686_4_gram124_left : Option (Grid 12) := box27686_4_gram124_leftRows.map Grid.ofRows
private theorem box27686_4_gram124_left_eq : splitChild? row27686Orientation.signs box27686_4_gram124_run0 0 0 3 7 (-1048045653849) false = box27686_4_gram124_left := by decide +kernel

private def box27686_4_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram124_run0 0 0 3 7 (-1048045653849) true).map Grid.toRows)
private def box27686_4_gram124_right : Option (Grid 12) := box27686_4_gram124_rightRows.map Grid.ofRows
private theorem box27686_4_gram124_right_eq : splitChild? row27686Orientation.signs box27686_4_gram124_run0 0 0 3 7 (-1048045653849) true = box27686_4_gram124_right := by decide +kernel

private def box27686_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram124_left.bind (run row27686Orientation.signs 19 0x73a88793a341a490a9409840974084a787938493a9839073807380919871974087a391737031))).map Grid.toRows)
private def box27686_4_gram125_run0 : Option (Grid 12) := box27686_4_gram125_run0Rows.map Grid.ofRows
private theorem box27686_4_gram125_run0_eq : (box27686_4_gram124_left.bind (run row27686Orientation.signs 19 0x73a88793a341a490a9409840974084a787938493a9839073807380919871974087a391737031)) = box27686_4_gram125_run0 := by decide +kernel

private theorem box27686_4_gram125_run : box27686_4_gram124_left.bind (run row27686Orientation.signs 19 0x73a88793a341a490a9409840974084a787938493a9839073807380919871974087a391737031) = box27686_4_gram125_run0 :=
  box27686_4_gram125_run0_eq

def box27686_4_gram125 : Tree 12 := .close 19 0x73a88793a341a490a9409840974084a787938493a9839073807380919871974087a391737031
private theorem box27686_4_gram125_checked : box27686_4_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram124_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram125_run (by decide +kernel)

private def box27686_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram124_right.bind (run row27686Orientation.signs 32 0xa094a0848493a983a0738073a3417031a490984073a884a787a38793a983a341a490a9409840974084a787938493a9839073807380919871974087a391739073a3717031))).map Grid.toRows)
private def box27686_4_gram126_run0 : Option (Grid 12) := box27686_4_gram126_run0Rows.map Grid.ofRows
private theorem box27686_4_gram126_run0_eq : (box27686_4_gram124_right.bind (run row27686Orientation.signs 32 0xa094a0848493a983a0738073a3417031a490984073a884a787a38793a983a341a490a9409840974084a787938493a9839073807380919871974087a391739073a3717031)) = box27686_4_gram126_run0 := by decide +kernel

private def box27686_4_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram126_run0.bind (run row27686Orientation.signs 2 0xa094a084))).map Grid.toRows)
private def box27686_4_gram126_run32 : Option (Grid 12) := box27686_4_gram126_run32Rows.map Grid.ofRows
private theorem box27686_4_gram126_run32_eq : (box27686_4_gram126_run0.bind (run row27686Orientation.signs 2 0xa094a084)) = box27686_4_gram126_run32 := by decide +kernel

private theorem box27686_4_gram126_run : box27686_4_gram124_right.bind (run row27686Orientation.signs 34 0xa094a0848493a983a0738073a3417031a490984073a884a787a38793a983a341a490a9409840974084a787938493a9839073807380919871974087a391739073a3717031) = box27686_4_gram126_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa094a0848493a983a0738073a3417031a490984073a884a787a38793a983a341a490a9409840974084a787938493a9839073807380919871974087a391739073a3717031 box27686_4_gram126_run0_eq (box27686_4_gram126_run32_eq)

def box27686_4_gram126 : Tree 12 := .close 34 0xa094a0848493a983a0738073a3417031a490984073a884a787a38793a983a341a490a9409840974084a787938493a9839073807380919871974087a391739073a3717031
private theorem box27686_4_gram126_checked : box27686_4_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram124_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram126_run (by decide +kernel)

def box27686_4_gram124 : Tree 12 := .split 6 0xa051a341a041504154a1a471 3 7 (-1048045653849) box27686_4_gram125 box27686_4_gram126
private theorem box27686_4_gram124_checked : box27686_4_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram123_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram124_run box27686_4_gram124_left_eq box27686_4_gram124_right_eq box27686_4_gram125_checked box27686_4_gram126_checked

private def box27686_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram123_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_4_gram127_run0 : Option (Grid 12) := box27686_4_gram127_run0Rows.map Grid.ofRows
private theorem box27686_4_gram127_run0_eq : (box27686_4_gram123_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_4_gram127_run0 := by decide +kernel

private theorem box27686_4_gram127_run : box27686_4_gram123_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_4_gram127_run0 :=
  box27686_4_gram127_run0_eq

private def box27686_4_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram127_run0 0 0 3 7 (-1048045653849) false).map Grid.toRows)
private def box27686_4_gram127_left : Option (Grid 12) := box27686_4_gram127_leftRows.map Grid.ofRows
private theorem box27686_4_gram127_left_eq : splitChild? row27686Orientation.signs box27686_4_gram127_run0 0 0 3 7 (-1048045653849) false = box27686_4_gram127_left := by decide +kernel

private def box27686_4_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram127_run0 0 0 3 7 (-1048045653849) true).map Grid.toRows)
private def box27686_4_gram127_right : Option (Grid 12) := box27686_4_gram127_rightRows.map Grid.ofRows
private theorem box27686_4_gram127_right_eq : splitChild? row27686Orientation.signs box27686_4_gram127_run0 0 0 3 7 (-1048045653849) true = box27686_4_gram127_right := by decide +kernel

private def box27686_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram127_left.bind (run row27686Orientation.signs 18 0xb7839840974084a7879384939073807380919871a0414031a940974087a3917343717031))).map Grid.toRows)
private def box27686_4_gram128_run0 : Option (Grid 12) := box27686_4_gram128_run0Rows.map Grid.ofRows
private theorem box27686_4_gram128_run0_eq : (box27686_4_gram127_left.bind (run row27686Orientation.signs 18 0xb7839840974084a7879384939073807380919871a0414031a940974087a3917343717031)) = box27686_4_gram128_run0 := by decide +kernel

private theorem box27686_4_gram128_run : box27686_4_gram127_left.bind (run row27686Orientation.signs 18 0xb7839840974084a7879384939073807380919871a0414031a940974087a3917343717031) = box27686_4_gram128_run0 :=
  box27686_4_gram128_run0_eq

private def box27686_4_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram128_run0 0 0 1 7 (-122042372851239) false).map Grid.toRows)
private def box27686_4_gram128_left : Option (Grid 12) := box27686_4_gram128_leftRows.map Grid.ofRows
private theorem box27686_4_gram128_left_eq : splitChild? row27686Orientation.signs box27686_4_gram128_run0 0 0 1 7 (-122042372851239) false = box27686_4_gram128_left := by decide +kernel

private def box27686_4_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram128_run0 0 0 1 7 (-122042372851239) true).map Grid.toRows)
private def box27686_4_gram128_right : Option (Grid 12) := box27686_4_gram128_rightRows.map Grid.ofRows
private theorem box27686_4_gram128_right_eq : splitChild? row27686Orientation.signs box27686_4_gram128_run0 0 0 1 7 (-122042372851239) true = box27686_4_gram128_right := by decide +kernel

private def box27686_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram128_left.bind (run row27686Orientation.signs 7 0x73a88793984097408073a3717031))).map Grid.toRows)
private def box27686_4_gram129_run0 : Option (Grid 12) := box27686_4_gram129_run0Rows.map Grid.ofRows
private theorem box27686_4_gram129_run0_eq : (box27686_4_gram128_left.bind (run row27686Orientation.signs 7 0x73a88793984097408073a3717031)) = box27686_4_gram129_run0 := by decide +kernel

private theorem box27686_4_gram129_run : box27686_4_gram128_left.bind (run row27686Orientation.signs 7 0x73a88793984097408073a3717031) = box27686_4_gram129_run0 :=
  box27686_4_gram129_run0_eq

def box27686_4_gram129 : Tree 12 := .close 7 0x73a88793984097408073a3717031
private theorem box27686_4_gram129_checked : box27686_4_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram128_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram129_run (by decide +kernel)

private def box27686_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram128_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273a37153713270b3a973a8b398a38787939873a9409840974084a7b79497a387a3a983907375a1a471a3717031))).map Grid.toRows)
private def box27686_4_gram130_run0 : Option (Grid 12) := box27686_4_gram130_run0Rows.map Grid.ofRows
private theorem box27686_4_gram130_run0_eq : (box27686_4_gram128_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273a37153713270b3a973a8b398a38787939873a9409840974084a7b79497a387a3a983907375a1a471a3717031)) = box27686_4_gram130_run0 := by decide +kernel

private theorem box27686_4_gram130_run : box27686_4_gram128_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273a37153713270b3a973a8b398a38787939873a9409840974084a7b79497a387a3a983907375a1a471a3717031) = box27686_4_gram130_run0 :=
  box27686_4_gram130_run0_eq

def box27686_4_gram130 : Tree 12 := .close 27 0x52b6b2a3b573a2735273a37153713270b3a973a8b398a38787939873a9409840974084a7b79497a387a3a983907375a1a471a3717031
private theorem box27686_4_gram130_checked : box27686_4_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram128_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram130_run (by decide +kernel)

def box27686_4_gram128 : Tree 12 := .split 18 0xb7839840974084a7879384939073807380919871a0414031a940974087a3917343717031 1 7 (-122042372851239) box27686_4_gram129 box27686_4_gram130
private theorem box27686_4_gram128_checked : box27686_4_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram127_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram128_run box27686_4_gram128_left_eq box27686_4_gram128_right_eq box27686_4_gram129_checked box27686_4_gram130_checked

private def box27686_4_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram127_right.bind (run row27686Orientation.signs 15 0xb783984084a787938493984084a78793849380739871974087a391737031))).map Grid.toRows)
private def box27686_4_gram131_run0 : Option (Grid 12) := box27686_4_gram131_run0Rows.map Grid.ofRows
private theorem box27686_4_gram131_run0_eq : (box27686_4_gram127_right.bind (run row27686Orientation.signs 15 0xb783984084a787938493984084a78793849380739871974087a391737031)) = box27686_4_gram131_run0 := by decide +kernel

private theorem box27686_4_gram131_run : box27686_4_gram127_right.bind (run row27686Orientation.signs 15 0xb783984084a787938493984084a78793849380739871974087a391737031) = box27686_4_gram131_run0 :=
  box27686_4_gram131_run0_eq

private def box27686_4_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram131_run0 0 0 1 7 (-122042372851239) false).map Grid.toRows)
private def box27686_4_gram131_left : Option (Grid 12) := box27686_4_gram131_leftRows.map Grid.ofRows
private theorem box27686_4_gram131_left_eq : splitChild? row27686Orientation.signs box27686_4_gram131_run0 0 0 1 7 (-122042372851239) false = box27686_4_gram131_left := by decide +kernel

private def box27686_4_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram131_run0 0 0 1 7 (-122042372851239) true).map Grid.toRows)
private def box27686_4_gram131_right : Option (Grid 12) := box27686_4_gram131_rightRows.map Grid.ofRows
private theorem box27686_4_gram131_right_eq : splitChild? row27686Orientation.signs box27686_4_gram131_run0 0 0 1 7 (-122042372851239) true = box27686_4_gram131_right := by decide +kernel

private def box27686_4_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram131_left.bind (run row27686Orientation.signs 7 0x73a887939873974087a3a3717031))).map Grid.toRows)
private def box27686_4_gram132_run0 : Option (Grid 12) := box27686_4_gram132_run0Rows.map Grid.ofRows
private theorem box27686_4_gram132_run0_eq : (box27686_4_gram131_left.bind (run row27686Orientation.signs 7 0x73a887939873974087a3a3717031)) = box27686_4_gram132_run0 := by decide +kernel

private theorem box27686_4_gram132_run : box27686_4_gram131_left.bind (run row27686Orientation.signs 7 0x73a887939873974087a3a3717031) = box27686_4_gram132_run0 :=
  box27686_4_gram132_run0_eq

def box27686_4_gram132 : Tree 12 := .close 7 0x73a887939873974087a3a3717031
private theorem box27686_4_gram132_checked : box27686_4_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram131_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram132_run (by decide +kernel)

private def box27686_4_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram131_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b3a9b398b79497a3a98398733270a940974087a3a073907375a1a471a3717031))).map Grid.toRows)
private def box27686_4_gram133_run0 : Option (Grid 12) := box27686_4_gram133_run0Rows.map Grid.ofRows
private theorem box27686_4_gram133_run0_eq : (box27686_4_gram131_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b3a9b398b79497a3a98398733270a940974087a3a073907375a1a471a3717031)) = box27686_4_gram133_run0 := by decide +kernel

private theorem box27686_4_gram133_run : box27686_4_gram131_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b3a9b398b79497a3a98398733270a940974087a3a073907375a1a471a3717031) = box27686_4_gram133_run0 :=
  box27686_4_gram133_run0_eq

def box27686_4_gram133 : Tree 12 := .close 21 0x52b6b2a3b573a2735273b3a9b398b79497a3a98398733270a940974087a3a073907375a1a471a3717031
private theorem box27686_4_gram133_checked : box27686_4_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram131_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram133_run (by decide +kernel)

def box27686_4_gram131 : Tree 12 := .split 15 0xb783984084a787938493984084a78793849380739871974087a391737031 1 7 (-122042372851239) box27686_4_gram132 box27686_4_gram133
private theorem box27686_4_gram131_checked : box27686_4_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram127_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram131_run box27686_4_gram131_left_eq box27686_4_gram131_right_eq box27686_4_gram132_checked box27686_4_gram133_checked

def box27686_4_gram127 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (-1048045653849) box27686_4_gram128 box27686_4_gram131
private theorem box27686_4_gram127_checked : box27686_4_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram123_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram127_run box27686_4_gram127_left_eq box27686_4_gram127_right_eq box27686_4_gram128_checked box27686_4_gram131_checked

def box27686_4_gram123 : Tree 12 := .split 6 0xa94140319740437197417031 1 10 (133852244287610) box27686_4_gram124 box27686_4_gram127
private theorem box27686_4_gram123_checked : box27686_4_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram117_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram123_run box27686_4_gram123_left_eq box27686_4_gram123_right_eq box27686_4_gram124_checked box27686_4_gram127_checked

def box27686_4_gram117 : Tree 12 := .split 0 0x0 1 7 (-133852244287611) box27686_4_gram118 box27686_4_gram123
private theorem box27686_4_gram117_checked : box27686_4_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram105_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram117_run box27686_4_gram117_left_eq box27686_4_gram117_right_eq box27686_4_gram118_checked box27686_4_gram123_checked

def box27686_4_gram105 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (-13151546745596) box27686_4_gram106 box27686_4_gram117
private theorem box27686_4_gram105_checked : box27686_4_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram95_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram105_run box27686_4_gram105_left_eq box27686_4_gram105_right_eq box27686_4_gram106_checked box27686_4_gram117_checked

def box27686_4_gram95 : Tree 12 := .split 0 0x0 1 7 (-157471987160356) box27686_4_gram96 box27686_4_gram105
theorem box27686_4_gram95_checked : box27686_4_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram94_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram95_run box27686_4_gram95_left_eq box27686_4_gram95_right_eq box27686_4_gram96_checked box27686_4_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

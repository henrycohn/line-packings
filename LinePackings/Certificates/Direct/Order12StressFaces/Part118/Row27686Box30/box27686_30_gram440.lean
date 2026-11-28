module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram439_left.bind (run row27686Orientation.signs 5 0xa941437575a154a1a471))).map Grid.toRows)
private def box27686_30_gram440_run0 : Option (Grid 12) := box27686_30_gram440_run0Rows.map Grid.ofRows
private theorem box27686_30_gram440_run0_eq : (box27686_30_gram439_left.bind (run row27686Orientation.signs 5 0xa941437575a154a1a471)) = box27686_30_gram440_run0 := by decide +kernel

private theorem box27686_30_gram440_run : box27686_30_gram439_left.bind (run row27686Orientation.signs 5 0xa941437575a154a1a471) = box27686_30_gram440_run0 :=
  box27686_30_gram440_run0_eq

private def box27686_30_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram440_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
private def box27686_30_gram440_left : Option (Grid 12) := box27686_30_gram440_leftRows.map Grid.ofRows
private theorem box27686_30_gram440_left_eq : splitChild? row27686Orientation.signs box27686_30_gram440_run0 0 0 3 7 (10076956707081) false = box27686_30_gram440_left := by decide +kernel

private def box27686_30_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram440_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
private def box27686_30_gram440_right : Option (Grid 12) := box27686_30_gram440_rightRows.map Grid.ofRows
private theorem box27686_30_gram440_right_eq : splitChild? row27686Orientation.signs box27686_30_gram440_run0 0 0 3 7 (10076956707081) true = box27686_30_gram440_right := by decide +kernel

private def box27686_30_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram440_left.bind (run row27686Orientation.signs 3 0x914343717031))).map Grid.toRows)
private def box27686_30_gram441_run0 : Option (Grid 12) := box27686_30_gram441_run0Rows.map Grid.ofRows
private theorem box27686_30_gram441_run0_eq : (box27686_30_gram440_left.bind (run row27686Orientation.signs 3 0x914343717031)) = box27686_30_gram441_run0 := by decide +kernel

private theorem box27686_30_gram441_run : box27686_30_gram440_left.bind (run row27686Orientation.signs 3 0x914343717031) = box27686_30_gram441_run0 :=
  box27686_30_gram441_run0_eq

private def box27686_30_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram441_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram441_left : Option (Grid 12) := box27686_30_gram441_leftRows.map Grid.ofRows
private theorem box27686_30_gram441_left_eq : splitChild? row27686Orientation.signs box27686_30_gram441_run0 0 0 1 10 (108467895340888) false = box27686_30_gram441_left := by decide +kernel

private def box27686_30_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram441_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram441_right : Option (Grid 12) := box27686_30_gram441_rightRows.map Grid.ofRows
private theorem box27686_30_gram441_right_eq : splitChild? row27686Orientation.signs box27686_30_gram441_run0 0 0 1 10 (108467895340888) true = box27686_30_gram441_right := by decide +kernel

private def box27686_30_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram441_left.bind (run row27686Orientation.signs 19 0x71a88793819398739173973191749783984098108493807387a184718473817387a187a3a371))).map Grid.toRows)
private def box27686_30_gram442_run0 : Option (Grid 12) := box27686_30_gram442_run0Rows.map Grid.ofRows
private theorem box27686_30_gram442_run0_eq : (box27686_30_gram441_left.bind (run row27686Orientation.signs 19 0x71a88793819398739173973191749783984098108493807387a184718473817387a187a3a371)) = box27686_30_gram442_run0 := by decide +kernel

private theorem box27686_30_gram442_run : box27686_30_gram441_left.bind (run row27686Orientation.signs 19 0x71a88793819398739173973191749783984098108493807387a184718473817387a187a3a371) = box27686_30_gram442_run0 :=
  box27686_30_gram442_run0_eq

def box27686_30_gram442 : Tree 12 := .close 19 0x71a88793819398739173973191749783984098108493807387a184718473817387a187a3a371
private theorem box27686_30_gram442_checked : box27686_30_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram441_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram442_run (by decide +kernel)

private theorem box27686_30_gram443_run : box27686_30_gram441_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram441_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram441_right

private def box27686_30_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram441_right 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram443_left : Option (Grid 12) := box27686_30_gram443_leftRows.map Grid.ofRows
private theorem box27686_30_gram443_left_eq : splitChild? row27686Orientation.signs box27686_30_gram441_right 0 0 1 7 (-108467895340889) false = box27686_30_gram443_left := by decide +kernel

private def box27686_30_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram441_right 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram443_right : Option (Grid 12) := box27686_30_gram443_rightRows.map Grid.ofRows
private theorem box27686_30_gram443_right_eq : splitChild? row27686Orientation.signs box27686_30_gram441_right 0 0 1 7 (-108467895340889) true = box27686_30_gram443_right := by decide +kernel

private def box27686_30_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram443_left.bind (run row27686Orientation.signs 12 0xa094a983a3414031981080a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_30_gram444_run0 : Option (Grid 12) := box27686_30_gram444_run0Rows.map Grid.ofRows
private theorem box27686_30_gram444_run0_eq : (box27686_30_gram443_left.bind (run row27686Orientation.signs 12 0xa094a983a3414031981080a3a0739143a471a37143717031)) = box27686_30_gram444_run0 := by decide +kernel

private theorem box27686_30_gram444_run : box27686_30_gram443_left.bind (run row27686Orientation.signs 12 0xa094a983a3414031981080a3a0739143a471a37143717031) = box27686_30_gram444_run0 :=
  box27686_30_gram444_run0_eq

def box27686_30_gram444 : Tree 12 := .close 12 0xa094a983a3414031981080a3a0739143a471a37143717031
private theorem box27686_30_gram444_checked : box27686_30_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram443_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram444_run (by decide +kernel)

private def box27686_30_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram443_right.bind (run row27686Orientation.signs 32 0xa094a0848493a983a073807380917051a34198a084a0a490914091a490a4a09487a3a983a341a0414031a940981080a38493a07380735073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_30_gram445_run0 : Option (Grid 12) := box27686_30_gram445_run0Rows.map Grid.ofRows
private theorem box27686_30_gram445_run0_eq : (box27686_30_gram443_right.bind (run row27686Orientation.signs 32 0xa094a0848493a983a073807380917051a34198a084a0a490914091a490a4a09487a3a983a341a0414031a940981080a38493a07380735073914375a1a471a371537143717031)) = box27686_30_gram445_run0 := by decide +kernel

private def box27686_30_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram445_run0.bind (run row27686Orientation.signs 3 0xa094a0848493))).map Grid.toRows)
private def box27686_30_gram445_run32 : Option (Grid 12) := box27686_30_gram445_run32Rows.map Grid.ofRows
private theorem box27686_30_gram445_run32_eq : (box27686_30_gram445_run0.bind (run row27686Orientation.signs 3 0xa094a0848493)) = box27686_30_gram445_run32 := by decide +kernel

private theorem box27686_30_gram445_run : box27686_30_gram443_right.bind (run row27686Orientation.signs 35 0xa094a0848493a983a073807380917051a34198a084a0a490914091a490a4a09487a3a983a341a0414031a940981080a38493a07380735073914375a1a471a371537143717031) = box27686_30_gram445_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa094a0848493a983a073807380917051a34198a084a0a490914091a490a4a09487a3a983a341a0414031a940981080a38493a07380735073914375a1a471a371537143717031 box27686_30_gram445_run0_eq (box27686_30_gram445_run32_eq)

def box27686_30_gram445 : Tree 12 := .close 35 0xa094a0848493a983a073807380917051a34198a084a0a490914091a490a4a09487a3a983a341a0414031a940981080a38493a07380735073914375a1a471a371537143717031
private theorem box27686_30_gram445_checked : box27686_30_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram443_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram445_run (by decide +kernel)

def box27686_30_gram443 : Tree 12 := .split 0 0x0 1 7 (-108467895340889) box27686_30_gram444 box27686_30_gram445
private theorem box27686_30_gram443_checked : box27686_30_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram441_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram443_run box27686_30_gram443_left_eq box27686_30_gram443_right_eq box27686_30_gram444_checked box27686_30_gram445_checked

def box27686_30_gram441 : Tree 12 := .split 3 0x914343717031 1 10 (108467895340888) box27686_30_gram442 box27686_30_gram443
private theorem box27686_30_gram441_checked : box27686_30_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram440_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram441_run box27686_30_gram441_left_eq box27686_30_gram441_right_eq box27686_30_gram442_checked box27686_30_gram443_checked

private def box27686_30_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram440_right.bind (run row27686Orientation.signs 4 0x4031914343717031))).map Grid.toRows)
private def box27686_30_gram446_run0 : Option (Grid 12) := box27686_30_gram446_run0Rows.map Grid.ofRows
private theorem box27686_30_gram446_run0_eq : (box27686_30_gram440_right.bind (run row27686Orientation.signs 4 0x4031914343717031)) = box27686_30_gram446_run0 := by decide +kernel

private theorem box27686_30_gram446_run : box27686_30_gram440_right.bind (run row27686Orientation.signs 4 0x4031914343717031) = box27686_30_gram446_run0 :=
  box27686_30_gram446_run0_eq

private def box27686_30_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram446_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram446_left : Option (Grid 12) := box27686_30_gram446_leftRows.map Grid.ofRows
private theorem box27686_30_gram446_left_eq : splitChild? row27686Orientation.signs box27686_30_gram446_run0 0 0 1 10 (108467895340888) false = box27686_30_gram446_left := by decide +kernel

private def box27686_30_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram446_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram446_right : Option (Grid 12) := box27686_30_gram446_rightRows.map Grid.ofRows
private theorem box27686_30_gram446_right_eq : splitChild? row27686Orientation.signs box27686_30_gram446_run0 0 0 1 10 (108467895340888) true = box27686_30_gram446_right := by decide +kernel

private def box27686_30_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram446_left.bind (run row27686Orientation.signs 20 0x91749783917387a1819098109174978398a0a9409810a073807387a1a34187a3a983a471a371a341))).map Grid.toRows)
private def box27686_30_gram447_run0 : Option (Grid 12) := box27686_30_gram447_run0Rows.map Grid.ofRows
private theorem box27686_30_gram447_run0_eq : (box27686_30_gram446_left.bind (run row27686Orientation.signs 20 0x91749783917387a1819098109174978398a0a9409810a073807387a1a34187a3a983a471a371a341)) = box27686_30_gram447_run0 := by decide +kernel

private theorem box27686_30_gram447_run : box27686_30_gram446_left.bind (run row27686Orientation.signs 20 0x91749783917387a1819098109174978398a0a9409810a073807387a1a34187a3a983a471a371a341) = box27686_30_gram447_run0 :=
  box27686_30_gram447_run0_eq

def box27686_30_gram447 : Tree 12 := .close 20 0x91749783917387a1819098109174978398a0a9409810a073807387a1a34187a3a983a471a371a341
private theorem box27686_30_gram447_checked : box27686_30_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram446_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram447_run (by decide +kernel)

private def box27686_30_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram446_right.bind (run row27686Orientation.signs 32 0x84a084a78793849397409741917497a3a983917398a097a3a98398a098408493a983984084939840849398108475857384738073a94087a3a073a0517051a341507385a175a154a1a471))).map Grid.toRows)
private def box27686_30_gram448_run0 : Option (Grid 12) := box27686_30_gram448_run0Rows.map Grid.ofRows
private theorem box27686_30_gram448_run0_eq : (box27686_30_gram446_right.bind (run row27686Orientation.signs 32 0x84a084a78793849397409741917497a3a983917398a097a3a98398a098408493a983984084939840849398108475857384738073a94087a3a073a0517051a341507385a175a154a1a471)) = box27686_30_gram448_run0 := by decide +kernel

private def box27686_30_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram448_run0.bind (run row27686Orientation.signs 5 0x84a084a7879384939740))).map Grid.toRows)
private def box27686_30_gram448_run32 : Option (Grid 12) := box27686_30_gram448_run32Rows.map Grid.ofRows
private theorem box27686_30_gram448_run32_eq : (box27686_30_gram448_run0.bind (run row27686Orientation.signs 5 0x84a084a7879384939740)) = box27686_30_gram448_run32 := by decide +kernel

private theorem box27686_30_gram448_run : box27686_30_gram446_right.bind (run row27686Orientation.signs 37 0x84a084a78793849397409741917497a3a983917398a097a3a98398a098408493a983984084939840849398108475857384738073a94087a3a073a0517051a341507385a175a154a1a471) = box27686_30_gram448_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x84a084a78793849397409741917497a3a983917398a097a3a98398a098408493a983984084939840849398108475857384738073a94087a3a073a0517051a341507385a175a154a1a471 box27686_30_gram448_run0_eq (box27686_30_gram448_run32_eq)

private def box27686_30_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram448_run32 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram448_left : Option (Grid 12) := box27686_30_gram448_leftRows.map Grid.ofRows
private theorem box27686_30_gram448_left_eq : splitChild? row27686Orientation.signs box27686_30_gram448_run32 0 0 1 7 (-108467895340889) false = box27686_30_gram448_left := by decide +kernel

private def box27686_30_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram448_run32 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram448_right : Option (Grid 12) := box27686_30_gram448_rightRows.map Grid.ofRows
private theorem box27686_30_gram448_right_eq : splitChild? row27686Orientation.signs box27686_30_gram448_run32 0 0 1 7 (-108467895340889) true = box27686_30_gram448_right := by decide +kernel

private def box27686_30_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram448_left.bind (run row27686Orientation.signs 7 0xa094a983a073a471a37170319840))).map Grid.toRows)
private def box27686_30_gram449_run0 : Option (Grid 12) := box27686_30_gram449_run0Rows.map Grid.ofRows
private theorem box27686_30_gram449_run0_eq : (box27686_30_gram448_left.bind (run row27686Orientation.signs 7 0xa094a983a073a471a37170319840)) = box27686_30_gram449_run0 := by decide +kernel

private theorem box27686_30_gram449_run : box27686_30_gram448_left.bind (run row27686Orientation.signs 7 0xa094a983a073a471a37170319840) = box27686_30_gram449_run0 :=
  box27686_30_gram449_run0_eq

def box27686_30_gram449 : Tree 12 := .close 7 0xa094a983a073a471a37170319840
private theorem box27686_30_gram449_checked : box27686_30_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram448_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram449_run (by decide +kernel)

private def box27686_30_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram448_right.bind (run row27686Orientation.signs 10 0xa094a983a0737051a3419810914375a1a4714371))).map Grid.toRows)
private def box27686_30_gram450_run0 : Option (Grid 12) := box27686_30_gram450_run0Rows.map Grid.ofRows
private theorem box27686_30_gram450_run0_eq : (box27686_30_gram448_right.bind (run row27686Orientation.signs 10 0xa094a983a0737051a3419810914375a1a4714371)) = box27686_30_gram450_run0 := by decide +kernel

private theorem box27686_30_gram450_run : box27686_30_gram448_right.bind (run row27686Orientation.signs 10 0xa094a983a0737051a3419810914375a1a4714371) = box27686_30_gram450_run0 :=
  box27686_30_gram450_run0_eq

def box27686_30_gram450 : Tree 12 := .close 10 0xa094a983a0737051a3419810914375a1a4714371
private theorem box27686_30_gram450_checked : box27686_30_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram448_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram450_run (by decide +kernel)

def box27686_30_gram448 : Tree 12 := .split 37 0x84a084a78793849397409741917497a3a983917398a097a3a98398a098408493a983984084939840849398108475857384738073a94087a3a073a0517051a341507385a175a154a1a471 1 7 (-108467895340889) box27686_30_gram449 box27686_30_gram450
private theorem box27686_30_gram448_checked : box27686_30_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram446_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram448_run box27686_30_gram448_left_eq box27686_30_gram448_right_eq box27686_30_gram449_checked box27686_30_gram450_checked

def box27686_30_gram446 : Tree 12 := .split 4 0x4031914343717031 1 10 (108467895340888) box27686_30_gram447 box27686_30_gram448
private theorem box27686_30_gram446_checked : box27686_30_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram440_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram446_run box27686_30_gram446_left_eq box27686_30_gram446_right_eq box27686_30_gram447_checked box27686_30_gram448_checked

def box27686_30_gram440 : Tree 12 := .split 5 0xa941437575a154a1a471 3 7 (10076956707081) box27686_30_gram441 box27686_30_gram446
theorem box27686_30_gram440_checked : box27686_30_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram439_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram440_run box27686_30_gram440_left_eq box27686_30_gram440_right_eq box27686_30_gram441_checked box27686_30_gram446_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

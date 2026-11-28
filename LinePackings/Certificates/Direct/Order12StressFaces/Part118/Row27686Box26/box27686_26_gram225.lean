module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram169_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_26_gram225_run0 : Option (Grid 12) := box27686_26_gram225_run0Rows.map Grid.ofRows
private theorem box27686_26_gram225_run0_eq : (box27686_26_gram169_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_26_gram225_run0 := by decide +kernel

private theorem box27686_26_gram225_run : box27686_26_gram169_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_26_gram225_run0 :=
  box27686_26_gram225_run0_eq

private def box27686_26_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram225_run0 0 0 1 10 (140865401964689) false).map Grid.toRows)
private def box27686_26_gram225_left : Option (Grid 12) := box27686_26_gram225_leftRows.map Grid.ofRows
private theorem box27686_26_gram225_left_eq : splitChild? row27686Orientation.signs box27686_26_gram225_run0 0 0 1 10 (140865401964689) false = box27686_26_gram225_left := by decide +kernel

private def box27686_26_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram225_run0 0 0 1 10 (140865401964689) true).map Grid.toRows)
private def box27686_26_gram225_right : Option (Grid 12) := box27686_26_gram225_rightRows.map Grid.ofRows
private theorem box27686_26_gram225_right_eq : splitChild? row27686Orientation.signs box27686_26_gram225_run0 0 0 1 10 (140865401964689) true = box27686_26_gram225_right := by decide +kernel

private def box27686_26_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram225_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_26_gram226_run0 : Option (Grid 12) := box27686_26_gram226_run0Rows.map Grid.ofRows
private theorem box27686_26_gram226_run0_eq : (box27686_26_gram225_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_26_gram226_run0 := by decide +kernel

private theorem box27686_26_gram226_run : box27686_26_gram225_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_26_gram226_run0 :=
  box27686_26_gram226_run0_eq

private def box27686_26_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram226_run0 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram226_left : Option (Grid 12) := box27686_26_gram226_leftRows.map Grid.ofRows
private theorem box27686_26_gram226_left_eq : splitChild? row27686Orientation.signs box27686_26_gram226_run0 0 0 1 7 (-139544374338108) false = box27686_26_gram226_left := by decide +kernel

private def box27686_26_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram226_run0 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram226_right : Option (Grid 12) := box27686_26_gram226_rightRows.map Grid.ofRows
private theorem box27686_26_gram226_right_eq : splitChild? row27686Orientation.signs box27686_26_gram226_run0 0 0 1 7 (-139544374338108) true = box27686_26_gram226_right := by decide +kernel

private def box27686_26_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram226_left.bind (run row27686Orientation.signs 6 0xa051a3415073a47143717031))).map Grid.toRows)
private def box27686_26_gram227_run0 : Option (Grid 12) := box27686_26_gram227_run0Rows.map Grid.ofRows
private theorem box27686_26_gram227_run0_eq : (box27686_26_gram226_left.bind (run row27686Orientation.signs 6 0xa051a3415073a47143717031)) = box27686_26_gram227_run0 := by decide +kernel

private theorem box27686_26_gram227_run : box27686_26_gram226_left.bind (run row27686Orientation.signs 6 0xa051a3415073a47143717031) = box27686_26_gram227_run0 :=
  box27686_26_gram227_run0_eq

private def box27686_26_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram227_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram227_left : Option (Grid 12) := box27686_26_gram227_leftRows.map Grid.ofRows
private theorem box27686_26_gram227_left_eq : splitChild? row27686Orientation.signs box27686_26_gram227_run0 0 0 3 7 (8315320747142) false = box27686_26_gram227_left := by decide +kernel

private def box27686_26_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram227_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram227_right : Option (Grid 12) := box27686_26_gram227_rightRows.map Grid.ofRows
private theorem box27686_26_gram227_right_eq : splitChild? row27686Orientation.signs box27686_26_gram227_run0 0 0 3 7 (8315320747142) true = box27686_26_gram227_right := by decide +kernel

private def box27686_26_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram227_left.bind (run row27686Orientation.signs 7 0x907397408073403187a343717031))).map Grid.toRows)
private def box27686_26_gram228_run0 : Option (Grid 12) := box27686_26_gram228_run0Rows.map Grid.ofRows
private theorem box27686_26_gram228_run0_eq : (box27686_26_gram227_left.bind (run row27686Orientation.signs 7 0x907397408073403187a343717031)) = box27686_26_gram228_run0 := by decide +kernel

private theorem box27686_26_gram228_run : box27686_26_gram227_left.bind (run row27686Orientation.signs 7 0x907397408073403187a343717031) = box27686_26_gram228_run0 :=
  box27686_26_gram228_run0_eq

private def box27686_26_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram228_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram228_left : Option (Grid 12) := box27686_26_gram228_leftRows.map Grid.ofRows
private theorem box27686_26_gram228_left_eq : splitChild? row27686Orientation.signs box27686_26_gram228_run0 0 0 1 10 (129547090978453) false = box27686_26_gram228_left := by decide +kernel

private def box27686_26_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram228_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram228_right : Option (Grid 12) := box27686_26_gram228_rightRows.map Grid.ofRows
private theorem box27686_26_gram228_right_eq : splitChild? row27686Orientation.signs box27686_26_gram228_run0 0 0 1 10 (129547090978453) true = box27686_26_gram228_right := by decide +kernel

private def box27686_26_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram228_left.bind (run row27686Orientation.signs 12 0xa094a983a341a49098708793a983a073a471a051a3419870))).map Grid.toRows)
private def box27686_26_gram229_run0 : Option (Grid 12) := box27686_26_gram229_run0Rows.map Grid.ofRows
private theorem box27686_26_gram229_run0_eq : (box27686_26_gram228_left.bind (run row27686Orientation.signs 12 0xa094a983a341a49098708793a983a073a471a051a3419870)) = box27686_26_gram229_run0 := by decide +kernel

private theorem box27686_26_gram229_run : box27686_26_gram228_left.bind (run row27686Orientation.signs 12 0xa094a983a341a49098708793a983a073a471a051a3419870) = box27686_26_gram229_run0 :=
  box27686_26_gram229_run0_eq

def box27686_26_gram229 : Tree 12 := .close 12 0xa094a983a341a49098708793a983a073a471a051a3419870
private theorem box27686_26_gram229_checked : box27686_26_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram228_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram229_run (by decide +kernel)

private def box27686_26_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram228_right.bind (run row27686Orientation.signs 3 0x879375a19870))).map Grid.toRows)
private def box27686_26_gram230_run0 : Option (Grid 12) := box27686_26_gram230_run0Rows.map Grid.ofRows
private theorem box27686_26_gram230_run0_eq : (box27686_26_gram228_right.bind (run row27686Orientation.signs 3 0x879375a19870)) = box27686_26_gram230_run0 := by decide +kernel

private theorem box27686_26_gram230_run : box27686_26_gram228_right.bind (run row27686Orientation.signs 3 0x879375a19870) = box27686_26_gram230_run0 :=
  box27686_26_gram230_run0_eq

private def box27686_26_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram230_run0 0 0 1 7 (-150202171511054) false).map Grid.toRows)
private def box27686_26_gram230_left : Option (Grid 12) := box27686_26_gram230_leftRows.map Grid.ofRows
private theorem box27686_26_gram230_left_eq : splitChild? row27686Orientation.signs box27686_26_gram230_run0 0 0 1 7 (-150202171511054) false = box27686_26_gram230_left := by decide +kernel

private def box27686_26_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram230_run0 0 0 1 7 (-150202171511054) true).map Grid.toRows)
private def box27686_26_gram230_right : Option (Grid 12) := box27686_26_gram230_rightRows.map Grid.ofRows
private theorem box27686_26_gram230_right_eq : splitChild? row27686Orientation.signs box27686_26_gram230_run0 0 0 1 7 (-150202171511054) true = box27686_26_gram230_right := by decide +kernel

private def box27686_26_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram230_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_26_gram231_run0 : Option (Grid 12) := box27686_26_gram231_run0Rows.map Grid.ofRows
private theorem box27686_26_gram231_run0_eq : (box27686_26_gram230_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_26_gram231_run0 := by decide +kernel

private theorem box27686_26_gram231_run : box27686_26_gram230_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_26_gram231_run0 :=
  box27686_26_gram231_run0_eq

def box27686_26_gram231 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_26_gram231_checked : box27686_26_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram231_run (by decide +kernel)

private def box27686_26_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram230_right.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a3714371))).map Grid.toRows)
private def box27686_26_gram232_run0 : Option (Grid 12) := box27686_26_gram232_run0Rows.map Grid.ofRows
private theorem box27686_26_gram232_run0_eq : (box27686_26_gram230_right.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a3714371)) = box27686_26_gram232_run0 := by decide +kernel

private theorem box27686_26_gram232_run : box27686_26_gram230_right.bind (run row27686Orientation.signs 9 0xa983a341a490a940a983a073a471a3714371) = box27686_26_gram232_run0 :=
  box27686_26_gram232_run0_eq

def box27686_26_gram232 : Tree 12 := .close 9 0xa983a341a490a940a983a073a471a3714371
private theorem box27686_26_gram232_checked : box27686_26_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram230_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram232_run (by decide +kernel)

def box27686_26_gram230 : Tree 12 := .split 3 0x879375a19870 1 7 (-150202171511054) box27686_26_gram231 box27686_26_gram232
private theorem box27686_26_gram230_checked : box27686_26_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram228_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram230_run box27686_26_gram230_left_eq box27686_26_gram230_right_eq box27686_26_gram231_checked box27686_26_gram232_checked

def box27686_26_gram228 : Tree 12 := .split 7 0x907397408073403187a343717031 1 10 (129547090978453) box27686_26_gram229 box27686_26_gram230
private theorem box27686_26_gram228_checked : box27686_26_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram227_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram228_run box27686_26_gram228_left_eq box27686_26_gram228_right_eq box27686_26_gram229_checked box27686_26_gram230_checked

private def box27686_26_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram227_right.bind (run row27686Orientation.signs 24 0xa094a983a0839073a341a490a37073a880a78793a9839870974087a3a07390738073a3414031a370974087a343717031))).map Grid.toRows)
private def box27686_26_gram233_run0 : Option (Grid 12) := box27686_26_gram233_run0Rows.map Grid.ofRows
private theorem box27686_26_gram233_run0_eq : (box27686_26_gram227_right.bind (run row27686Orientation.signs 24 0xa094a983a0839073a341a490a37073a880a78793a9839870974087a3a07390738073a3414031a370974087a343717031)) = box27686_26_gram233_run0 := by decide +kernel

private theorem box27686_26_gram233_run : box27686_26_gram227_right.bind (run row27686Orientation.signs 24 0xa094a983a0839073a341a490a37073a880a78793a9839870974087a3a07390738073a3414031a370974087a343717031) = box27686_26_gram233_run0 :=
  box27686_26_gram233_run0_eq

def box27686_26_gram233 : Tree 12 := .close 24 0xa094a983a0839073a341a490a37073a880a78793a9839870974087a3a07390738073a3414031a370974087a343717031
private theorem box27686_26_gram233_checked : box27686_26_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram227_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram233_run (by decide +kernel)

def box27686_26_gram227 : Tree 12 := .split 6 0xa051a3415073a47143717031 3 7 (8315320747142) box27686_26_gram228 box27686_26_gram233
private theorem box27686_26_gram227_checked : box27686_26_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram226_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram227_run box27686_26_gram227_left_eq box27686_26_gram227_right_eq box27686_26_gram228_checked box27686_26_gram233_checked

private def box27686_26_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram226_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_26_gram234_run0 : Option (Grid 12) := box27686_26_gram234_run0Rows.map Grid.ofRows
private theorem box27686_26_gram234_run0_eq : (box27686_26_gram226_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_26_gram234_run0 := by decide +kernel

private theorem box27686_26_gram234_run : box27686_26_gram226_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_26_gram234_run0 :=
  box27686_26_gram234_run0_eq

private def box27686_26_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram234_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram234_left : Option (Grid 12) := box27686_26_gram234_leftRows.map Grid.ofRows
private theorem box27686_26_gram234_left_eq : splitChild? row27686Orientation.signs box27686_26_gram234_run0 0 0 3 7 (8315320747142) false = box27686_26_gram234_left := by decide +kernel

private def box27686_26_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram234_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram234_right : Option (Grid 12) := box27686_26_gram234_rightRows.map Grid.ofRows
private theorem box27686_26_gram234_right_eq : splitChild? row27686Orientation.signs box27686_26_gram234_run0 0 0 3 7 (8315320747142) true = box27686_26_gram234_right := by decide +kernel

private def box27686_26_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram234_left.bind (run row27686Orientation.signs 10 0x9740907397409073974090734031974043717031))).map Grid.toRows)
private def box27686_26_gram235_run0 : Option (Grid 12) := box27686_26_gram235_run0Rows.map Grid.ofRows
private theorem box27686_26_gram235_run0_eq : (box27686_26_gram234_left.bind (run row27686Orientation.signs 10 0x9740907397409073974090734031974043717031)) = box27686_26_gram235_run0 := by decide +kernel

private theorem box27686_26_gram235_run : box27686_26_gram234_left.bind (run row27686Orientation.signs 10 0x9740907397409073974090734031974043717031) = box27686_26_gram235_run0 :=
  box27686_26_gram235_run0_eq

private def box27686_26_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram235_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram235_left : Option (Grid 12) := box27686_26_gram235_leftRows.map Grid.ofRows
private theorem box27686_26_gram235_left_eq : splitChild? row27686Orientation.signs box27686_26_gram235_run0 0 0 1 10 (129547090978453) false = box27686_26_gram235_left := by decide +kernel

private def box27686_26_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram235_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram235_right : Option (Grid 12) := box27686_26_gram235_rightRows.map Grid.ofRows
private theorem box27686_26_gram235_right_eq : splitChild? row27686Orientation.signs box27686_26_gram235_run0 0 0 1 10 (129547090978453) true = box27686_26_gram235_right := by decide +kernel

private def box27686_26_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram235_left.bind (run row27686Orientation.signs 32 0x84a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073984084a787938493984084a7879384938073984084a7879384938073987087938073987087938073987087a38073a34187a3a471a371a341))).map Grid.toRows)
private def box27686_26_gram236_run0 : Option (Grid 12) := box27686_26_gram236_run0Rows.map Grid.ofRows
private theorem box27686_26_gram236_run0_eq : (box27686_26_gram235_left.bind (run row27686Orientation.signs 32 0x84a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073984084a787938493984084a7879384938073984084a7879384938073987087938073987087938073987087a38073a34187a3a471a371a341)) = box27686_26_gram236_run0 := by decide +kernel

private def box27686_26_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram236_run0.bind (run row27686Orientation.signs 20 0x84a7879384938073984084a7879384938073984084a7879384938073984084a78793849380739840))).map Grid.toRows)
private def box27686_26_gram236_run32 : Option (Grid 12) := box27686_26_gram236_run32Rows.map Grid.ofRows
private theorem box27686_26_gram236_run32_eq : (box27686_26_gram236_run0.bind (run row27686Orientation.signs 20 0x84a7879384938073984084a7879384938073984084a7879384938073984084a78793849380739840)) = box27686_26_gram236_run32 := by decide +kernel

private theorem box27686_26_gram236_run : box27686_26_gram235_left.bind (run row27686Orientation.signs 52 0x84a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073984084a787938493984084a7879384938073984084a7879384938073987087938073987087938073987087a38073a34187a3a471a371a341) = box27686_26_gram236_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x84a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073984084a787938493984084a7879384938073984084a7879384938073987087938073987087938073987087a38073a34187a3a471a371a341 box27686_26_gram236_run0_eq (box27686_26_gram236_run32_eq)

private def box27686_26_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram236_run32 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram236_left : Option (Grid 12) := box27686_26_gram236_leftRows.map Grid.ofRows
private theorem box27686_26_gram236_left_eq : splitChild? row27686Orientation.signs box27686_26_gram236_run32 0 0 1 7 (-128886577165163) false = box27686_26_gram236_left := by decide +kernel

private def box27686_26_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram236_run32 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram236_right : Option (Grid 12) := box27686_26_gram236_rightRows.map Grid.ofRows
private theorem box27686_26_gram236_right_eq : splitChild? row27686Orientation.signs box27686_26_gram236_run32 0 0 1 7 (-128886577165163) true = box27686_26_gram236_right := by decide +kernel

private def box27686_26_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram236_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a3717031))).map Grid.toRows)
private def box27686_26_gram237_run0 : Option (Grid 12) := box27686_26_gram237_run0Rows.map Grid.ofRows
private theorem box27686_26_gram237_run0_eq : (box27686_26_gram236_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a3717031)) = box27686_26_gram237_run0 := by decide +kernel

private theorem box27686_26_gram237_run : box27686_26_gram236_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a3717031) = box27686_26_gram237_run0 :=
  box27686_26_gram237_run0_eq

def box27686_26_gram237 : Tree 12 := .close 6 0xa094a983a073a471a3717031
private theorem box27686_26_gram237_checked : box27686_26_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram236_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram237_run (by decide +kernel)

private def box27686_26_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram236_right.bind (run row27686Orientation.signs 10 0x30a1a370a094a983a0739073a471a37170319840))).map Grid.toRows)
private def box27686_26_gram238_run0 : Option (Grid 12) := box27686_26_gram238_run0Rows.map Grid.ofRows
private theorem box27686_26_gram238_run0_eq : (box27686_26_gram236_right.bind (run row27686Orientation.signs 10 0x30a1a370a094a983a0739073a471a37170319840)) = box27686_26_gram238_run0 := by decide +kernel

private theorem box27686_26_gram238_run : box27686_26_gram236_right.bind (run row27686Orientation.signs 10 0x30a1a370a094a983a0739073a471a37170319840) = box27686_26_gram238_run0 :=
  box27686_26_gram238_run0_eq

def box27686_26_gram238 : Tree 12 := .close 10 0x30a1a370a094a983a0739073a471a37170319840
private theorem box27686_26_gram238_checked : box27686_26_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram236_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram238_run (by decide +kernel)

def box27686_26_gram236 : Tree 12 := .split 52 0x84a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073984084a7879384938073984084a787938493984084a7879384938073984084a7879384938073987087938073987087938073987087a38073a34187a3a471a371a341 1 7 (-128886577165163) box27686_26_gram237 box27686_26_gram238
private theorem box27686_26_gram236_checked : box27686_26_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram235_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram236_run box27686_26_gram236_left_eq box27686_26_gram236_right_eq box27686_26_gram237_checked box27686_26_gram238_checked

private def box27686_26_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram235_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_26_gram239_run0 : Option (Grid 12) := box27686_26_gram239_run0Rows.map Grid.ofRows
private theorem box27686_26_gram239_run0_eq : (box27686_26_gram235_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_26_gram239_run0 := by decide +kernel

private theorem box27686_26_gram239_run : box27686_26_gram235_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_26_gram239_run0 :=
  box27686_26_gram239_run0_eq

private def box27686_26_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram239_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram239_left : Option (Grid 12) := box27686_26_gram239_leftRows.map Grid.ofRows
private theorem box27686_26_gram239_left_eq : splitChild? row27686Orientation.signs box27686_26_gram239_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram239_left := by decide +kernel

private def box27686_26_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram239_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram239_right : Option (Grid 12) := box27686_26_gram239_rightRows.map Grid.ofRows
private theorem box27686_26_gram239_right_eq : splitChild? row27686Orientation.signs box27686_26_gram239_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram239_right := by decide +kernel

private def box27686_26_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram239_left.bind (run row27686Orientation.signs 13 0xa094a9839073a34197409810a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_26_gram240_run0 : Option (Grid 12) := box27686_26_gram240_run0Rows.map Grid.ofRows
private theorem box27686_26_gram240_run0_eq : (box27686_26_gram239_left.bind (run row27686Orientation.signs 13 0xa094a9839073a34197409810a07380739143a471a37143717031)) = box27686_26_gram240_run0 := by decide +kernel

private theorem box27686_26_gram240_run : box27686_26_gram239_left.bind (run row27686Orientation.signs 13 0xa094a9839073a34197409810a07380739143a471a37143717031) = box27686_26_gram240_run0 :=
  box27686_26_gram240_run0_eq

def box27686_26_gram240 : Tree 12 := .close 13 0xa094a9839073a34197409810a07380739143a471a37143717031
private theorem box27686_26_gram240_checked : box27686_26_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram239_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram240_run (by decide +kernel)

private def box27686_26_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram239_right.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873a0738073981087a391738073a3414031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_26_gram241_run0 : Option (Grid 12) := box27686_26_gram241_run0Rows.map Grid.ofRows
private theorem box27686_26_gram241_run0_eq : (box27686_26_gram239_right.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873a0738073981087a391738073a3414031974087a3a471a37143717031)) = box27686_26_gram241_run0 := by decide +kernel

private theorem box27686_26_gram241_run : box27686_26_gram239_right.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873a0738073981087a391738073a3414031974087a3a471a37143717031) = box27686_26_gram241_run0 :=
  box27686_26_gram241_run0_eq

def box27686_26_gram241 : Tree 12 := .close 19 0xa094a0848493a9839873a0738073981087a391738073a3414031974087a3a471a37143717031
private theorem box27686_26_gram241_checked : box27686_26_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram239_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram241_run (by decide +kernel)

def box27686_26_gram239 : Tree 12 := .split 2 0x87a3a341 1 7 (-128886577165163) box27686_26_gram240 box27686_26_gram241
private theorem box27686_26_gram239_checked : box27686_26_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram235_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram239_run box27686_26_gram239_left_eq box27686_26_gram239_right_eq box27686_26_gram240_checked box27686_26_gram241_checked

def box27686_26_gram235 : Tree 12 := .split 10 0x9740907397409073974090734031974043717031 1 10 (129547090978453) box27686_26_gram236 box27686_26_gram239
private theorem box27686_26_gram235_checked : box27686_26_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram234_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram235_run box27686_26_gram235_left_eq box27686_26_gram235_right_eq box27686_26_gram236_checked box27686_26_gram239_checked

private def box27686_26_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram234_right.bind (run row27686Orientation.signs 11 0x9073974090738073974087a3a3414031507343717031))).map Grid.toRows)
private def box27686_26_gram242_run0 : Option (Grid 12) := box27686_26_gram242_run0Rows.map Grid.ofRows
private theorem box27686_26_gram242_run0_eq : (box27686_26_gram234_right.bind (run row27686Orientation.signs 11 0x9073974090738073974087a3a3414031507343717031)) = box27686_26_gram242_run0 := by decide +kernel

private theorem box27686_26_gram242_run : box27686_26_gram234_right.bind (run row27686Orientation.signs 11 0x9073974090738073974087a3a3414031507343717031) = box27686_26_gram242_run0 :=
  box27686_26_gram242_run0_eq

private def box27686_26_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram242_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram242_left : Option (Grid 12) := box27686_26_gram242_leftRows.map Grid.ofRows
private theorem box27686_26_gram242_left_eq : splitChild? row27686Orientation.signs box27686_26_gram242_run0 0 0 1 10 (129547090978453) false = box27686_26_gram242_left := by decide +kernel

private def box27686_26_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram242_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram242_right : Option (Grid 12) := box27686_26_gram242_rightRows.map Grid.ofRows
private theorem box27686_26_gram242_right_eq : splitChild? row27686Orientation.signs box27686_26_gram242_run0 0 0 1 10 (129547090978453) true = box27686_26_gram242_right := by decide +kernel

private def box27686_26_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram242_left.bind (run row27686Orientation.signs 12 0xa094a983a341a490a983a073a341987087a3a471a051a341))).map Grid.toRows)
private def box27686_26_gram243_run0 : Option (Grid 12) := box27686_26_gram243_run0Rows.map Grid.ofRows
private theorem box27686_26_gram243_run0_eq : (box27686_26_gram242_left.bind (run row27686Orientation.signs 12 0xa094a983a341a490a983a073a341987087a3a471a051a341)) = box27686_26_gram243_run0 := by decide +kernel

private theorem box27686_26_gram243_run : box27686_26_gram242_left.bind (run row27686Orientation.signs 12 0xa094a983a341a490a983a073a341987087a3a471a051a341) = box27686_26_gram243_run0 :=
  box27686_26_gram243_run0_eq

def box27686_26_gram243 : Tree 12 := .close 12 0xa094a983a341a490a983a073a341987087a3a471a051a341
private theorem box27686_26_gram243_checked : box27686_26_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram242_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram243_run (by decide +kernel)

private def box27686_26_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram242_right.bind (run row27686Orientation.signs 32 0x97a1973171a991a4a194917497a3a9839173a341a490a94097a3a983a073a341a490a9839873a073a34198a0a4909840a9838073a940984084a787a387938493a0738073a341987087a3a471a051a341))).map Grid.toRows)
private def box27686_26_gram244_run0 : Option (Grid 12) := box27686_26_gram244_run0Rows.map Grid.ofRows
private theorem box27686_26_gram244_run0_eq : (box27686_26_gram242_right.bind (run row27686Orientation.signs 32 0x97a1973171a991a4a194917497a3a9839173a341a490a94097a3a983a073a341a490a9839873a073a34198a0a4909840a9838073a940984084a787a387938493a0738073a341987087a3a471a051a341)) = box27686_26_gram244_run0 := by decide +kernel

private def box27686_26_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram244_run0.bind (run row27686Orientation.signs 8 0x97a1973171a991a4a194917497a3a983))).map Grid.toRows)
private def box27686_26_gram244_run32 : Option (Grid 12) := box27686_26_gram244_run32Rows.map Grid.ofRows
private theorem box27686_26_gram244_run32_eq : (box27686_26_gram244_run0.bind (run row27686Orientation.signs 8 0x97a1973171a991a4a194917497a3a983)) = box27686_26_gram244_run32 := by decide +kernel

private theorem box27686_26_gram244_run : box27686_26_gram242_right.bind (run row27686Orientation.signs 40 0x97a1973171a991a4a194917497a3a9839173a341a490a94097a3a983a073a341a490a9839873a073a34198a0a4909840a9838073a940984084a787a387938493a0738073a341987087a3a471a051a341) = box27686_26_gram244_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x97a1973171a991a4a194917497a3a9839173a341a490a94097a3a983a073a341a490a9839873a073a34198a0a4909840a9838073a940984084a787a387938493a0738073a341987087a3a471a051a341 box27686_26_gram244_run0_eq (box27686_26_gram244_run32_eq)

def box27686_26_gram244 : Tree 12 := .close 40 0x97a1973171a991a4a194917497a3a9839173a341a490a94097a3a983a073a341a490a9839873a073a34198a0a4909840a9838073a940984084a787a387938493a0738073a341987087a3a471a051a341
private theorem box27686_26_gram244_checked : box27686_26_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram242_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram244_run (by decide +kernel)

def box27686_26_gram242 : Tree 12 := .split 11 0x9073974090738073974087a3a3414031507343717031 1 10 (129547090978453) box27686_26_gram243 box27686_26_gram244
private theorem box27686_26_gram242_checked : box27686_26_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram234_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram242_run box27686_26_gram242_left_eq box27686_26_gram242_right_eq box27686_26_gram243_checked box27686_26_gram244_checked

def box27686_26_gram234 : Tree 12 := .split 2 0xa4719741 3 7 (8315320747142) box27686_26_gram235 box27686_26_gram242
private theorem box27686_26_gram234_checked : box27686_26_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram226_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram234_run box27686_26_gram234_left_eq box27686_26_gram234_right_eq box27686_26_gram235_checked box27686_26_gram242_checked

def box27686_26_gram226 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139544374338108) box27686_26_gram227 box27686_26_gram234
private theorem box27686_26_gram226_checked : box27686_26_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram225_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram226_run box27686_26_gram226_left_eq box27686_26_gram226_right_eq box27686_26_gram227_checked box27686_26_gram234_checked

private def box27686_26_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram225_right.bind (run row27686Orientation.signs 7 0xa05195414375507375a154a1a941))).map Grid.toRows)
private def box27686_26_gram245_run0 : Option (Grid 12) := box27686_26_gram245_run0Rows.map Grid.ofRows
private theorem box27686_26_gram245_run0_eq : (box27686_26_gram225_right.bind (run row27686Orientation.signs 7 0xa05195414375507375a154a1a941)) = box27686_26_gram245_run0 := by decide +kernel

private theorem box27686_26_gram245_run : box27686_26_gram225_right.bind (run row27686Orientation.signs 7 0xa05195414375507375a154a1a941) = box27686_26_gram245_run0 :=
  box27686_26_gram245_run0_eq

private def box27686_26_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram245_run0 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram245_left : Option (Grid 12) := box27686_26_gram245_leftRows.map Grid.ofRows
private theorem box27686_26_gram245_left_eq : splitChild? row27686Orientation.signs box27686_26_gram245_run0 0 0 1 7 (-139544374338108) false = box27686_26_gram245_left := by decide +kernel

private def box27686_26_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram245_run0 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram245_right : Option (Grid 12) := box27686_26_gram245_rightRows.map Grid.ofRows
private theorem box27686_26_gram245_right_eq : splitChild? row27686Orientation.signs box27686_26_gram245_run0 0 0 1 7 (-139544374338108) true = box27686_26_gram245_right := by decide +kernel

private def box27686_26_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram245_left.bind (run row27686Orientation.signs 9 0x974087a3a34175a1a4714371974175317031))).map Grid.toRows)
private def box27686_26_gram246_run0 : Option (Grid 12) := box27686_26_gram246_run0Rows.map Grid.ofRows
private theorem box27686_26_gram246_run0_eq : (box27686_26_gram245_left.bind (run row27686Orientation.signs 9 0x974087a3a34175a1a4714371974175317031)) = box27686_26_gram246_run0 := by decide +kernel

private theorem box27686_26_gram246_run : box27686_26_gram245_left.bind (run row27686Orientation.signs 9 0x974087a3a34175a1a4714371974175317031) = box27686_26_gram246_run0 :=
  box27686_26_gram246_run0_eq

private def box27686_26_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram246_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram246_left : Option (Grid 12) := box27686_26_gram246_leftRows.map Grid.ofRows
private theorem box27686_26_gram246_left_eq : splitChild? row27686Orientation.signs box27686_26_gram246_run0 0 0 3 7 (8315320747142) false = box27686_26_gram246_left := by decide +kernel

private def box27686_26_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram246_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram246_right : Option (Grid 12) := box27686_26_gram246_rightRows.map Grid.ofRows
private theorem box27686_26_gram246_right_eq : splitChild? row27686Orientation.signs box27686_26_gram246_run0 0 0 3 7 (8315320747142) true = box27686_26_gram246_right := by decide +kernel

private def box27686_26_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram246_left.bind (run row27686Orientation.signs 19 0xb39898739173a940974087939073974040319870974087a3a073907380735073537143717031))).map Grid.toRows)
private def box27686_26_gram247_run0 : Option (Grid 12) := box27686_26_gram247_run0Rows.map Grid.ofRows
private theorem box27686_26_gram247_run0_eq : (box27686_26_gram246_left.bind (run row27686Orientation.signs 19 0xb39898739173a940974087939073974040319870974087a3a073907380735073537143717031)) = box27686_26_gram247_run0 := by decide +kernel

private theorem box27686_26_gram247_run : box27686_26_gram246_left.bind (run row27686Orientation.signs 19 0xb39898739173a940974087939073974040319870974087a3a073907380735073537143717031) = box27686_26_gram247_run0 :=
  box27686_26_gram247_run0_eq

private def box27686_26_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram247_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram247_left : Option (Grid 12) := box27686_26_gram247_leftRows.map Grid.ofRows
private theorem box27686_26_gram247_left_eq : splitChild? row27686Orientation.signs box27686_26_gram247_run0 0 0 1 10 (152183712950925) false = box27686_26_gram247_left := by decide +kernel

private def box27686_26_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram247_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram247_right : Option (Grid 12) := box27686_26_gram247_rightRows.map Grid.ofRows
private theorem box27686_26_gram247_right_eq : splitChild? row27686Orientation.signs box27686_26_gram247_run0 0 0 1 10 (152183712950925) true = box27686_26_gram247_right := by decide +kernel

private def box27686_26_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram247_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_26_gram248_run0 : Option (Grid 12) := box27686_26_gram248_run0Rows.map Grid.ofRows
private theorem box27686_26_gram248_run0_eq : (box27686_26_gram247_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_26_gram248_run0 := by decide +kernel

private theorem box27686_26_gram248_run : box27686_26_gram247_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_26_gram248_run0 :=
  box27686_26_gram248_run0_eq

private def box27686_26_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram248_run0 0 0 1 7 (-150202171511054) false).map Grid.toRows)
private def box27686_26_gram248_left : Option (Grid 12) := box27686_26_gram248_leftRows.map Grid.ofRows
private theorem box27686_26_gram248_left_eq : splitChild? row27686Orientation.signs box27686_26_gram248_run0 0 0 1 7 (-150202171511054) false = box27686_26_gram248_left := by decide +kernel

private def box27686_26_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram248_run0 0 0 1 7 (-150202171511054) true).map Grid.toRows)
private def box27686_26_gram248_right : Option (Grid 12) := box27686_26_gram248_rightRows.map Grid.ofRows
private theorem box27686_26_gram248_right_eq : splitChild? row27686Orientation.signs box27686_26_gram248_run0 0 0 1 7 (-150202171511054) true = box27686_26_gram248_right := by decide +kernel

private def box27686_26_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram248_left.bind (run row27686Orientation.signs 3 0x73a8a3757531))).map Grid.toRows)
private def box27686_26_gram249_run0 : Option (Grid 12) := box27686_26_gram249_run0Rows.map Grid.ofRows
private theorem box27686_26_gram249_run0_eq : (box27686_26_gram248_left.bind (run row27686Orientation.signs 3 0x73a8a3757531)) = box27686_26_gram249_run0 := by decide +kernel

private theorem box27686_26_gram249_run : box27686_26_gram248_left.bind (run row27686Orientation.signs 3 0x73a8a3757531) = box27686_26_gram249_run0 :=
  box27686_26_gram249_run0_eq

def box27686_26_gram249 : Tree 12 := .close 3 0x73a8a3757531
private theorem box27686_26_gram249_checked : box27686_26_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram248_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram249_run (by decide +kernel)

private def box27686_26_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram248_right.bind (run row27686Orientation.signs 23 0x40a9a9b8ba81b19891a5b1938193a983987395739173a341a940974087a3a073907375a140a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram250_run0 : Option (Grid 12) := box27686_26_gram250_run0Rows.map Grid.ofRows
private theorem box27686_26_gram250_run0_eq : (box27686_26_gram248_right.bind (run row27686Orientation.signs 23 0x40a9a9b8ba81b19891a5b1938193a983987395739173a341a940974087a3a073907375a140a1a471a37143717031)) = box27686_26_gram250_run0 := by decide +kernel

private theorem box27686_26_gram250_run : box27686_26_gram248_right.bind (run row27686Orientation.signs 23 0x40a9a9b8ba81b19891a5b1938193a983987395739173a341a940974087a3a073907375a140a1a471a37143717031) = box27686_26_gram250_run0 :=
  box27686_26_gram250_run0_eq

def box27686_26_gram250 : Tree 12 := .close 23 0x40a9a9b8ba81b19891a5b1938193a983987395739173a341a940974087a3a073907375a140a1a471a37143717031
private theorem box27686_26_gram250_checked : box27686_26_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram248_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram250_run (by decide +kernel)

def box27686_26_gram248 : Tree 12 := .split 1 0xa051 1 7 (-150202171511054) box27686_26_gram249 box27686_26_gram250
private theorem box27686_26_gram248_checked : box27686_26_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram247_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram248_run box27686_26_gram248_left_eq box27686_26_gram248_right_eq box27686_26_gram249_checked box27686_26_gram250_checked

private def box27686_26_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram247_right.bind (run row27686Orientation.signs 32 0xa1757194a17497a375a39173a34197a0a490a9b89873a073ba81a351b19891a587a3b1938193987395735371a341a94091a587a39573a07375a1a471a351a051))).map Grid.toRows)
private def box27686_26_gram251_run0 : Option (Grid 12) := box27686_26_gram251_run0Rows.map Grid.ofRows
private theorem box27686_26_gram251_run0_eq : (box27686_26_gram247_right.bind (run row27686Orientation.signs 32 0xa1757194a17497a375a39173a34197a0a490a9b89873a073ba81a351b19891a587a3b1938193987395735371a341a94091a587a39573a07375a1a471a351a051)) = box27686_26_gram251_run0 := by decide +kernel

private theorem box27686_26_gram251_run : box27686_26_gram247_right.bind (run row27686Orientation.signs 32 0xa1757194a17497a375a39173a34197a0a490a9b89873a073ba81a351b19891a587a3b1938193987395735371a341a94091a587a39573a07375a1a471a351a051) = box27686_26_gram251_run0 :=
  box27686_26_gram251_run0_eq

def box27686_26_gram251 : Tree 12 := .close 32 0xa1757194a17497a375a39173a34197a0a490a9b89873a073ba81a351b19891a587a3b1938193987395735371a341a94091a587a39573a07375a1a471a351a051
private theorem box27686_26_gram251_checked : box27686_26_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram247_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram251_run (by decide +kernel)

def box27686_26_gram247 : Tree 12 := .split 19 0xb39898739173a940974087939073974040319870974087a3a073907380735073537143717031 1 10 (152183712950925) box27686_26_gram248 box27686_26_gram251
private theorem box27686_26_gram247_checked : box27686_26_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram246_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram247_run box27686_26_gram247_left_eq box27686_26_gram247_right_eq box27686_26_gram248_checked box27686_26_gram251_checked

private def box27686_26_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram246_right.bind (run row27686Orientation.signs 16 0x917497a3a9839173a3419870a940974071a5a375907380735371437175317031))).map Grid.toRows)
private def box27686_26_gram252_run0 : Option (Grid 12) := box27686_26_gram252_run0Rows.map Grid.ofRows
private theorem box27686_26_gram252_run0_eq : (box27686_26_gram246_right.bind (run row27686Orientation.signs 16 0x917497a3a9839173a3419870a940974071a5a375907380735371437175317031)) = box27686_26_gram252_run0 := by decide +kernel

private theorem box27686_26_gram252_run : box27686_26_gram246_right.bind (run row27686Orientation.signs 16 0x917497a3a9839173a3419870a940974071a5a375907380735371437175317031) = box27686_26_gram252_run0 :=
  box27686_26_gram252_run0_eq

def box27686_26_gram252 : Tree 12 := .close 16 0x917497a3a9839173a3419870a940974071a5a375907380735371437175317031
private theorem box27686_26_gram252_checked : box27686_26_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram246_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram252_run (by decide +kernel)

def box27686_26_gram246 : Tree 12 := .split 9 0x974087a3a34175a1a4714371974175317031 3 7 (8315320747142) box27686_26_gram247 box27686_26_gram252
private theorem box27686_26_gram246_checked : box27686_26_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram245_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram246_run box27686_26_gram246_left_eq box27686_26_gram246_right_eq box27686_26_gram247_checked box27686_26_gram252_checked

private def box27686_26_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram245_right.bind (run row27686Orientation.signs 3 0xa341a4719741))).map Grid.toRows)
private def box27686_26_gram253_run0 : Option (Grid 12) := box27686_26_gram253_run0Rows.map Grid.ofRows
private theorem box27686_26_gram253_run0_eq : (box27686_26_gram245_right.bind (run row27686Orientation.signs 3 0xa341a4719741)) = box27686_26_gram253_run0 := by decide +kernel

private theorem box27686_26_gram253_run : box27686_26_gram245_right.bind (run row27686Orientation.signs 3 0xa341a4719741) = box27686_26_gram253_run0 :=
  box27686_26_gram253_run0_eq

private def box27686_26_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram253_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram253_left : Option (Grid 12) := box27686_26_gram253_leftRows.map Grid.ofRows
private theorem box27686_26_gram253_left_eq : splitChild? row27686Orientation.signs box27686_26_gram253_run0 0 0 3 7 (8315320747142) false = box27686_26_gram253_left := by decide +kernel

private def box27686_26_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram253_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram253_right : Option (Grid 12) := box27686_26_gram253_rightRows.map Grid.ofRows
private theorem box27686_26_gram253_right_eq : splitChild? row27686Orientation.signs box27686_26_gram253_run0 0 0 3 7 (8315320747142) true = box27686_26_gram253_right := by decide +kernel

private def box27686_26_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram253_left.bind (run row27686Orientation.signs 7 0x9740907340319740507343717031))).map Grid.toRows)
private def box27686_26_gram254_run0 : Option (Grid 12) := box27686_26_gram254_run0Rows.map Grid.ofRows
private theorem box27686_26_gram254_run0_eq : (box27686_26_gram253_left.bind (run row27686Orientation.signs 7 0x9740907340319740507343717031)) = box27686_26_gram254_run0 := by decide +kernel

private theorem box27686_26_gram254_run : box27686_26_gram253_left.bind (run row27686Orientation.signs 7 0x9740907340319740507343717031) = box27686_26_gram254_run0 :=
  box27686_26_gram254_run0_eq

private def box27686_26_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram254_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram254_left : Option (Grid 12) := box27686_26_gram254_leftRows.map Grid.ofRows
private theorem box27686_26_gram254_left_eq : splitChild? row27686Orientation.signs box27686_26_gram254_run0 0 0 1 10 (152183712950925) false = box27686_26_gram254_left := by decide +kernel

private def box27686_26_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram254_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram254_right : Option (Grid 12) := box27686_26_gram254_rightRows.map Grid.ofRows
private theorem box27686_26_gram254_right_eq : splitChild? row27686Orientation.signs box27686_26_gram254_run0 0 0 1 10 (152183712950925) true = box27686_26_gram254_right := by decide +kernel

private def box27686_26_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram254_left.bind (run row27686Orientation.signs 19 0x84938073984084a787938493984084a787938493807398a3a940a341a04187a3a471a051a341))).map Grid.toRows)
private def box27686_26_gram255_run0 : Option (Grid 12) := box27686_26_gram255_run0Rows.map Grid.ofRows
private theorem box27686_26_gram255_run0_eq : (box27686_26_gram254_left.bind (run row27686Orientation.signs 19 0x84938073984084a787938493984084a787938493807398a3a940a341a04187a3a471a051a341)) = box27686_26_gram255_run0 := by decide +kernel

private theorem box27686_26_gram255_run : box27686_26_gram254_left.bind (run row27686Orientation.signs 19 0x84938073984084a787938493984084a787938493807398a3a940a341a04187a3a471a051a341) = box27686_26_gram255_run0 :=
  box27686_26_gram255_run0_eq

private def box27686_26_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram255_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram255_left : Option (Grid 12) := box27686_26_gram255_leftRows.map Grid.ofRows
private theorem box27686_26_gram255_left_eq : splitChild? row27686Orientation.signs box27686_26_gram255_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram255_left := by decide +kernel

private def box27686_26_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram255_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram255_right : Option (Grid 12) := box27686_26_gram255_rightRows.map Grid.ofRows
private theorem box27686_26_gram255_right_eq : splitChild? row27686Orientation.signs box27686_26_gram255_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram255_right := by decide +kernel

private def box27686_26_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram255_left.bind (run row27686Orientation.signs 32 0x40a9a9b8ba7398739073b3a9b7a8ba83b783a9409740b3a9b39887a38793a9839873a341a0414031a9409840974084a787a387938493a07390738073a471a371437170319840))).map Grid.toRows)
private def box27686_26_gram256_run0 : Option (Grid 12) := box27686_26_gram256_run0Rows.map Grid.ofRows
private theorem box27686_26_gram256_run0_eq : (box27686_26_gram255_left.bind (run row27686Orientation.signs 32 0x40a9a9b8ba7398739073b3a9b7a8ba83b783a9409740b3a9b39887a38793a9839873a341a0414031a9409840974084a787a387938493a07390738073a471a371437170319840)) = box27686_26_gram256_run0 := by decide +kernel

private def box27686_26_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram256_run0.bind (run row27686Orientation.signs 3 0x40a9a9b8ba73))).map Grid.toRows)
private def box27686_26_gram256_run32 : Option (Grid 12) := box27686_26_gram256_run32Rows.map Grid.ofRows
private theorem box27686_26_gram256_run32_eq : (box27686_26_gram256_run0.bind (run row27686Orientation.signs 3 0x40a9a9b8ba73)) = box27686_26_gram256_run32 := by decide +kernel

private theorem box27686_26_gram256_run : box27686_26_gram255_left.bind (run row27686Orientation.signs 35 0x40a9a9b8ba7398739073b3a9b7a8ba83b783a9409740b3a9b39887a38793a9839873a341a0414031a9409840974084a787a387938493a07390738073a471a371437170319840) = box27686_26_gram256_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x40a9a9b8ba7398739073b3a9b7a8ba83b783a9409740b3a9b39887a38793a9839873a341a0414031a9409840974084a787a387938493a07390738073a471a371437170319840 box27686_26_gram256_run0_eq (box27686_26_gram256_run32_eq)

def box27686_26_gram256 : Tree 12 := .close 35 0x40a9a9b8ba7398739073b3a9b7a8ba83b783a9409740b3a9b39887a38793a9839873a341a0414031a9409840974084a787a387938493a07390738073a471a371437170319840
private theorem box27686_26_gram256_checked : box27686_26_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram255_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram256_run (by decide +kernel)

private def box27686_26_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram255_right.bind (run row27686Orientation.signs 24 0xba81b1938173a940b398879398739173907397409073a0515031974087a35371a3414031984075a1a471847143717031))).map Grid.toRows)
private def box27686_26_gram257_run0 : Option (Grid 12) := box27686_26_gram257_run0Rows.map Grid.ofRows
private theorem box27686_26_gram257_run0_eq : (box27686_26_gram255_right.bind (run row27686Orientation.signs 24 0xba81b1938173a940b398879398739173907397409073a0515031974087a35371a3414031984075a1a471847143717031)) = box27686_26_gram257_run0 := by decide +kernel

private theorem box27686_26_gram257_run : box27686_26_gram255_right.bind (run row27686Orientation.signs 24 0xba81b1938173a940b398879398739173907397409073a0515031974087a35371a3414031984075a1a471847143717031) = box27686_26_gram257_run0 :=
  box27686_26_gram257_run0_eq

private def box27686_26_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram257_run0 0 0 3 7 (2419439949055) false).map Grid.toRows)
private def box27686_26_gram257_left : Option (Grid 12) := box27686_26_gram257_leftRows.map Grid.ofRows
private theorem box27686_26_gram257_left_eq : splitChild? row27686Orientation.signs box27686_26_gram257_run0 0 0 3 7 (2419439949055) false = box27686_26_gram257_left := by decide +kernel

private def box27686_26_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram257_run0 0 0 3 7 (2419439949055) true).map Grid.toRows)
private def box27686_26_gram257_right : Option (Grid 12) := box27686_26_gram257_rightRows.map Grid.ofRows
private theorem box27686_26_gram257_right_eq : splitChild? row27686Orientation.signs box27686_26_gram257_run0 0 0 3 7 (2419439949055) true = box27686_26_gram257_right := by decide +kernel

private def box27686_26_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram257_left.bind (run row27686Orientation.signs 18 0x52b6b265b573b273b781b3a9a9b8b7a8b198987352738173ba813270b19887a387939873))).map Grid.toRows)
private def box27686_26_gram258_run0 : Option (Grid 12) := box27686_26_gram258_run0Rows.map Grid.ofRows
private theorem box27686_26_gram258_run0_eq : (box27686_26_gram257_left.bind (run row27686Orientation.signs 18 0x52b6b265b573b273b781b3a9a9b8b7a8b198987352738173ba813270b19887a387939873)) = box27686_26_gram258_run0 := by decide +kernel

private theorem box27686_26_gram258_run : box27686_26_gram257_left.bind (run row27686Orientation.signs 18 0x52b6b265b573b273b781b3a9a9b8b7a8b198987352738173ba813270b19887a387939873) = box27686_26_gram258_run0 :=
  box27686_26_gram258_run0_eq

def box27686_26_gram258 : Tree 12 := .close 18 0x52b6b265b573b273b781b3a9a9b8b7a8b198987352738173ba813270b19887a387939873
private theorem box27686_26_gram258_checked : box27686_26_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram257_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram258_run (by decide +kernel)

private def box27686_26_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram257_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b2a39873b573a2735273ba81b781a3413270a9409740b3a9b7a8b398b19887a38793a98398738173a0739073a371537143717031))).map Grid.toRows)
private def box27686_26_gram259_run0 : Option (Grid 12) := box27686_26_gram259_run0Rows.map Grid.ofRows
private theorem box27686_26_gram259_run0_eq : (box27686_26_gram257_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b2a39873b573a2735273ba81b781a3413270a9409740b3a9b7a8b398b19887a38793a98398738173a0739073a371537143717031)) = box27686_26_gram259_run0 := by decide +kernel

private def box27686_26_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram259_run0.bind (run row27686Orientation.signs 4 0xb265b573b273b753))).map Grid.toRows)
private def box27686_26_gram259_run32 : Option (Grid 12) := box27686_26_gram259_run32Rows.map Grid.ofRows
private theorem box27686_26_gram259_run32_eq : (box27686_26_gram259_run0.bind (run row27686Orientation.signs 4 0xb265b573b273b753)) = box27686_26_gram259_run32 := by decide +kernel

private theorem box27686_26_gram259_run : box27686_26_gram257_right.bind (run row27686Orientation.signs 36 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b2a39873b573a2735273ba81b781a3413270a9409740b3a9b7a8b398b19887a38793a98398738173a0739073a371537143717031) = box27686_26_gram259_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b2a39873b573a2735273ba81b781a3413270a9409740b3a9b7a8b398b19887a38793a98398738173a0739073a371537143717031 box27686_26_gram259_run0_eq (box27686_26_gram259_run32_eq)

def box27686_26_gram259 : Tree 12 := .close 36 0xb265b573b273b753b732b3a9a9b8b7a852b6b265b2a39873b573a2735273ba81b781a3413270a9409740b3a9b7a8b398b19887a38793a98398738173a0739073a371537143717031
private theorem box27686_26_gram259_checked : box27686_26_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram257_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram259_run (by decide +kernel)

def box27686_26_gram257 : Tree 12 := .split 24 0xba81b1938173a940b398879398739173907397409073a0515031974087a35371a3414031984075a1a471847143717031 3 7 (2419439949055) box27686_26_gram258 box27686_26_gram259
private theorem box27686_26_gram257_checked : box27686_26_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram255_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram257_run box27686_26_gram257_left_eq box27686_26_gram257_right_eq box27686_26_gram258_checked box27686_26_gram259_checked

def box27686_26_gram255 : Tree 12 := .split 19 0x84938073984084a787938493984084a787938493807398a3a940a341a04187a3a471a051a341 1 7 (-128886577165163) box27686_26_gram256 box27686_26_gram257
private theorem box27686_26_gram255_checked : box27686_26_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram254_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram255_run box27686_26_gram255_left_eq box27686_26_gram255_right_eq box27686_26_gram256_checked box27686_26_gram257_checked

private def box27686_26_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram254_right.bind (run row27686Orientation.signs 12 0x98408073847184a78793849398a387a3a341a940a471a051))).map Grid.toRows)
private def box27686_26_gram260_run0 : Option (Grid 12) := box27686_26_gram260_run0Rows.map Grid.ofRows
private theorem box27686_26_gram260_run0_eq : (box27686_26_gram254_right.bind (run row27686Orientation.signs 12 0x98408073847184a78793849398a387a3a341a940a471a051)) = box27686_26_gram260_run0 := by decide +kernel

private theorem box27686_26_gram260_run : box27686_26_gram254_right.bind (run row27686Orientation.signs 12 0x98408073847184a78793849398a387a3a341a940a471a051) = box27686_26_gram260_run0 :=
  box27686_26_gram260_run0_eq

private def box27686_26_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram260_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram260_left : Option (Grid 12) := box27686_26_gram260_leftRows.map Grid.ofRows
private theorem box27686_26_gram260_left_eq : splitChild? row27686Orientation.signs box27686_26_gram260_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram260_left := by decide +kernel

private def box27686_26_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram260_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram260_right : Option (Grid 12) := box27686_26_gram260_rightRows.map Grid.ofRows
private theorem box27686_26_gram260_right_eq : splitChild? row27686Orientation.signs box27686_26_gram260_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram260_right := by decide +kernel

private def box27686_26_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram260_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375ba81b781a9409740b7a8b1988793b1938193ba839873b57391739073a05150319740b398b78398735371a3414031974075a1a471437175317031))).map Grid.toRows)
private def box27686_26_gram261_run0 : Option (Grid 12) := box27686_26_gram261_run0Rows.map Grid.ofRows
private theorem box27686_26_gram261_run0_eq : (box27686_26_gram260_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375ba81b781a9409740b7a8b1988793b1938193ba839873b57391739073a05150319740b398b78398735371a3414031974075a1a471437175317031)) = box27686_26_gram261_run0 := by decide +kernel

private def box27686_26_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram261_run0.bind (run row27686Orientation.signs 3 0xb793b753b3a9))).map Grid.toRows)
private def box27686_26_gram261_run32 : Option (Grid 12) := box27686_26_gram261_run32Rows.map Grid.ofRows
private theorem box27686_26_gram261_run32_eq : (box27686_26_gram261_run0.bind (run row27686Orientation.signs 3 0xb793b753b3a9)) = box27686_26_gram261_run32 := by decide +kernel

private theorem box27686_26_gram261_run : box27686_26_gram260_left.bind (run row27686Orientation.signs 35 0xb793b753b3a9a9b8b7a8b375ba81b781a9409740b7a8b1988793b1938193ba839873b57391739073a05150319740b398b78398735371a3414031974075a1a471437175317031) = box27686_26_gram261_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb793b753b3a9a9b8b7a8b375ba81b781a9409740b7a8b1988793b1938193ba839873b57391739073a05150319740b398b78398735371a3414031974075a1a471437175317031 box27686_26_gram261_run0_eq (box27686_26_gram261_run32_eq)

def box27686_26_gram261 : Tree 12 := .close 35 0xb793b753b3a9a9b8b7a8b375ba81b781a9409740b7a8b1988793b1938193ba839873b57391739073a05150319740b398b78398735371a3414031974075a1a471437175317031
private theorem box27686_26_gram261_checked : box27686_26_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram260_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram261_run (by decide +kernel)

private def box27686_26_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram260_right.bind (run row27686Orientation.signs 32 0x70527532325152b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193987391738173a9409740b3988793987352739073a0515031974087a390735371a341403132702170974075a1a47143717031))).map Grid.toRows)
private def box27686_26_gram262_run0 : Option (Grid 12) := box27686_26_gram262_run0Rows.map Grid.ofRows
private theorem box27686_26_gram262_run0_eq : (box27686_26_gram260_right.bind (run row27686Orientation.signs 32 0x70527532325152b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193987391738173a9409740b3988793987352739073a0515031974087a390735371a341403132702170974075a1a47143717031)) = box27686_26_gram262_run0 := by decide +kernel

private def box27686_26_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram262_run0.bind (run row27686Orientation.signs 9 0x70527532325152b6b265b573b273b781b3a9))).map Grid.toRows)
private def box27686_26_gram262_run32 : Option (Grid 12) := box27686_26_gram262_run32Rows.map Grid.ofRows
private theorem box27686_26_gram262_run32_eq : (box27686_26_gram262_run0.bind (run row27686Orientation.signs 9 0x70527532325152b6b265b573b273b781b3a9)) = box27686_26_gram262_run32 := by decide +kernel

private theorem box27686_26_gram262_run : box27686_26_gram260_right.bind (run row27686Orientation.signs 41 0x70527532325152b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193987391738173a9409740b3988793987352739073a0515031974087a390735371a341403132702170974075a1a47143717031) = box27686_26_gram262_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x70527532325152b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193987391738173a9409740b3988793987352739073a0515031974087a390735371a341403132702170974075a1a47143717031 box27686_26_gram262_run0_eq (box27686_26_gram262_run32_eq)

def box27686_26_gram262 : Tree 12 := .close 41 0x70527532325152b6b265b573b273b781b3a9a9b8b7a88173ba81b1988793b193987391738173a9409740b3988793987352739073a0515031974087a390735371a341403132702170974075a1a47143717031
private theorem box27686_26_gram262_checked : box27686_26_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram260_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram262_run (by decide +kernel)

def box27686_26_gram260 : Tree 12 := .split 12 0x98408073847184a78793849398a387a3a341a940a471a051 1 7 (-128886577165163) box27686_26_gram261 box27686_26_gram262
private theorem box27686_26_gram260_checked : box27686_26_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram254_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram260_run box27686_26_gram260_left_eq box27686_26_gram260_right_eq box27686_26_gram261_checked box27686_26_gram262_checked

def box27686_26_gram254 : Tree 12 := .split 7 0x9740907340319740507343717031 1 10 (152183712950925) box27686_26_gram255 box27686_26_gram260
private theorem box27686_26_gram254_checked : box27686_26_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram253_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram254_run box27686_26_gram254_left_eq box27686_26_gram254_right_eq box27686_26_gram255_checked box27686_26_gram260_checked

private def box27686_26_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram253_right.bind (run row27686Orientation.signs 27 0x9840974084938471984084a78793984084a787938493984084a787938493907380739870974087a38073a341403187a3507343717031))).map Grid.toRows)
private def box27686_26_gram263_run0 : Option (Grid 12) := box27686_26_gram263_run0Rows.map Grid.ofRows
private theorem box27686_26_gram263_run0_eq : (box27686_26_gram253_right.bind (run row27686Orientation.signs 27 0x9840974084938471984084a78793984084a787938493984084a787938493907380739870974087a38073a341403187a3507343717031)) = box27686_26_gram263_run0 := by decide +kernel

private theorem box27686_26_gram263_run : box27686_26_gram253_right.bind (run row27686Orientation.signs 27 0x9840974084938471984084a78793984084a787938493984084a787938493907380739870974087a38073a341403187a3507343717031) = box27686_26_gram263_run0 :=
  box27686_26_gram263_run0_eq

private def box27686_26_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram263_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram263_left : Option (Grid 12) := box27686_26_gram263_leftRows.map Grid.ofRows
private theorem box27686_26_gram263_left_eq : splitChild? row27686Orientation.signs box27686_26_gram263_run0 0 0 1 10 (152183712950925) false = box27686_26_gram263_left := by decide +kernel

private def box27686_26_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram263_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram263_right : Option (Grid 12) := box27686_26_gram263_rightRows.map Grid.ofRows
private theorem box27686_26_gram263_right_eq : splitChild? row27686Orientation.signs box27686_26_gram263_run0 0 0 1 10 (152183712950925) true = box27686_26_gram263_right := by decide +kernel

private def box27686_26_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram263_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_26_gram264_run0 : Option (Grid 12) := box27686_26_gram264_run0Rows.map Grid.ofRows
private theorem box27686_26_gram264_run0_eq : (box27686_26_gram263_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_26_gram264_run0 := by decide +kernel

private theorem box27686_26_gram264_run : box27686_26_gram263_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_26_gram264_run0 :=
  box27686_26_gram264_run0_eq

private def box27686_26_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram264_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram264_left : Option (Grid 12) := box27686_26_gram264_leftRows.map Grid.ofRows
private theorem box27686_26_gram264_left_eq : splitChild? row27686Orientation.signs box27686_26_gram264_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram264_left := by decide +kernel

private def box27686_26_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram264_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram264_right : Option (Grid 12) := box27686_26_gram264_rightRows.map Grid.ofRows
private theorem box27686_26_gram264_right_eq : splitChild? row27686Orientation.signs box27686_26_gram264_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram264_right := by decide +kernel

private def box27686_26_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram264_left.bind (run row27686Orientation.signs 14 0xa094a98398739073a341a4909740a983a0739073a341a47143717031))).map Grid.toRows)
private def box27686_26_gram265_run0 : Option (Grid 12) := box27686_26_gram265_run0Rows.map Grid.ofRows
private theorem box27686_26_gram265_run0_eq : (box27686_26_gram264_left.bind (run row27686Orientation.signs 14 0xa094a98398739073a341a4909740a983a0739073a341a47143717031)) = box27686_26_gram265_run0 := by decide +kernel

private theorem box27686_26_gram265_run : box27686_26_gram264_left.bind (run row27686Orientation.signs 14 0xa094a98398739073a341a4909740a983a0739073a341a47143717031) = box27686_26_gram265_run0 :=
  box27686_26_gram265_run0_eq

def box27686_26_gram265 : Tree 12 := .close 14 0xa094a98398739073a341a4909740a983a0739073a341a47143717031
private theorem box27686_26_gram265_checked : box27686_26_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram264_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram265_run (by decide +kernel)

private def box27686_26_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram264_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9b7a887a38793ba83a983a341a490a9409740b3a9b398a98398735273a07390735371a34140313270a9409740a073907375a1a47143717031))).map Grid.toRows)
private def box27686_26_gram266_run0 : Option (Grid 12) := box27686_26_gram266_run0Rows.map Grid.ofRows
private theorem box27686_26_gram266_run0_eq : (box27686_26_gram264_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9b7a887a38793ba83a983a341a490a9409740b3a9b398a98398735273a07390735371a34140313270a9409740a073907375a1a47143717031)) = box27686_26_gram266_run0 := by decide +kernel

private def box27686_26_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram266_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_26_gram266_run32 : Option (Grid 12) := box27686_26_gram266_run32Rows.map Grid.ofRows
private theorem box27686_26_gram266_run32_eq : (box27686_26_gram266_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_26_gram266_run32 := by decide +kernel

private theorem box27686_26_gram266_run : box27686_26_gram264_right.bind (run row27686Orientation.signs 33 0x52b6b573b273b753b3a9b7a887a38793ba83a983a341a490a9409740b3a9b398a98398735273a07390735371a34140313270a9409740a073907375a1a47143717031) = box27686_26_gram266_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b573b273b753b3a9b7a887a38793ba83a983a341a490a9409740b3a9b398a98398735273a07390735371a34140313270a9409740a073907375a1a47143717031 box27686_26_gram266_run0_eq (box27686_26_gram266_run32_eq)

def box27686_26_gram266 : Tree 12 := .close 33 0x52b6b573b273b753b3a9b7a887a38793ba83a983a341a490a9409740b3a9b398a98398735273a07390735371a34140313270a9409740a073907375a1a47143717031
private theorem box27686_26_gram266_checked : box27686_26_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram264_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram266_run (by decide +kernel)

def box27686_26_gram264 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-128886577165163) box27686_26_gram265 box27686_26_gram266
private theorem box27686_26_gram264_checked : box27686_26_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram263_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram264_run box27686_26_gram264_left_eq box27686_26_gram264_right_eq box27686_26_gram265_checked box27686_26_gram266_checked

private def box27686_26_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram263_right.bind (run row27686Orientation.signs 3 0x87a3a051a341))).map Grid.toRows)
private def box27686_26_gram267_run0 : Option (Grid 12) := box27686_26_gram267_run0Rows.map Grid.ofRows
private theorem box27686_26_gram267_run0_eq : (box27686_26_gram263_right.bind (run row27686Orientation.signs 3 0x87a3a051a341)) = box27686_26_gram267_run0 := by decide +kernel

private theorem box27686_26_gram267_run : box27686_26_gram263_right.bind (run row27686Orientation.signs 3 0x87a3a051a341) = box27686_26_gram267_run0 :=
  box27686_26_gram267_run0_eq

private def box27686_26_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram267_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram267_left : Option (Grid 12) := box27686_26_gram267_leftRows.map Grid.ofRows
private theorem box27686_26_gram267_left_eq : splitChild? row27686Orientation.signs box27686_26_gram267_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram267_left := by decide +kernel

private def box27686_26_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram267_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram267_right : Option (Grid 12) := box27686_26_gram267_rightRows.map Grid.ofRows
private theorem box27686_26_gram267_right_eq : splitChild? row27686Orientation.signs box27686_26_gram267_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram267_right := by decide +kernel

private def box27686_26_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram267_left.bind (run row27686Orientation.signs 32 0xb873b753875385b9b3a995b8b7a885a78793ba83a9839873b57395738573a9409740b3a9b398a37587a375a370a38793a983b7839873a07390735371a3414031a9409740a073907375a1a471437175317031))).map Grid.toRows)
private def box27686_26_gram268_run0 : Option (Grid 12) := box27686_26_gram268_run0Rows.map Grid.ofRows
private theorem box27686_26_gram268_run0_eq : (box27686_26_gram267_left.bind (run row27686Orientation.signs 32 0xb873b753875385b9b3a995b8b7a885a78793ba83a9839873b57395738573a9409740b3a9b398a37587a375a370a38793a983b7839873a07390735371a3414031a9409740a073907375a1a471437175317031)) = box27686_26_gram268_run0 := by decide +kernel

private def box27686_26_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram268_run0.bind (run row27686Orientation.signs 9 0xb873b753875385b9b3a995b8b7a885a78793))).map Grid.toRows)
private def box27686_26_gram268_run32 : Option (Grid 12) := box27686_26_gram268_run32Rows.map Grid.ofRows
private theorem box27686_26_gram268_run32_eq : (box27686_26_gram268_run0.bind (run row27686Orientation.signs 9 0xb873b753875385b9b3a995b8b7a885a78793)) = box27686_26_gram268_run32 := by decide +kernel

private theorem box27686_26_gram268_run : box27686_26_gram267_left.bind (run row27686Orientation.signs 41 0xb873b753875385b9b3a995b8b7a885a78793ba83a9839873b57395738573a9409740b3a9b398a37587a375a370a38793a983b7839873a07390735371a3414031a9409740a073907375a1a471437175317031) = box27686_26_gram268_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb873b753875385b9b3a995b8b7a885a78793ba83a9839873b57395738573a9409740b3a9b398a37587a375a370a38793a983b7839873a07390735371a3414031a9409740a073907375a1a471437175317031 box27686_26_gram268_run0_eq (box27686_26_gram268_run32_eq)

def box27686_26_gram268 : Tree 12 := .close 41 0xb873b753875385b9b3a995b8b7a885a78793ba83a9839873b57395738573a9409740b3a9b398a37587a375a370a38793a983b7839873a07390735371a3414031a9409740a073907375a1a471437175317031
private theorem box27686_26_gram268_checked : box27686_26_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram267_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram268_run (by decide +kernel)

private def box27686_26_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram267_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b3a9a9b8b7a8b573ba81b19875a38793b193b3988193b78398739173a9409740914087a39073a341a041403132709740a47143717031))).map Grid.toRows)
private def box27686_26_gram269_run0 : Option (Grid 12) := box27686_26_gram269_run0Rows.map Grid.ofRows
private theorem box27686_26_gram269_run0_eq : (box27686_26_gram267_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b3a9a9b8b7a8b573ba81b19875a38793b193b3988193b78398739173a9409740914087a39073a341a041403132709740a47143717031)) = box27686_26_gram269_run0 := by decide +kernel

private theorem box27686_26_gram269_run : box27686_26_gram267_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b3a9a9b8b7a8b573ba81b19875a38793b193b3988193b78398739173a9409740914087a39073a341a041403132709740a47143717031) = box27686_26_gram269_run0 :=
  box27686_26_gram269_run0_eq

def box27686_26_gram269 : Tree 12 := .close 32 0x52b6b573b2735273b753b3a9a9b8b7a8b573ba81b19875a38793b193b3988193b78398739173a9409740914087a39073a341a041403132709740a47143717031
private theorem box27686_26_gram269_checked : box27686_26_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram267_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram269_run (by decide +kernel)

def box27686_26_gram267 : Tree 12 := .split 3 0x87a3a051a341 1 7 (-128886577165163) box27686_26_gram268 box27686_26_gram269
private theorem box27686_26_gram267_checked : box27686_26_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram263_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram267_run box27686_26_gram267_left_eq box27686_26_gram267_right_eq box27686_26_gram268_checked box27686_26_gram269_checked

def box27686_26_gram263 : Tree 12 := .split 27 0x9840974084938471984084a78793984084a787938493984084a787938493907380739870974087a38073a341403187a3507343717031 1 10 (152183712950925) box27686_26_gram264 box27686_26_gram267
private theorem box27686_26_gram263_checked : box27686_26_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram253_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram263_run box27686_26_gram263_left_eq box27686_26_gram263_right_eq box27686_26_gram264_checked box27686_26_gram267_checked

def box27686_26_gram253 : Tree 12 := .split 3 0xa341a4719741 3 7 (8315320747142) box27686_26_gram254 box27686_26_gram263
private theorem box27686_26_gram253_checked : box27686_26_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram245_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram253_run box27686_26_gram253_left_eq box27686_26_gram253_right_eq box27686_26_gram254_checked box27686_26_gram263_checked

def box27686_26_gram245 : Tree 12 := .split 7 0xa05195414375507375a154a1a941 1 7 (-139544374338108) box27686_26_gram246 box27686_26_gram253
private theorem box27686_26_gram245_checked : box27686_26_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram225_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram245_run box27686_26_gram245_left_eq box27686_26_gram245_right_eq box27686_26_gram246_checked box27686_26_gram253_checked

def box27686_26_gram225 : Tree 12 := .split 1 0x9173 1 10 (140865401964689) box27686_26_gram226 box27686_26_gram245
theorem box27686_26_gram225_checked : box27686_26_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram169_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram225_run box27686_26_gram225_left_eq box27686_26_gram225_right_eq box27686_26_gram226_checked box27686_26_gram245_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

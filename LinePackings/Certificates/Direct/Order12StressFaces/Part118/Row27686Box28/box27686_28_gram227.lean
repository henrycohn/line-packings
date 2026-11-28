module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram169_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_28_gram227_run0 : Option (Grid 12) := box27686_28_gram227_run0Rows.map Grid.ofRows
private theorem box27686_28_gram227_run0_eq : (box27686_28_gram169_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_28_gram227_run0 := by decide +kernel

private theorem box27686_28_gram227_run : box27686_28_gram169_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_28_gram227_run0 :=
  box27686_28_gram227_run0_eq

private def box27686_28_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram227_run0 0 0 1 10 (141507325715165) false).map Grid.toRows)
private def box27686_28_gram227_left : Option (Grid 12) := box27686_28_gram227_leftRows.map Grid.ofRows
private theorem box27686_28_gram227_left_eq : splitChild? row27686Orientation.signs box27686_28_gram227_run0 0 0 1 10 (141507325715165) false = box27686_28_gram227_left := by decide +kernel

private def box27686_28_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram227_run0 0 0 1 10 (141507325715165) true).map Grid.toRows)
private def box27686_28_gram227_right : Option (Grid 12) := box27686_28_gram227_rightRows.map Grid.ofRows
private theorem box27686_28_gram227_right_eq : splitChild? row27686Orientation.signs box27686_28_gram227_run0 0 0 1 10 (141507325715165) true = box27686_28_gram227_right := by decide +kernel

private def box27686_28_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram227_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_28_gram228_run0 : Option (Grid 12) := box27686_28_gram228_run0Rows.map Grid.ofRows
private theorem box27686_28_gram228_run0_eq : (box27686_28_gram227_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_28_gram228_run0 := by decide +kernel

private theorem box27686_28_gram228_run : box27686_28_gram227_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_28_gram228_run0 :=
  box27686_28_gram228_run0_eq

private def box27686_28_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram228_run0 0 0 1 7 (-139528464493802) false).map Grid.toRows)
private def box27686_28_gram228_left : Option (Grid 12) := box27686_28_gram228_leftRows.map Grid.ofRows
private theorem box27686_28_gram228_left_eq : splitChild? row27686Orientation.signs box27686_28_gram228_run0 0 0 1 7 (-139528464493802) false = box27686_28_gram228_left := by decide +kernel

private def box27686_28_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram228_run0 0 0 1 7 (-139528464493802) true).map Grid.toRows)
private def box27686_28_gram228_right : Option (Grid 12) := box27686_28_gram228_rightRows.map Grid.ofRows
private theorem box27686_28_gram228_right_eq : splitChild? row27686Orientation.signs box27686_28_gram228_run0 0 0 1 7 (-139528464493802) true = box27686_28_gram228_right := by decide +kernel

private def box27686_28_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram228_left.bind (run row27686Orientation.signs 5 0xa051a3415073a4717031))).map Grid.toRows)
private def box27686_28_gram229_run0 : Option (Grid 12) := box27686_28_gram229_run0Rows.map Grid.ofRows
private theorem box27686_28_gram229_run0_eq : (box27686_28_gram228_left.bind (run row27686Orientation.signs 5 0xa051a3415073a4717031)) = box27686_28_gram229_run0 := by decide +kernel

private theorem box27686_28_gram229_run : box27686_28_gram228_left.bind (run row27686Orientation.signs 5 0xa051a3415073a4717031) = box27686_28_gram229_run0 :=
  box27686_28_gram229_run0_eq

private def box27686_28_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram229_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
private def box27686_28_gram229_left : Option (Grid 12) := box27686_28_gram229_leftRows.map Grid.ofRows
private theorem box27686_28_gram229_left_eq : splitChild? row27686Orientation.signs box27686_28_gram229_run0 0 0 3 7 (9193845359897) false = box27686_28_gram229_left := by decide +kernel

private def box27686_28_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram229_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
private def box27686_28_gram229_right : Option (Grid 12) := box27686_28_gram229_rightRows.map Grid.ofRows
private theorem box27686_28_gram229_right_eq : splitChild? row27686Orientation.signs box27686_28_gram229_run0 0 0 3 7 (9193845359897) true = box27686_28_gram229_right := by decide +kernel

private def box27686_28_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram229_left.bind (run row27686Orientation.signs 7 0x907380739740403187a343717031))).map Grid.toRows)
private def box27686_28_gram230_run0 : Option (Grid 12) := box27686_28_gram230_run0Rows.map Grid.ofRows
private theorem box27686_28_gram230_run0_eq : (box27686_28_gram229_left.bind (run row27686Orientation.signs 7 0x907380739740403187a343717031)) = box27686_28_gram230_run0 := by decide +kernel

private theorem box27686_28_gram230_run : box27686_28_gram229_left.bind (run row27686Orientation.signs 7 0x907380739740403187a343717031) = box27686_28_gram230_run0 :=
  box27686_28_gram230_run0_eq

private def box27686_28_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram230_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram230_left : Option (Grid 12) := box27686_28_gram230_leftRows.map Grid.ofRows
private theorem box27686_28_gram230_left_eq : splitChild? row27686Orientation.signs box27686_28_gram230_run0 0 0 1 10 (130234429369519) false = box27686_28_gram230_left := by decide +kernel

private def box27686_28_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram230_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram230_right : Option (Grid 12) := box27686_28_gram230_rightRows.map Grid.ofRows
private theorem box27686_28_gram230_right_eq : splitChild? row27686Orientation.signs box27686_28_gram230_run0 0 0 1 10 (130234429369519) true = box27686_28_gram230_right := by decide +kernel

private def box27686_28_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram230_left.bind (run row27686Orientation.signs 12 0xa094a983a341a49098708793a983a073a471a051a3419870))).map Grid.toRows)
private def box27686_28_gram231_run0 : Option (Grid 12) := box27686_28_gram231_run0Rows.map Grid.ofRows
private theorem box27686_28_gram231_run0_eq : (box27686_28_gram230_left.bind (run row27686Orientation.signs 12 0xa094a983a341a49098708793a983a073a471a051a3419870)) = box27686_28_gram231_run0 := by decide +kernel

private theorem box27686_28_gram231_run : box27686_28_gram230_left.bind (run row27686Orientation.signs 12 0xa094a983a341a49098708793a983a073a471a051a3419870) = box27686_28_gram231_run0 :=
  box27686_28_gram231_run0_eq

def box27686_28_gram231 : Tree 12 := .close 12 0xa094a983a341a49098708793a983a073a471a051a3419870
private theorem box27686_28_gram231_checked : box27686_28_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram231_run (by decide +kernel)

private def box27686_28_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram230_right.bind (run row27686Orientation.signs 4 0x8793987087a3a341))).map Grid.toRows)
private def box27686_28_gram232_run0 : Option (Grid 12) := box27686_28_gram232_run0Rows.map Grid.ofRows
private theorem box27686_28_gram232_run0_eq : (box27686_28_gram230_right.bind (run row27686Orientation.signs 4 0x8793987087a3a341)) = box27686_28_gram232_run0 := by decide +kernel

private theorem box27686_28_gram232_run : box27686_28_gram230_right.bind (run row27686Orientation.signs 4 0x8793987087a3a341) = box27686_28_gram232_run0 :=
  box27686_28_gram232_run0_eq

private def box27686_28_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram232_run0 0 0 1 7 (-149811930228766) false).map Grid.toRows)
private def box27686_28_gram232_left : Option (Grid 12) := box27686_28_gram232_leftRows.map Grid.ofRows
private theorem box27686_28_gram232_left_eq : splitChild? row27686Orientation.signs box27686_28_gram232_run0 0 0 1 7 (-149811930228766) false = box27686_28_gram232_left := by decide +kernel

private def box27686_28_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram232_run0 0 0 1 7 (-149811930228766) true).map Grid.toRows)
private def box27686_28_gram232_right : Option (Grid 12) := box27686_28_gram232_rightRows.map Grid.ofRows
private theorem box27686_28_gram232_right_eq : splitChild? row27686Orientation.signs box27686_28_gram232_run0 0 0 1 7 (-149811930228766) true = box27686_28_gram232_right := by decide +kernel

private def box27686_28_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram232_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531))).map Grid.toRows)
private def box27686_28_gram233_run0 : Option (Grid 12) := box27686_28_gram233_run0Rows.map Grid.ofRows
private theorem box27686_28_gram233_run0_eq : (box27686_28_gram232_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531)) = box27686_28_gram233_run0 := by decide +kernel

private theorem box27686_28_gram233_run : box27686_28_gram232_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531) = box27686_28_gram233_run0 :=
  box27686_28_gram233_run0_eq

def box27686_28_gram233 : Tree 12 := .close 4 0x73a8a37575a17531
private theorem box27686_28_gram233_checked : box27686_28_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram232_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram233_run (by decide +kernel)

private def box27686_28_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram232_right.bind (run row27686Orientation.signs 11 0xa983a341a490a940a983a0739073a471a37143717031))).map Grid.toRows)
private def box27686_28_gram234_run0 : Option (Grid 12) := box27686_28_gram234_run0Rows.map Grid.ofRows
private theorem box27686_28_gram234_run0_eq : (box27686_28_gram232_right.bind (run row27686Orientation.signs 11 0xa983a341a490a940a983a0739073a471a37143717031)) = box27686_28_gram234_run0 := by decide +kernel

private theorem box27686_28_gram234_run : box27686_28_gram232_right.bind (run row27686Orientation.signs 11 0xa983a341a490a940a983a0739073a471a37143717031) = box27686_28_gram234_run0 :=
  box27686_28_gram234_run0_eq

def box27686_28_gram234 : Tree 12 := .close 11 0xa983a341a490a940a983a0739073a471a37143717031
private theorem box27686_28_gram234_checked : box27686_28_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram232_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram234_run (by decide +kernel)

def box27686_28_gram232 : Tree 12 := .split 4 0x8793987087a3a341 1 7 (-149811930228766) box27686_28_gram233 box27686_28_gram234
private theorem box27686_28_gram232_checked : box27686_28_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram230_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram232_run box27686_28_gram232_left_eq box27686_28_gram232_right_eq box27686_28_gram233_checked box27686_28_gram234_checked

def box27686_28_gram230 : Tree 12 := .split 7 0x907380739740403187a343717031 1 10 (130234429369519) box27686_28_gram231 box27686_28_gram232
private theorem box27686_28_gram230_checked : box27686_28_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram229_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram230_run box27686_28_gram230_left_eq box27686_28_gram230_right_eq box27686_28_gram231_checked box27686_28_gram232_checked

private def box27686_28_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram229_right.bind (run row27686Orientation.signs 16 0x73a8a37073a887939870974087a390738073a3414031a370974087a343717031))).map Grid.toRows)
private def box27686_28_gram235_run0 : Option (Grid 12) := box27686_28_gram235_run0Rows.map Grid.ofRows
private theorem box27686_28_gram235_run0_eq : (box27686_28_gram229_right.bind (run row27686Orientation.signs 16 0x73a8a37073a887939870974087a390738073a3414031a370974087a343717031)) = box27686_28_gram235_run0 := by decide +kernel

private theorem box27686_28_gram235_run : box27686_28_gram229_right.bind (run row27686Orientation.signs 16 0x73a8a37073a887939870974087a390738073a3414031a370974087a343717031) = box27686_28_gram235_run0 :=
  box27686_28_gram235_run0_eq

def box27686_28_gram235 : Tree 12 := .close 16 0x73a8a37073a887939870974087a390738073a3414031a370974087a343717031
private theorem box27686_28_gram235_checked : box27686_28_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram229_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram235_run (by decide +kernel)

def box27686_28_gram229 : Tree 12 := .split 5 0xa051a3415073a4717031 3 7 (9193845359897) box27686_28_gram230 box27686_28_gram235
private theorem box27686_28_gram229_checked : box27686_28_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram228_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram229_run box27686_28_gram229_left_eq box27686_28_gram229_right_eq box27686_28_gram230_checked box27686_28_gram235_checked

private def box27686_28_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram228_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_28_gram236_run0 : Option (Grid 12) := box27686_28_gram236_run0Rows.map Grid.ofRows
private theorem box27686_28_gram236_run0_eq : (box27686_28_gram228_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_28_gram236_run0 := by decide +kernel

private theorem box27686_28_gram236_run : box27686_28_gram228_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_28_gram236_run0 :=
  box27686_28_gram236_run0_eq

private def box27686_28_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram236_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
private def box27686_28_gram236_left : Option (Grid 12) := box27686_28_gram236_leftRows.map Grid.ofRows
private theorem box27686_28_gram236_left_eq : splitChild? row27686Orientation.signs box27686_28_gram236_run0 0 0 3 7 (9193845359897) false = box27686_28_gram236_left := by decide +kernel

private def box27686_28_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram236_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
private def box27686_28_gram236_right : Option (Grid 12) := box27686_28_gram236_rightRows.map Grid.ofRows
private theorem box27686_28_gram236_right_eq : splitChild? row27686Orientation.signs box27686_28_gram236_run0 0 0 3 7 (9193845359897) true = box27686_28_gram236_right := by decide +kernel

private def box27686_28_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram236_left.bind (run row27686Orientation.signs 9 0x974090739740907340319740507343717031))).map Grid.toRows)
private def box27686_28_gram237_run0 : Option (Grid 12) := box27686_28_gram237_run0Rows.map Grid.ofRows
private theorem box27686_28_gram237_run0_eq : (box27686_28_gram236_left.bind (run row27686Orientation.signs 9 0x974090739740907340319740507343717031)) = box27686_28_gram237_run0 := by decide +kernel

private theorem box27686_28_gram237_run : box27686_28_gram236_left.bind (run row27686Orientation.signs 9 0x974090739740907340319740507343717031) = box27686_28_gram237_run0 :=
  box27686_28_gram237_run0_eq

private def box27686_28_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram237_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram237_left : Option (Grid 12) := box27686_28_gram237_leftRows.map Grid.ofRows
private theorem box27686_28_gram237_left_eq : splitChild? row27686Orientation.signs box27686_28_gram237_run0 0 0 1 10 (130234429369519) false = box27686_28_gram237_left := by decide +kernel

private def box27686_28_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram237_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram237_right : Option (Grid 12) := box27686_28_gram237_rightRows.map Grid.ofRows
private theorem box27686_28_gram237_right_eq : splitChild? row27686Orientation.signs box27686_28_gram237_run0 0 0 1 10 (130234429369519) true = box27686_28_gram237_right := by decide +kernel

private def box27686_28_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram237_left.bind (run row27686Orientation.signs 32 0xa083a073a341a490a370431040a970a880a790a4a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a387a387938493a983a0739073a341a490984097a38493a983a07380738471a341a490984084a787938493a9838073984084a7879384938073984084a78793849380739870879380739870a94087a3a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_28_gram238_run0 : Option (Grid 12) := box27686_28_gram238_run0Rows.map Grid.ofRows
private theorem box27686_28_gram238_run0_eq : (box27686_28_gram237_left.bind (run row27686Orientation.signs 32 0xa083a073a341a490a370431040a970a880a790a4a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a387a387938493a983a0739073a341a490984097a38493a983a07380738471a341a490984084a787938493a9838073984084a7879384938073984084a78793849380739870879380739870a94087a3a0738073a34187a3a471a051a341)) = box27686_28_gram238_run0 := by decide +kernel

private def box27686_28_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram238_run0.bind (run row27686Orientation.signs 32 0xa083a073a341a490a370431040a970a880a790a4a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a387a387938493a983a0739073a341a490984097a38493a983a0738073))).map Grid.toRows)
private def box27686_28_gram238_run32 : Option (Grid 12) := box27686_28_gram238_run32Rows.map Grid.ofRows
private theorem box27686_28_gram238_run32_eq : (box27686_28_gram238_run0.bind (run row27686Orientation.signs 32 0xa083a073a341a490a370431040a970a880a790a4a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a387a387938493a983a0739073a341a490984097a38493a983a0738073)) = box27686_28_gram238_run32 := by decide +kernel

private def box27686_28_gram238_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram238_run32.bind (run row27686Orientation.signs 11 0xa083a073a341a490a370431040a970a880a790a4a094))).map Grid.toRows)
private def box27686_28_gram238_run64 : Option (Grid 12) := box27686_28_gram238_run64Rows.map Grid.ofRows
private theorem box27686_28_gram238_run64_eq : (box27686_28_gram238_run32.bind (run row27686Orientation.signs 11 0xa083a073a341a490a370431040a970a880a790a4a094)) = box27686_28_gram238_run64 := by decide +kernel

private theorem box27686_28_gram238_run : box27686_28_gram237_left.bind (run row27686Orientation.signs 75 0xa083a073a341a490a370431040a970a880a790a4a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a387a387938493a983a0739073a341a490984097a38493a983a07380738471a341a490984084a787938493a9838073984084a7879384938073984084a78793849380739870879380739870a94087a3a0738073a34187a3a471a051a341) = box27686_28_gram238_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xa083a073a341a490a370431040a970a880a790a4a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a387a387938493a983a0739073a341a490984097a38493a983a07380738471a341a490984084a787938493a9838073984084a7879384938073984084a78793849380739870879380739870a94087a3a0738073a34187a3a471a051a341 box27686_28_gram238_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xa083a073a341a490a370431040a970a880a790a4a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a387a387938493a983a0739073a341a490984097a38493a983a0738073 box27686_28_gram238_run32_eq (box27686_28_gram238_run64_eq))

def box27686_28_gram238 : Tree 12 := .close 75 0xa083a073a341a490a370431040a970a880a790a4a0948793a983a07390738073a341a49097a387a3a9839873a0739073a341a490984084a797a387a387938493a983a0739073a341a490984097a38493a983a07380738471a341a490984084a787938493a9838073984084a7879384938073984084a78793849380739870879380739870a94087a3a0738073a34187a3a471a051a341
private theorem box27686_28_gram238_checked : box27686_28_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram237_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram238_run (by decide +kernel)

private def box27686_28_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram237_right.bind (run row27686Orientation.signs 3 0x87a3a051a341))).map Grid.toRows)
private def box27686_28_gram239_run0 : Option (Grid 12) := box27686_28_gram239_run0Rows.map Grid.ofRows
private theorem box27686_28_gram239_run0_eq : (box27686_28_gram237_right.bind (run row27686Orientation.signs 3 0x87a3a051a341)) = box27686_28_gram239_run0 := by decide +kernel

private theorem box27686_28_gram239_run : box27686_28_gram237_right.bind (run row27686Orientation.signs 3 0x87a3a051a341) = box27686_28_gram239_run0 :=
  box27686_28_gram239_run0_eq

private def box27686_28_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram239_run0 0 0 1 7 (-129244998758839) false).map Grid.toRows)
private def box27686_28_gram239_left : Option (Grid 12) := box27686_28_gram239_leftRows.map Grid.ofRows
private theorem box27686_28_gram239_left_eq : splitChild? row27686Orientation.signs box27686_28_gram239_run0 0 0 1 7 (-129244998758839) false = box27686_28_gram239_left := by decide +kernel

private def box27686_28_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram239_run0 0 0 1 7 (-129244998758839) true).map Grid.toRows)
private def box27686_28_gram239_right : Option (Grid 12) := box27686_28_gram239_rightRows.map Grid.ofRows
private theorem box27686_28_gram239_right_eq : splitChild? row27686Orientation.signs box27686_28_gram239_run0 0 0 1 7 (-129244998758839) true = box27686_28_gram239_right := by decide +kernel

private def box27686_28_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram239_left.bind (run row27686Orientation.signs 11 0xa094a9839073a341a041403198708073a47143717031))).map Grid.toRows)
private def box27686_28_gram240_run0 : Option (Grid 12) := box27686_28_gram240_run0Rows.map Grid.ofRows
private theorem box27686_28_gram240_run0_eq : (box27686_28_gram239_left.bind (run row27686Orientation.signs 11 0xa094a9839073a341a041403198708073a47143717031)) = box27686_28_gram240_run0 := by decide +kernel

private theorem box27686_28_gram240_run : box27686_28_gram239_left.bind (run row27686Orientation.signs 11 0xa094a9839073a341a041403198708073a47143717031) = box27686_28_gram240_run0 :=
  box27686_28_gram240_run0_eq

def box27686_28_gram240 : Tree 12 := .close 11 0xa094a9839073a341a041403198708073a47143717031
private theorem box27686_28_gram240_checked : box27686_28_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram239_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram240_run (by decide +kernel)

private def box27686_28_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram239_right.bind (run row27686Orientation.signs 23 0xa094a0848493a98398738073a341a4909740981087a380a3a983a341a04140319810907380739143a47143717031))).map Grid.toRows)
private def box27686_28_gram241_run0 : Option (Grid 12) := box27686_28_gram241_run0Rows.map Grid.ofRows
private theorem box27686_28_gram241_run0_eq : (box27686_28_gram239_right.bind (run row27686Orientation.signs 23 0xa094a0848493a98398738073a341a4909740981087a380a3a983a341a04140319810907380739143a47143717031)) = box27686_28_gram241_run0 := by decide +kernel

private theorem box27686_28_gram241_run : box27686_28_gram239_right.bind (run row27686Orientation.signs 23 0xa094a0848493a98398738073a341a4909740981087a380a3a983a341a04140319810907380739143a47143717031) = box27686_28_gram241_run0 :=
  box27686_28_gram241_run0_eq

def box27686_28_gram241 : Tree 12 := .close 23 0xa094a0848493a98398738073a341a4909740981087a380a3a983a341a04140319810907380739143a47143717031
private theorem box27686_28_gram241_checked : box27686_28_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram239_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram241_run (by decide +kernel)

def box27686_28_gram239 : Tree 12 := .split 3 0x87a3a051a341 1 7 (-129244998758839) box27686_28_gram240 box27686_28_gram241
private theorem box27686_28_gram239_checked : box27686_28_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram237_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram239_run box27686_28_gram239_left_eq box27686_28_gram239_right_eq box27686_28_gram240_checked box27686_28_gram241_checked

def box27686_28_gram237 : Tree 12 := .split 9 0x974090739740907340319740507343717031 1 10 (130234429369519) box27686_28_gram238 box27686_28_gram239
private theorem box27686_28_gram237_checked : box27686_28_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram236_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram237_run box27686_28_gram237_left_eq box27686_28_gram237_right_eq box27686_28_gram238_checked box27686_28_gram239_checked

private def box27686_28_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram236_right.bind (run row27686Orientation.signs 16 0x879384939870879390739870974090738073974087a3a3414031507343717031))).map Grid.toRows)
private def box27686_28_gram242_run0 : Option (Grid 12) := box27686_28_gram242_run0Rows.map Grid.ofRows
private theorem box27686_28_gram242_run0_eq : (box27686_28_gram236_right.bind (run row27686Orientation.signs 16 0x879384939870879390739870974090738073974087a3a3414031507343717031)) = box27686_28_gram242_run0 := by decide +kernel

private theorem box27686_28_gram242_run : box27686_28_gram236_right.bind (run row27686Orientation.signs 16 0x879384939870879390739870974090738073974087a3a3414031507343717031) = box27686_28_gram242_run0 :=
  box27686_28_gram242_run0_eq

private def box27686_28_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram242_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram242_left : Option (Grid 12) := box27686_28_gram242_leftRows.map Grid.ofRows
private theorem box27686_28_gram242_left_eq : splitChild? row27686Orientation.signs box27686_28_gram242_run0 0 0 1 10 (130234429369519) false = box27686_28_gram242_left := by decide +kernel

private def box27686_28_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram242_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram242_right : Option (Grid 12) := box27686_28_gram242_rightRows.map Grid.ofRows
private theorem box27686_28_gram242_right_eq : splitChild? row27686Orientation.signs box27686_28_gram242_run0 0 0 1 10 (130234429369519) true = box27686_28_gram242_right := by decide +kernel

private def box27686_28_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram242_left.bind (run row27686Orientation.signs 11 0xa094a9839873a341987087a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_28_gram243_run0 : Option (Grid 12) := box27686_28_gram243_run0Rows.map Grid.ofRows
private theorem box27686_28_gram243_run0_eq : (box27686_28_gram242_left.bind (run row27686Orientation.signs 11 0xa094a9839873a341987087a380a3a073a471a051a341)) = box27686_28_gram243_run0 := by decide +kernel

private theorem box27686_28_gram243_run : box27686_28_gram242_left.bind (run row27686Orientation.signs 11 0xa094a9839873a341987087a380a3a073a471a051a341) = box27686_28_gram243_run0 :=
  box27686_28_gram243_run0_eq

def box27686_28_gram243 : Tree 12 := .close 11 0xa094a9839873a341987087a380a3a073a471a051a341
private theorem box27686_28_gram243_checked : box27686_28_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram242_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram243_run (by decide +kernel)

private def box27686_28_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram242_right.bind (run row27686Orientation.signs 32 0x9174917397a191a4917497a3a9839173a341a490a94097a3a9839873a0739073a341a49097a3a983a073a34198a0a490a9838073a940984084a787a387938493a0738073a341984084a787a3a471a051a341))).map Grid.toRows)
private def box27686_28_gram244_run0 : Option (Grid 12) := box27686_28_gram244_run0Rows.map Grid.ofRows
private theorem box27686_28_gram244_run0_eq : (box27686_28_gram242_right.bind (run row27686Orientation.signs 32 0x9174917397a191a4917497a3a9839173a341a490a94097a3a9839873a0739073a341a49097a3a983a073a34198a0a490a9838073a940984084a787a387938493a0738073a341984084a787a3a471a051a341)) = box27686_28_gram244_run0 := by decide +kernel

private def box27686_28_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram244_run0.bind (run row27686Orientation.signs 9 0x9174917397a191a4917497a3a9839173a341))).map Grid.toRows)
private def box27686_28_gram244_run32 : Option (Grid 12) := box27686_28_gram244_run32Rows.map Grid.ofRows
private theorem box27686_28_gram244_run32_eq : (box27686_28_gram244_run0.bind (run row27686Orientation.signs 9 0x9174917397a191a4917497a3a9839173a341)) = box27686_28_gram244_run32 := by decide +kernel

private theorem box27686_28_gram244_run : box27686_28_gram242_right.bind (run row27686Orientation.signs 41 0x9174917397a191a4917497a3a9839173a341a490a94097a3a9839873a0739073a341a49097a3a983a073a34198a0a490a9838073a940984084a787a387938493a0738073a341984084a787a3a471a051a341) = box27686_28_gram244_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x9174917397a191a4917497a3a9839173a341a490a94097a3a9839873a0739073a341a49097a3a983a073a34198a0a490a9838073a940984084a787a387938493a0738073a341984084a787a3a471a051a341 box27686_28_gram244_run0_eq (box27686_28_gram244_run32_eq)

def box27686_28_gram244 : Tree 12 := .close 41 0x9174917397a191a4917497a3a9839173a341a490a94097a3a9839873a0739073a341a49097a3a983a073a34198a0a490a9838073a940984084a787a387938493a0738073a341984084a787a3a471a051a341
private theorem box27686_28_gram244_checked : box27686_28_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram242_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram244_run (by decide +kernel)

def box27686_28_gram242 : Tree 12 := .split 16 0x879384939870879390739870974090738073974087a3a3414031507343717031 1 10 (130234429369519) box27686_28_gram243 box27686_28_gram244
private theorem box27686_28_gram242_checked : box27686_28_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram236_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram242_run box27686_28_gram242_left_eq box27686_28_gram242_right_eq box27686_28_gram243_checked box27686_28_gram244_checked

def box27686_28_gram236 : Tree 12 := .split 2 0xa4719741 3 7 (9193845359897) box27686_28_gram237 box27686_28_gram242
private theorem box27686_28_gram236_checked : box27686_28_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram228_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram236_run box27686_28_gram236_left_eq box27686_28_gram236_right_eq box27686_28_gram237_checked box27686_28_gram242_checked

def box27686_28_gram228 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139528464493802) box27686_28_gram229 box27686_28_gram236
private theorem box27686_28_gram228_checked : box27686_28_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram227_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram228_run box27686_28_gram228_left_eq box27686_28_gram228_right_eq box27686_28_gram229_checked box27686_28_gram236_checked

private def box27686_28_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram227_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_28_gram245_run0 : Option (Grid 12) := box27686_28_gram245_run0Rows.map Grid.ofRows
private theorem box27686_28_gram245_run0_eq : (box27686_28_gram227_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_28_gram245_run0 := by decide +kernel

private theorem box27686_28_gram245_run : box27686_28_gram227_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_28_gram245_run0 :=
  box27686_28_gram245_run0_eq

private def box27686_28_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram245_run0 0 0 1 7 (-139528464493802) false).map Grid.toRows)
private def box27686_28_gram245_left : Option (Grid 12) := box27686_28_gram245_leftRows.map Grid.ofRows
private theorem box27686_28_gram245_left_eq : splitChild? row27686Orientation.signs box27686_28_gram245_run0 0 0 1 7 (-139528464493802) false = box27686_28_gram245_left := by decide +kernel

private def box27686_28_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram245_run0 0 0 1 7 (-139528464493802) true).map Grid.toRows)
private def box27686_28_gram245_right : Option (Grid 12) := box27686_28_gram245_rightRows.map Grid.ofRows
private theorem box27686_28_gram245_right_eq : splitChild? row27686Orientation.signs box27686_28_gram245_run0 0 0 1 7 (-139528464493802) true = box27686_28_gram245_right := by decide +kernel

private def box27686_28_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram245_left.bind (run row27686Orientation.signs 11 0x2130321087a3a3414031213075a1a471437132717531))).map Grid.toRows)
private def box27686_28_gram246_run0 : Option (Grid 12) := box27686_28_gram246_run0Rows.map Grid.ofRows
private theorem box27686_28_gram246_run0_eq : (box27686_28_gram245_left.bind (run row27686Orientation.signs 11 0x2130321087a3a3414031213075a1a471437132717531)) = box27686_28_gram246_run0 := by decide +kernel

private theorem box27686_28_gram246_run : box27686_28_gram245_left.bind (run row27686Orientation.signs 11 0x2130321087a3a3414031213075a1a471437132717531) = box27686_28_gram246_run0 :=
  box27686_28_gram246_run0_eq

private def box27686_28_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram246_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
private def box27686_28_gram246_left : Option (Grid 12) := box27686_28_gram246_leftRows.map Grid.ofRows
private theorem box27686_28_gram246_left_eq : splitChild? row27686Orientation.signs box27686_28_gram246_run0 0 0 3 7 (9193845359897) false = box27686_28_gram246_left := by decide +kernel

private def box27686_28_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram246_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
private def box27686_28_gram246_right : Option (Grid 12) := box27686_28_gram246_rightRows.map Grid.ofRows
private theorem box27686_28_gram246_right_eq : splitChild? row27686Orientation.signs box27686_28_gram246_run0 0 0 3 7 (9193845359897) true = box27686_28_gram246_right := by decide +kernel

private def box27686_28_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram246_left.bind (run row27686Orientation.signs 26 0x95b6b573b78396736320b39887939873607376536321a94097406320879390739870974087a39173a07380735073537170316021))).map Grid.toRows)
private def box27686_28_gram247_run0 : Option (Grid 12) := box27686_28_gram247_run0Rows.map Grid.ofRows
private theorem box27686_28_gram247_run0_eq : (box27686_28_gram246_left.bind (run row27686Orientation.signs 26 0x95b6b573b78396736320b39887939873607376536321a94097406320879390739870974087a39173a07380735073537170316021)) = box27686_28_gram247_run0 := by decide +kernel

private theorem box27686_28_gram247_run : box27686_28_gram246_left.bind (run row27686Orientation.signs 26 0x95b6b573b78396736320b39887939873607376536321a94097406320879390739870974087a39173a07380735073537170316021) = box27686_28_gram247_run0 :=
  box27686_28_gram247_run0_eq

private def box27686_28_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram247_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram247_left : Option (Grid 12) := box27686_28_gram247_leftRows.map Grid.ofRows
private theorem box27686_28_gram247_left_eq : splitChild? row27686Orientation.signs box27686_28_gram247_run0 0 0 1 10 (152780222060810) false = box27686_28_gram247_left := by decide +kernel

private def box27686_28_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram247_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram247_right : Option (Grid 12) := box27686_28_gram247_rightRows.map Grid.ofRows
private theorem box27686_28_gram247_right_eq : splitChild? row27686Orientation.signs box27686_28_gram247_run0 0 0 1 10 (152780222060810) true = box27686_28_gram247_right := by decide +kernel

private def box27686_28_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram247_left.bind (run row27686Orientation.signs 11 0xb398987397404031437587a3a34175a154a1a471a051))).map Grid.toRows)
private def box27686_28_gram248_run0 : Option (Grid 12) := box27686_28_gram248_run0Rows.map Grid.ofRows
private theorem box27686_28_gram248_run0_eq : (box27686_28_gram247_left.bind (run row27686Orientation.signs 11 0xb398987397404031437587a3a34175a154a1a471a051)) = box27686_28_gram248_run0 := by decide +kernel

private theorem box27686_28_gram248_run : box27686_28_gram247_left.bind (run row27686Orientation.signs 11 0xb398987397404031437587a3a34175a154a1a471a051) = box27686_28_gram248_run0 :=
  box27686_28_gram248_run0_eq

private def box27686_28_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram248_run0 0 0 1 7 (-149811930228766) false).map Grid.toRows)
private def box27686_28_gram248_left : Option (Grid 12) := box27686_28_gram248_leftRows.map Grid.ofRows
private theorem box27686_28_gram248_left_eq : splitChild? row27686Orientation.signs box27686_28_gram248_run0 0 0 1 7 (-149811930228766) false = box27686_28_gram248_left := by decide +kernel

private def box27686_28_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram248_run0 0 0 1 7 (-149811930228766) true).map Grid.toRows)
private def box27686_28_gram248_right : Option (Grid 12) := box27686_28_gram248_rightRows.map Grid.ofRows
private theorem box27686_28_gram248_right_eq : splitChild? row27686Orientation.signs box27686_28_gram248_run0 0 0 1 7 (-149811930228766) true = box27686_28_gram248_right := by decide +kernel

private def box27686_28_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram248_left.bind (run row27686Orientation.signs 3 0x73a8a3757531))).map Grid.toRows)
private def box27686_28_gram249_run0 : Option (Grid 12) := box27686_28_gram249_run0Rows.map Grid.ofRows
private theorem box27686_28_gram249_run0_eq : (box27686_28_gram248_left.bind (run row27686Orientation.signs 3 0x73a8a3757531)) = box27686_28_gram249_run0 := by decide +kernel

private theorem box27686_28_gram249_run : box27686_28_gram248_left.bind (run row27686Orientation.signs 3 0x73a8a3757531) = box27686_28_gram249_run0 :=
  box27686_28_gram249_run0_eq

def box27686_28_gram249 : Tree 12 := .close 3 0x73a8a3757531
private theorem box27686_28_gram249_checked : box27686_28_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram248_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram249_run (by decide +kernel)

private def box27686_28_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram248_right.bind (run row27686Orientation.signs 19 0x40a9a9b89873a0739073ba81a3414031a9409740b19887a3b19381939173a471a37143717031))).map Grid.toRows)
private def box27686_28_gram250_run0 : Option (Grid 12) := box27686_28_gram250_run0Rows.map Grid.ofRows
private theorem box27686_28_gram250_run0_eq : (box27686_28_gram248_right.bind (run row27686Orientation.signs 19 0x40a9a9b89873a0739073ba81a3414031a9409740b19887a3b19381939173a471a37143717031)) = box27686_28_gram250_run0 := by decide +kernel

private theorem box27686_28_gram250_run : box27686_28_gram248_right.bind (run row27686Orientation.signs 19 0x40a9a9b89873a0739073ba81a3414031a9409740b19887a3b19381939173a471a37143717031) = box27686_28_gram250_run0 :=
  box27686_28_gram250_run0_eq

def box27686_28_gram250 : Tree 12 := .close 19 0x40a9a9b89873a0739073ba81a3414031a9409740b19887a3b19381939173a471a37143717031
private theorem box27686_28_gram250_checked : box27686_28_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram248_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram250_run (by decide +kernel)

def box27686_28_gram248 : Tree 12 := .split 11 0xb398987397404031437587a3a34175a154a1a471a051 1 7 (-149811930228766) box27686_28_gram249 box27686_28_gram250
private theorem box27686_28_gram248_checked : box27686_28_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram247_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram248_run box27686_28_gram248_left_eq box27686_28_gram248_right_eq box27686_28_gram249_checked box27686_28_gram250_checked

private def box27686_28_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram247_right.bind (run row27686Orientation.signs 28 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b19381939873a341a940974091a587a39573a07375a140a1a471a351a051))).map Grid.toRows)
private def box27686_28_gram251_run0 : Option (Grid 12) := box27686_28_gram251_run0Rows.map Grid.ofRows
private theorem box27686_28_gram251_run0_eq : (box27686_28_gram247_right.bind (run row27686Orientation.signs 28 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b19381939873a341a940974091a587a39573a07375a140a1a471a351a051)) = box27686_28_gram251_run0 := by decide +kernel

private theorem box27686_28_gram251_run : box27686_28_gram247_right.bind (run row27686Orientation.signs 28 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b19381939873a341a940974091a587a39573a07375a140a1a471a351a051) = box27686_28_gram251_run0 :=
  box27686_28_gram251_run0_eq

def box27686_28_gram251 : Tree 12 := .close 28 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b19381939873a341a940974091a587a39573a07375a140a1a471a351a051
private theorem box27686_28_gram251_checked : box27686_28_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram247_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram251_run (by decide +kernel)

def box27686_28_gram247 : Tree 12 := .split 26 0x95b6b573b78396736320b39887939873607376536321a94097406320879390739870974087a39173a07380735073537170316021 1 10 (152780222060810) box27686_28_gram248 box27686_28_gram251
private theorem box27686_28_gram247_checked : box27686_28_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram246_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram247_run box27686_28_gram247_left_eq box27686_28_gram247_right_eq box27686_28_gram248_checked box27686_28_gram251_checked

private def box27686_28_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram246_right.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_28_gram252_run0 : Option (Grid 12) := box27686_28_gram252_run0Rows.map Grid.ofRows
private theorem box27686_28_gram252_run0_eq : (box27686_28_gram246_right.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_28_gram252_run0 := by decide +kernel

private theorem box27686_28_gram252_run : box27686_28_gram246_right.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_28_gram252_run0 :=
  box27686_28_gram252_run0_eq

def box27686_28_gram252 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_28_gram252_checked : box27686_28_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram246_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram252_run (by decide +kernel)

def box27686_28_gram246 : Tree 12 := .split 11 0x2130321087a3a3414031213075a1a471437132717531 3 7 (9193845359897) box27686_28_gram247 box27686_28_gram252
private theorem box27686_28_gram246_checked : box27686_28_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram245_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram246_run box27686_28_gram246_left_eq box27686_28_gram246_right_eq box27686_28_gram247_checked box27686_28_gram252_checked

private def box27686_28_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram245_right.bind (run row27686Orientation.signs 4 0x9541a341a4719741))).map Grid.toRows)
private def box27686_28_gram253_run0 : Option (Grid 12) := box27686_28_gram253_run0Rows.map Grid.ofRows
private theorem box27686_28_gram253_run0_eq : (box27686_28_gram245_right.bind (run row27686Orientation.signs 4 0x9541a341a4719741)) = box27686_28_gram253_run0 := by decide +kernel

private theorem box27686_28_gram253_run : box27686_28_gram245_right.bind (run row27686Orientation.signs 4 0x9541a341a4719741) = box27686_28_gram253_run0 :=
  box27686_28_gram253_run0_eq

private def box27686_28_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram253_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
private def box27686_28_gram253_left : Option (Grid 12) := box27686_28_gram253_leftRows.map Grid.ofRows
private theorem box27686_28_gram253_left_eq : splitChild? row27686Orientation.signs box27686_28_gram253_run0 0 0 3 7 (9193845359897) false = box27686_28_gram253_left := by decide +kernel

private def box27686_28_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram253_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
private def box27686_28_gram253_right : Option (Grid 12) := box27686_28_gram253_rightRows.map Grid.ofRows
private theorem box27686_28_gram253_right_eq : splitChild? row27686Orientation.signs box27686_28_gram253_run0 0 0 3 7 (9193845359897) true = box27686_28_gram253_right := by decide +kernel

private def box27686_28_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram253_left.bind (run row27686Orientation.signs 10 0x90738073974090734031974087a3507343717031))).map Grid.toRows)
private def box27686_28_gram254_run0 : Option (Grid 12) := box27686_28_gram254_run0Rows.map Grid.ofRows
private theorem box27686_28_gram254_run0_eq : (box27686_28_gram253_left.bind (run row27686Orientation.signs 10 0x90738073974090734031974087a3507343717031)) = box27686_28_gram254_run0 := by decide +kernel

private theorem box27686_28_gram254_run : box27686_28_gram253_left.bind (run row27686Orientation.signs 10 0x90738073974090734031974087a3507343717031) = box27686_28_gram254_run0 :=
  box27686_28_gram254_run0_eq

private def box27686_28_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram254_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram254_left : Option (Grid 12) := box27686_28_gram254_leftRows.map Grid.ofRows
private theorem box27686_28_gram254_left_eq : splitChild? row27686Orientation.signs box27686_28_gram254_run0 0 0 1 10 (152780222060810) false = box27686_28_gram254_left := by decide +kernel

private def box27686_28_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram254_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram254_right : Option (Grid 12) := box27686_28_gram254_rightRows.map Grid.ofRows
private theorem box27686_28_gram254_right_eq : splitChild? row27686Orientation.signs box27686_28_gram254_run0 0 0 1 10 (152780222060810) true = box27686_28_gram254_right := by decide +kernel

private def box27686_28_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram254_left.bind (run row27686Orientation.signs 8 0x98a387a3a341a940a073a471a051a341))).map Grid.toRows)
private def box27686_28_gram255_run0 : Option (Grid 12) := box27686_28_gram255_run0Rows.map Grid.ofRows
private theorem box27686_28_gram255_run0_eq : (box27686_28_gram254_left.bind (run row27686Orientation.signs 8 0x98a387a3a341a940a073a471a051a341)) = box27686_28_gram255_run0 := by decide +kernel

private theorem box27686_28_gram255_run : box27686_28_gram254_left.bind (run row27686Orientation.signs 8 0x98a387a3a341a940a073a471a051a341) = box27686_28_gram255_run0 :=
  box27686_28_gram255_run0_eq

private def box27686_28_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram255_run0 0 0 1 7 (-129244998758839) false).map Grid.toRows)
private def box27686_28_gram255_left : Option (Grid 12) := box27686_28_gram255_leftRows.map Grid.ofRows
private theorem box27686_28_gram255_left_eq : splitChild? row27686Orientation.signs box27686_28_gram255_run0 0 0 1 7 (-129244998758839) false = box27686_28_gram255_left := by decide +kernel

private def box27686_28_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram255_run0 0 0 1 7 (-129244998758839) true).map Grid.toRows)
private def box27686_28_gram255_right : Option (Grid 12) := box27686_28_gram255_rightRows.map Grid.ofRows
private theorem box27686_28_gram255_right_eq : splitChild? row27686Orientation.signs box27686_28_gram255_run0 0 0 1 7 (-129244998758839) true = box27686_28_gram255_right := by decide +kernel

private def box27686_28_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram255_left.bind (run row27686Orientation.signs 32 0x97b575b3b783b5739573b753b3a9a9b8b7a8b783ba81a940b3a9b1988793b1938193987391739073a9409740b39887a3a9839873a07390735371a34140319840974084a787938493807375a1a47143717031))).map Grid.toRows)
private def box27686_28_gram256_run0 : Option (Grid 12) := box27686_28_gram256_run0Rows.map Grid.ofRows
private theorem box27686_28_gram256_run0_eq : (box27686_28_gram255_left.bind (run row27686Orientation.signs 32 0x97b575b3b783b5739573b753b3a9a9b8b7a8b783ba81a940b3a9b1988793b1938193987391739073a9409740b39887a3a9839873a07390735371a34140319840974084a787938493807375a1a47143717031)) = box27686_28_gram256_run0 := by decide +kernel

private def box27686_28_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram256_run0.bind (run row27686Orientation.signs 9 0x97b575b3b783b5739573b753b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_28_gram256_run32 : Option (Grid 12) := box27686_28_gram256_run32Rows.map Grid.ofRows
private theorem box27686_28_gram256_run32_eq : (box27686_28_gram256_run0.bind (run row27686Orientation.signs 9 0x97b575b3b783b5739573b753b3a9a9b8b7a8)) = box27686_28_gram256_run32 := by decide +kernel

private theorem box27686_28_gram256_run : box27686_28_gram255_left.bind (run row27686Orientation.signs 41 0x97b575b3b783b5739573b753b3a9a9b8b7a8b783ba81a940b3a9b1988793b1938193987391739073a9409740b39887a3a9839873a07390735371a34140319840974084a787938493807375a1a47143717031) = box27686_28_gram256_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x97b575b3b783b5739573b753b3a9a9b8b7a8b783ba81a940b3a9b1988793b1938193987391739073a9409740b39887a3a9839873a07390735371a34140319840974084a787938493807375a1a47143717031 box27686_28_gram256_run0_eq (box27686_28_gram256_run32_eq)

def box27686_28_gram256 : Tree 12 := .close 41 0x97b575b3b783b5739573b753b3a9a9b8b7a8b783ba81a940b3a9b1988793b1938193987391739073a9409740b39887a3a9839873a07390735371a34140319840974084a787938493807375a1a47143717031
private theorem box27686_28_gram256_checked : box27686_28_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram255_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram256_run (by decide +kernel)

private def box27686_28_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram255_right.bind (run row27686Orientation.signs 20 0xb39898739740879387a3a34140319840974084a787a3879384939073807375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram257_run0 : Option (Grid 12) := box27686_28_gram257_run0Rows.map Grid.ofRows
private theorem box27686_28_gram257_run0_eq : (box27686_28_gram255_right.bind (run row27686Orientation.signs 20 0xb39898739740879387a3a34140319840974084a787a3879384939073807375a1a471a37143717031)) = box27686_28_gram257_run0 := by decide +kernel

private theorem box27686_28_gram257_run : box27686_28_gram255_right.bind (run row27686Orientation.signs 20 0xb39898739740879387a3a34140319840974084a787a3879384939073807375a1a471a37143717031) = box27686_28_gram257_run0 :=
  box27686_28_gram257_run0_eq

private def box27686_28_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram257_run0 0 0 3 7 (3312937759040) false).map Grid.toRows)
private def box27686_28_gram257_left : Option (Grid 12) := box27686_28_gram257_leftRows.map Grid.ofRows
private theorem box27686_28_gram257_left_eq : splitChild? row27686Orientation.signs box27686_28_gram257_run0 0 0 3 7 (3312937759040) false = box27686_28_gram257_left := by decide +kernel

private def box27686_28_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram257_run0 0 0 3 7 (3312937759040) true).map Grid.toRows)
private def box27686_28_gram257_right : Option (Grid 12) := box27686_28_gram257_rightRows.map Grid.ofRows
private theorem box27686_28_gram257_right_eq : splitChild? row27686Orientation.signs box27686_28_gram257_run0 0 0 3 7 (3312937759040) true = box27686_28_gram257_right := by decide +kernel

private def box27686_28_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram257_left.bind (run row27686Orientation.signs 22 0x52b6b265b573b273b781b3a9a9b8b7a8879398735273ba813270a9409740b198b19398739173a07390737031))).map Grid.toRows)
private def box27686_28_gram258_run0 : Option (Grid 12) := box27686_28_gram258_run0Rows.map Grid.ofRows
private theorem box27686_28_gram258_run0_eq : (box27686_28_gram257_left.bind (run row27686Orientation.signs 22 0x52b6b265b573b273b781b3a9a9b8b7a8879398735273ba813270a9409740b198b19398739173a07390737031)) = box27686_28_gram258_run0 := by decide +kernel

private theorem box27686_28_gram258_run : box27686_28_gram257_left.bind (run row27686Orientation.signs 22 0x52b6b265b573b273b781b3a9a9b8b7a8879398735273ba813270a9409740b198b19398739173a07390737031) = box27686_28_gram258_run0 :=
  box27686_28_gram258_run0_eq

def box27686_28_gram258 : Tree 12 := .close 22 0x52b6b265b573b273b781b3a9a9b8b7a8879398735273ba813270a9409740b198b19398739173a07390737031
private theorem box27686_28_gram258_checked : box27686_28_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram257_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram258_run (by decide +kernel)

private def box27686_28_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram257_right.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b781b3a9a9b8b7a887a38793ba81a3413270a9409740b198b1939873527391738173a07390735371437170313270))).map Grid.toRows)
private def box27686_28_gram259_run0 : Option (Grid 12) := box27686_28_gram259_run0Rows.map Grid.ofRows
private theorem box27686_28_gram259_run0_eq : (box27686_28_gram257_right.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b781b3a9a9b8b7a887a38793ba81a3413270a9409740b198b1939873527391738173a07390735371437170313270)) = box27686_28_gram259_run0 := by decide +kernel

private theorem box27686_28_gram259_run : box27686_28_gram257_right.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b781b3a9a9b8b7a887a38793ba81a3413270a9409740b198b1939873527391738173a07390735371437170313270) = box27686_28_gram259_run0 :=
  box27686_28_gram259_run0_eq

def box27686_28_gram259 : Tree 12 := .close 27 0x52b6b265b573b273b781b3a9a9b8b7a887a38793ba81a3413270a9409740b198b1939873527391738173a07390735371437170313270
private theorem box27686_28_gram259_checked : box27686_28_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram257_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram259_run (by decide +kernel)

def box27686_28_gram257 : Tree 12 := .split 20 0xb39898739740879387a3a34140319840974084a787a3879384939073807375a1a471a37143717031 3 7 (3312937759040) box27686_28_gram258 box27686_28_gram259
private theorem box27686_28_gram257_checked : box27686_28_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram255_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram257_run box27686_28_gram257_left_eq box27686_28_gram257_right_eq box27686_28_gram258_checked box27686_28_gram259_checked

def box27686_28_gram255 : Tree 12 := .split 8 0x98a387a3a341a940a073a471a051a341 1 7 (-129244998758839) box27686_28_gram256 box27686_28_gram257
private theorem box27686_28_gram255_checked : box27686_28_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram254_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram255_run box27686_28_gram255_left_eq box27686_28_gram255_right_eq box27686_28_gram256_checked box27686_28_gram257_checked

private def box27686_28_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram254_right.bind (run row27686Orientation.signs 17 0x98408073847184a787a38793a341984084a787a3849387a180a1a471a051a3419870))).map Grid.toRows)
private def box27686_28_gram260_run0 : Option (Grid 12) := box27686_28_gram260_run0Rows.map Grid.ofRows
private theorem box27686_28_gram260_run0_eq : (box27686_28_gram254_right.bind (run row27686Orientation.signs 17 0x98408073847184a787a38793a341984084a787a3849387a180a1a471a051a3419870)) = box27686_28_gram260_run0 := by decide +kernel

private theorem box27686_28_gram260_run : box27686_28_gram254_right.bind (run row27686Orientation.signs 17 0x98408073847184a787a38793a341984084a787a3849387a180a1a471a051a3419870) = box27686_28_gram260_run0 :=
  box27686_28_gram260_run0_eq

private def box27686_28_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram260_run0 0 0 1 7 (-129244998758839) false).map Grid.toRows)
private def box27686_28_gram260_left : Option (Grid 12) := box27686_28_gram260_leftRows.map Grid.ofRows
private theorem box27686_28_gram260_left_eq : splitChild? row27686Orientation.signs box27686_28_gram260_run0 0 0 1 7 (-129244998758839) false = box27686_28_gram260_left := by decide +kernel

private def box27686_28_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram260_run0 0 0 1 7 (-129244998758839) true).map Grid.toRows)
private def box27686_28_gram260_right : Option (Grid 12) := box27686_28_gram260_rightRows.map Grid.ofRows
private theorem box27686_28_gram260_right_eq : splitChild? row27686Orientation.signs box27686_28_gram260_run0 0 0 1 7 (-129244998758839) true = box27686_28_gram260_right := by decide +kernel

private def box27686_28_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram260_left.bind (run row27686Orientation.signs 32 0xb793b7539740b3a9a9b8b375b7a3b7839073ba81b3a9b7a8b398b1988793b1938193ba839873a9409740b398a98398739173a07390738741a341403197408493907375a1a471437175317031))).map Grid.toRows)
private def box27686_28_gram261_run0 : Option (Grid 12) := box27686_28_gram261_run0Rows.map Grid.ofRows
private theorem box27686_28_gram261_run0_eq : (box27686_28_gram260_left.bind (run row27686Orientation.signs 32 0xb793b7539740b3a9a9b8b375b7a3b7839073ba81b3a9b7a8b398b1988793b1938193ba839873a9409740b398a98398739173a07390738741a341403197408493907375a1a471437175317031)) = box27686_28_gram261_run0 := by decide +kernel

private def box27686_28_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram261_run0.bind (run row27686Orientation.signs 6 0xb793b7539740b3a9a9b8b375))).map Grid.toRows)
private def box27686_28_gram261_run32 : Option (Grid 12) := box27686_28_gram261_run32Rows.map Grid.ofRows
private theorem box27686_28_gram261_run32_eq : (box27686_28_gram261_run0.bind (run row27686Orientation.signs 6 0xb793b7539740b3a9a9b8b375)) = box27686_28_gram261_run32 := by decide +kernel

private theorem box27686_28_gram261_run : box27686_28_gram260_left.bind (run row27686Orientation.signs 38 0xb793b7539740b3a9a9b8b375b7a3b7839073ba81b3a9b7a8b398b1988793b1938193ba839873a9409740b398a98398739173a07390738741a341403197408493907375a1a471437175317031) = box27686_28_gram261_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb793b7539740b3a9a9b8b375b7a3b7839073ba81b3a9b7a8b398b1988793b1938193ba839873a9409740b398a98398739173a07390738741a341403197408493907375a1a471437175317031 box27686_28_gram261_run0_eq (box27686_28_gram261_run32_eq)

def box27686_28_gram261 : Tree 12 := .close 38 0xb793b7539740b3a9a9b8b375b7a3b7839073ba81b3a9b7a8b398b1988793b1938193ba839873a9409740b398a98398739173a07390738741a341403197408493907375a1a471437175317031
private theorem box27686_28_gram261_checked : box27686_28_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram260_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram261_run (by decide +kernel)

private def box27686_28_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram260_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273a27352732173b781b3a9a9b8b7a8ba81a940b198b193917381739073b39887939873974087a3a341a0414031327075a1a47143717031))).map Grid.toRows)
private def box27686_28_gram262_run0 : Option (Grid 12) := box27686_28_gram262_run0Rows.map Grid.ofRows
private theorem box27686_28_gram262_run0_eq : (box27686_28_gram260_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273a27352732173b781b3a9a9b8b7a8ba81a940b198b193917381739073b39887939873974087a3a341a0414031327075a1a47143717031)) = box27686_28_gram262_run0 := by decide +kernel

private theorem box27686_28_gram262_run : box27686_28_gram260_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273a27352732173b781b3a9a9b8b7a8ba81a940b198b193917381739073b39887939873974087a3a341a0414031327075a1a47143717031) = box27686_28_gram262_run0 :=
  box27686_28_gram262_run0_eq

def box27686_28_gram262 : Tree 12 := .close 32 0xa15252b6b265b573b273a27352732173b781b3a9a9b8b7a8ba81a940b198b193917381739073b39887939873974087a3a341a0414031327075a1a47143717031
private theorem box27686_28_gram262_checked : box27686_28_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram260_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram262_run (by decide +kernel)

def box27686_28_gram260 : Tree 12 := .split 17 0x98408073847184a787a38793a341984084a787a3849387a180a1a471a051a3419870 1 7 (-129244998758839) box27686_28_gram261 box27686_28_gram262
private theorem box27686_28_gram260_checked : box27686_28_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram254_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram260_run box27686_28_gram260_left_eq box27686_28_gram260_right_eq box27686_28_gram261_checked box27686_28_gram262_checked

def box27686_28_gram254 : Tree 12 := .split 10 0x90738073974090734031974087a3507343717031 1 10 (152780222060810) box27686_28_gram255 box27686_28_gram260
private theorem box27686_28_gram254_checked : box27686_28_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram253_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram254_run box27686_28_gram254_left_eq box27686_28_gram254_right_eq box27686_28_gram255_checked box27686_28_gram260_checked

private def box27686_28_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram253_right.bind (run row27686Orientation.signs 20 0x984084a787938493984084a787938493907380739870974087a38073a341403187a3507343717031))).map Grid.toRows)
private def box27686_28_gram263_run0 : Option (Grid 12) := box27686_28_gram263_run0Rows.map Grid.ofRows
private theorem box27686_28_gram263_run0_eq : (box27686_28_gram253_right.bind (run row27686Orientation.signs 20 0x984084a787938493984084a787938493907380739870974087a38073a341403187a3507343717031)) = box27686_28_gram263_run0 := by decide +kernel

private theorem box27686_28_gram263_run : box27686_28_gram253_right.bind (run row27686Orientation.signs 20 0x984084a787938493984084a787938493907380739870974087a38073a341403187a3507343717031) = box27686_28_gram263_run0 :=
  box27686_28_gram263_run0_eq

private def box27686_28_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram263_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram263_left : Option (Grid 12) := box27686_28_gram263_leftRows.map Grid.ofRows
private theorem box27686_28_gram263_left_eq : splitChild? row27686Orientation.signs box27686_28_gram263_run0 0 0 1 10 (152780222060810) false = box27686_28_gram263_left := by decide +kernel

private def box27686_28_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram263_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram263_right : Option (Grid 12) := box27686_28_gram263_rightRows.map Grid.ofRows
private theorem box27686_28_gram263_right_eq : splitChild? row27686Orientation.signs box27686_28_gram263_run0 0 0 1 10 (152780222060810) true = box27686_28_gram263_right := by decide +kernel

private def box27686_28_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram263_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_28_gram264_run0 : Option (Grid 12) := box27686_28_gram264_run0Rows.map Grid.ofRows
private theorem box27686_28_gram264_run0_eq : (box27686_28_gram263_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_28_gram264_run0 := by decide +kernel

private theorem box27686_28_gram264_run : box27686_28_gram263_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_28_gram264_run0 :=
  box27686_28_gram264_run0_eq

private def box27686_28_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram264_run0 0 0 1 7 (-129244998758839) false).map Grid.toRows)
private def box27686_28_gram264_left : Option (Grid 12) := box27686_28_gram264_leftRows.map Grid.ofRows
private theorem box27686_28_gram264_left_eq : splitChild? row27686Orientation.signs box27686_28_gram264_run0 0 0 1 7 (-129244998758839) false = box27686_28_gram264_left := by decide +kernel

private def box27686_28_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram264_run0 0 0 1 7 (-129244998758839) true).map Grid.toRows)
private def box27686_28_gram264_right : Option (Grid 12) := box27686_28_gram264_rightRows.map Grid.ofRows
private theorem box27686_28_gram264_right_eq : splitChild? row27686Orientation.signs box27686_28_gram264_run0 0 0 1 7 (-129244998758839) true = box27686_28_gram264_right := by decide +kernel

private def box27686_28_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram264_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490a98398739073a341a490974087a3a983a0739073a3414031a47143717031))).map Grid.toRows)
private def box27686_28_gram265_run0 : Option (Grid 12) := box27686_28_gram265_run0Rows.map Grid.ofRows
private theorem box27686_28_gram265_run0_eq : (box27686_28_gram264_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490a98398739073a341a490974087a3a983a0739073a3414031a47143717031)) = box27686_28_gram265_run0 := by decide +kernel

private theorem box27686_28_gram265_run : box27686_28_gram264_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490a98398739073a341a490974087a3a983a0739073a3414031a47143717031) = box27686_28_gram265_run0 :=
  box27686_28_gram265_run0_eq

def box27686_28_gram265 : Tree 12 := .close 19 0xa094a983a341a490a98398739073a341a490974087a3a983a0739073a3414031a47143717031
private theorem box27686_28_gram265_checked : box27686_28_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram264_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram265_run (by decide +kernel)

private def box27686_28_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram264_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9b7a88793ba83a983b783b5739740b3a9b398b7839873a94087a38793a9835273a07390735371a34140313270974075a1a47143717031))).map Grid.toRows)
private def box27686_28_gram266_run0 : Option (Grid 12) := box27686_28_gram266_run0Rows.map Grid.ofRows
private theorem box27686_28_gram266_run0_eq : (box27686_28_gram264_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9b7a88793ba83a983b783b5739740b3a9b398b7839873a94087a38793a9835273a07390735371a34140313270974075a1a47143717031)) = box27686_28_gram266_run0 := by decide +kernel

private def box27686_28_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram266_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_28_gram266_run32 : Option (Grid 12) := box27686_28_gram266_run32Rows.map Grid.ofRows
private theorem box27686_28_gram266_run32_eq : (box27686_28_gram266_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_28_gram266_run32 := by decide +kernel

private theorem box27686_28_gram266_run : box27686_28_gram264_right.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b753b3a9b7a88793ba83a983b783b5739740b3a9b398b7839873a94087a38793a9835273a07390735371a34140313270974075a1a47143717031) = box27686_28_gram266_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b753b3a9b7a88793ba83a983b783b5739740b3a9b398b7839873a94087a38793a9835273a07390735371a34140313270974075a1a47143717031 box27686_28_gram266_run0_eq (box27686_28_gram266_run32_eq)

def box27686_28_gram266 : Tree 12 := .close 33 0x52b6b265b573b273b753b3a9b7a88793ba83a983b783b5739740b3a9b398b7839873a94087a38793a9835273a07390735371a34140313270974075a1a47143717031
private theorem box27686_28_gram266_checked : box27686_28_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram264_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram266_run (by decide +kernel)

def box27686_28_gram264 : Tree 12 := .split 1 0xa051 1 7 (-129244998758839) box27686_28_gram265 box27686_28_gram266
private theorem box27686_28_gram264_checked : box27686_28_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram263_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram264_run box27686_28_gram264_left_eq box27686_28_gram264_right_eq box27686_28_gram265_checked box27686_28_gram266_checked

private def box27686_28_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram263_right.bind (run row27686Orientation.signs 6 0x75a387a38793a341a471a051))).map Grid.toRows)
private def box27686_28_gram267_run0 : Option (Grid 12) := box27686_28_gram267_run0Rows.map Grid.ofRows
private theorem box27686_28_gram267_run0_eq : (box27686_28_gram263_right.bind (run row27686Orientation.signs 6 0x75a387a38793a341a471a051)) = box27686_28_gram267_run0 := by decide +kernel

private theorem box27686_28_gram267_run : box27686_28_gram263_right.bind (run row27686Orientation.signs 6 0x75a387a38793a341a471a051) = box27686_28_gram267_run0 :=
  box27686_28_gram267_run0_eq

private def box27686_28_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram267_run0 0 0 1 7 (-129244998758839) false).map Grid.toRows)
private def box27686_28_gram267_left : Option (Grid 12) := box27686_28_gram267_leftRows.map Grid.ofRows
private theorem box27686_28_gram267_left_eq : splitChild? row27686Orientation.signs box27686_28_gram267_run0 0 0 1 7 (-129244998758839) false = box27686_28_gram267_left := by decide +kernel

private def box27686_28_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram267_run0 0 0 1 7 (-129244998758839) true).map Grid.toRows)
private def box27686_28_gram267_right : Option (Grid 12) := box27686_28_gram267_rightRows.map Grid.ofRows
private theorem box27686_28_gram267_right_eq : splitChild? row27686Orientation.signs box27686_28_gram267_run0 0 0 1 7 (-129244998758839) true = box27686_28_gram267_right := by decide +kernel

private def box27686_28_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram267_left.bind (run row27686Orientation.signs 32 0x75b9b7a8ba9897a3ba83a9839873b57395737351a9409740b3a9b398a37587a375a370a38793a983b7839873a0739073a3414031a9409740a37575a3a0739073a4715371437175317031))).map Grid.toRows)
private def box27686_28_gram268_run0 : Option (Grid 12) := box27686_28_gram268_run0Rows.map Grid.ofRows
private theorem box27686_28_gram268_run0_eq : (box27686_28_gram267_left.bind (run row27686Orientation.signs 32 0x75b9b7a8ba9897a3ba83a9839873b57395737351a9409740b3a9b398a37587a375a370a38793a983b7839873a0739073a3414031a9409740a37575a3a0739073a4715371437175317031)) = box27686_28_gram268_run0 := by decide +kernel

private def box27686_28_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram268_run0.bind (run row27686Orientation.signs 5 0x75b9b7a8ba9897a3ba83))).map Grid.toRows)
private def box27686_28_gram268_run32 : Option (Grid 12) := box27686_28_gram268_run32Rows.map Grid.ofRows
private theorem box27686_28_gram268_run32_eq : (box27686_28_gram268_run0.bind (run row27686Orientation.signs 5 0x75b9b7a8ba9897a3ba83)) = box27686_28_gram268_run32 := by decide +kernel

private theorem box27686_28_gram268_run : box27686_28_gram267_left.bind (run row27686Orientation.signs 37 0x75b9b7a8ba9897a3ba83a9839873b57395737351a9409740b3a9b398a37587a375a370a38793a983b7839873a0739073a3414031a9409740a37575a3a0739073a4715371437175317031) = box27686_28_gram268_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x75b9b7a8ba9897a3ba83a9839873b57395737351a9409740b3a9b398a37587a375a370a38793a983b7839873a0739073a3414031a9409740a37575a3a0739073a4715371437175317031 box27686_28_gram268_run0_eq (box27686_28_gram268_run32_eq)

def box27686_28_gram268 : Tree 12 := .close 37 0x75b9b7a8ba9897a3ba83a9839873b57395737351a9409740b3a9b398a37587a375a370a38793a983b7839873a0739073a3414031a9409740a37575a3a0739073a4715371437175317031
private theorem box27686_28_gram268_checked : box27686_28_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram267_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram268_run (by decide +kernel)

private def box27686_28_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram267_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7535371b3a9a9b8b7a8ba81a940b19875a38793b1938193b5739140b398b78398739173907353719740a0739073a341403132709740a47143717031))).map Grid.toRows)
private def box27686_28_gram269_run0 : Option (Grid 12) := box27686_28_gram269_run0Rows.map Grid.ofRows
private theorem box27686_28_gram269_run0_eq : (box27686_28_gram267_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7535371b3a9a9b8b7a8ba81a940b19875a38793b1938193b5739140b398b78398739173907353719740a0739073a341403132709740a47143717031)) = box27686_28_gram269_run0 := by decide +kernel

private def box27686_28_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram269_run0.bind (run row27686Orientation.signs 3 0x52b6b265b573))).map Grid.toRows)
private def box27686_28_gram269_run32 : Option (Grid 12) := box27686_28_gram269_run32Rows.map Grid.ofRows
private theorem box27686_28_gram269_run32_eq : (box27686_28_gram269_run0.bind (run row27686Orientation.signs 3 0x52b6b265b573)) = box27686_28_gram269_run32 := by decide +kernel

private theorem box27686_28_gram269_run : box27686_28_gram267_right.bind (run row27686Orientation.signs 35 0x52b6b265b573b2735273b7535371b3a9a9b8b7a8ba81a940b19875a38793b1938193b5739140b398b78398739173907353719740a0739073a341403132709740a47143717031) = box27686_28_gram269_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b265b573b2735273b7535371b3a9a9b8b7a8ba81a940b19875a38793b1938193b5739140b398b78398739173907353719740a0739073a341403132709740a47143717031 box27686_28_gram269_run0_eq (box27686_28_gram269_run32_eq)

def box27686_28_gram269 : Tree 12 := .close 35 0x52b6b265b573b2735273b7535371b3a9a9b8b7a8ba81a940b19875a38793b1938193b5739140b398b78398739173907353719740a0739073a341403132709740a47143717031
private theorem box27686_28_gram269_checked : box27686_28_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram267_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram269_run (by decide +kernel)

def box27686_28_gram267 : Tree 12 := .split 6 0x75a387a38793a341a471a051 1 7 (-129244998758839) box27686_28_gram268 box27686_28_gram269
private theorem box27686_28_gram267_checked : box27686_28_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram263_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram267_run box27686_28_gram267_left_eq box27686_28_gram267_right_eq box27686_28_gram268_checked box27686_28_gram269_checked

def box27686_28_gram263 : Tree 12 := .split 20 0x984084a787938493984084a787938493907380739870974087a38073a341403187a3507343717031 1 10 (152780222060810) box27686_28_gram264 box27686_28_gram267
private theorem box27686_28_gram263_checked : box27686_28_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram253_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram263_run box27686_28_gram263_left_eq box27686_28_gram263_right_eq box27686_28_gram264_checked box27686_28_gram267_checked

def box27686_28_gram253 : Tree 12 := .split 4 0x9541a341a4719741 3 7 (9193845359897) box27686_28_gram254 box27686_28_gram263
private theorem box27686_28_gram253_checked : box27686_28_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram245_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram253_run box27686_28_gram253_left_eq box27686_28_gram253_right_eq box27686_28_gram254_checked box27686_28_gram263_checked

def box27686_28_gram245 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139528464493802) box27686_28_gram246 box27686_28_gram253
private theorem box27686_28_gram245_checked : box27686_28_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram227_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram245_run box27686_28_gram245_left_eq box27686_28_gram245_right_eq box27686_28_gram246_checked box27686_28_gram253_checked

def box27686_28_gram227 : Tree 12 := .split 1 0x9173 1 10 (141507325715165) box27686_28_gram228 box27686_28_gram245
theorem box27686_28_gram227_checked : box27686_28_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram169_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram227_run box27686_28_gram227_left_eq box27686_28_gram227_right_eq box27686_28_gram228_checked box27686_28_gram245_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box07.Bounds

/-! # Gram checks for row 29512 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_7_gram1_run : box29512_7_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram0_left

private def box29512_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram0_left 0 0 0 8 (116139792878994) false).map Grid.toRows)
private def box29512_7_gram1_left : Option (Grid 12) := box29512_7_gram1_leftRows.map Grid.ofRows
private theorem box29512_7_gram1_left_eq : splitChild? row29512Orientation.signs box29512_7_gram0_left 0 0 0 8 (116139792878994) false = box29512_7_gram1_left := by decide +kernel

private def box29512_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram0_left 0 0 0 8 (116139792878994) true).map Grid.toRows)
private def box29512_7_gram1_right : Option (Grid 12) := box29512_7_gram1_rightRows.map Grid.ofRows
private theorem box29512_7_gram1_right_eq : splitChild? row29512Orientation.signs box29512_7_gram0_left 0 0 0 8 (116139792878994) true = box29512_7_gram1_right := by decide +kernel

private def box29512_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram1_left.bind (run row29512Orientation.signs 2 0x81308340))).map Grid.toRows)
private def box29512_7_gram2_run0 : Option (Grid 12) := box29512_7_gram2_run0Rows.map Grid.ofRows
private theorem box29512_7_gram2_run0_eq : (box29512_7_gram1_left.bind (run row29512Orientation.signs 2 0x81308340)) = box29512_7_gram2_run0 := by decide +kernel

private theorem box29512_7_gram2_run : box29512_7_gram1_left.bind (run row29512Orientation.signs 2 0x81308340) = box29512_7_gram2_run0 :=
  box29512_7_gram2_run0_eq

private def box29512_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram2_run0 0 0 4 8 (-160344178163677) false).map Grid.toRows)
private def box29512_7_gram2_left : Option (Grid 12) := box29512_7_gram2_leftRows.map Grid.ofRows
private theorem box29512_7_gram2_left_eq : splitChild? row29512Orientation.signs box29512_7_gram2_run0 0 0 4 8 (-160344178163677) false = box29512_7_gram2_left := by decide +kernel

private def box29512_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram2_run0 0 0 4 8 (-160344178163677) true).map Grid.toRows)
private def box29512_7_gram2_right : Option (Grid 12) := box29512_7_gram2_rightRows.map Grid.ofRows
private theorem box29512_7_gram2_right_eq : splitChild? row29512Orientation.signs box29512_7_gram2_run0 0 0 4 8 (-160344178163677) true = box29512_7_gram2_right := by decide +kernel

private def box29512_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram2_left.bind (run row29512Orientation.signs 11 0x80a4a083a053534154105083834054a885a380438340))).map Grid.toRows)
private def box29512_7_gram3_run0 : Option (Grid 12) := box29512_7_gram3_run0Rows.map Grid.ofRows
private theorem box29512_7_gram3_run0_eq : (box29512_7_gram2_left.bind (run row29512Orientation.signs 11 0x80a4a083a053534154105083834054a885a380438340)) = box29512_7_gram3_run0 := by decide +kernel

private theorem box29512_7_gram3_run : box29512_7_gram2_left.bind (run row29512Orientation.signs 11 0x80a4a083a053534154105083834054a885a380438340) = box29512_7_gram3_run0 :=
  box29512_7_gram3_run0_eq

def box29512_7_gram3 : Tree 12 := .close 11 0x80a4a083a053534154105083834054a885a380438340
private theorem box29512_7_gram3_checked : box29512_7_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram3_run (by decide +kernel)

private def box29512_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram2_right.bind (run row29512Orientation.signs 19 0x70a8a0989071804187a09780a740813087a481a4a084a0828041a740a14081a4a784a284a084))).map Grid.toRows)
private def box29512_7_gram4_run0 : Option (Grid 12) := box29512_7_gram4_run0Rows.map Grid.ofRows
private theorem box29512_7_gram4_run0_eq : (box29512_7_gram2_right.bind (run row29512Orientation.signs 19 0x70a8a0989071804187a09780a740813087a481a4a084a0828041a740a14081a4a784a284a084)) = box29512_7_gram4_run0 := by decide +kernel

private theorem box29512_7_gram4_run : box29512_7_gram2_right.bind (run row29512Orientation.signs 19 0x70a8a0989071804187a09780a740813087a481a4a084a0828041a740a14081a4a784a284a084) = box29512_7_gram4_run0 :=
  box29512_7_gram4_run0_eq

def box29512_7_gram4 : Tree 12 := .close 19 0x70a8a0989071804187a09780a740813087a481a4a084a0828041a740a14081a4a784a284a084
private theorem box29512_7_gram4_checked : box29512_7_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram4_run (by decide +kernel)

def box29512_7_gram2 : Tree 12 := .split 2 0x81308340 4 8 (-160344178163677) box29512_7_gram3 box29512_7_gram4
private theorem box29512_7_gram2_checked : box29512_7_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram2_run box29512_7_gram2_left_eq box29512_7_gram2_right_eq box29512_7_gram3_checked box29512_7_gram4_checked

private theorem box29512_7_gram5_run : box29512_7_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram1_right

private def box29512_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram1_right 0 0 4 8 (-160344178163677) false).map Grid.toRows)
private def box29512_7_gram5_left : Option (Grid 12) := box29512_7_gram5_leftRows.map Grid.ofRows
private theorem box29512_7_gram5_left_eq : splitChild? row29512Orientation.signs box29512_7_gram1_right 0 0 4 8 (-160344178163677) false = box29512_7_gram5_left := by decide +kernel

private def box29512_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram1_right 0 0 4 8 (-160344178163677) true).map Grid.toRows)
private def box29512_7_gram5_right : Option (Grid 12) := box29512_7_gram5_rightRows.map Grid.ofRows
private theorem box29512_7_gram5_right_eq : splitChild? row29512Orientation.signs box29512_7_gram1_right 0 0 4 8 (-160344178163677) true = box29512_7_gram5_right := by decide +kernel

private def box29512_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram5_left.bind (run row29512Orientation.signs 32 0x90629671976197407640714076b964b9649896b7b497618581a460939783928370828672a13280328791768196718761327097407340714021306385a283a253978270828032768187613280618581a48194a17485a3948392835283618390837632803263858194a784837485a394a8639887a48374))).map Grid.toRows)
private def box29512_7_gram6_run0 : Option (Grid 12) := box29512_7_gram6_run0Rows.map Grid.ofRows
private theorem box29512_7_gram6_run0_eq : (box29512_7_gram5_left.bind (run row29512Orientation.signs 32 0x90629671976197407640714076b964b9649896b7b497618581a460939783928370828672a13280328791768196718761327097407340714021306385a283a253978270828032768187613280618581a48194a17485a3948392835283618390837632803263858194a784837485a394a8639887a48374)) = box29512_7_gram6_run0 := by decide +kernel

private def box29512_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram6_run0.bind (run row29512Orientation.signs 27 0x90629671976197407640714076b964b9649896b7b497618581a460939783928370828672a13280328791768196718761327097407340))).map Grid.toRows)
private def box29512_7_gram6_run32 : Option (Grid 12) := box29512_7_gram6_run32Rows.map Grid.ofRows
private theorem box29512_7_gram6_run32_eq : (box29512_7_gram6_run0.bind (run row29512Orientation.signs 27 0x90629671976197407640714076b964b9649896b7b497618581a460939783928370828672a13280328791768196718761327097407340)) = box29512_7_gram6_run32 := by decide +kernel

private theorem box29512_7_gram6_run : box29512_7_gram5_left.bind (run row29512Orientation.signs 59 0x90629671976197407640714076b964b9649896b7b497618581a460939783928370828672a13280328791768196718761327097407340714021306385a283a253978270828032768187613280618581a48194a17485a3948392835283618390837632803263858194a784837485a394a8639887a48374) = box29512_7_gram6_run32 :=
  run_from_eq row29512Orientation.signs 32 27 0x90629671976197407640714076b964b9649896b7b497618581a460939783928370828672a13280328791768196718761327097407340714021306385a283a253978270828032768187613280618581a48194a17485a3948392835283618390837632803263858194a784837485a394a8639887a48374 box29512_7_gram6_run0_eq (box29512_7_gram6_run32_eq)

def box29512_7_gram6 : Tree 12 := .close 59 0x90629671976197407640714076b964b9649896b7b497618581a460939783928370828672a13280328791768196718761327097407340714021306385a283a253978270828032768187613280618581a48194a17485a3948392835283618390837632803263858194a784837485a394a8639887a48374
private theorem box29512_7_gram6_checked : box29512_7_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram6_run (by decide +kernel)

private def box29512_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram5_right.bind (run row29512Orientation.signs 1 0x8374))).map Grid.toRows)
private def box29512_7_gram7_run0 : Option (Grid 12) := box29512_7_gram7_run0Rows.map Grid.ofRows
private theorem box29512_7_gram7_run0_eq : (box29512_7_gram5_right.bind (run row29512Orientation.signs 1 0x8374)) = box29512_7_gram7_run0 := by decide +kernel

private theorem box29512_7_gram7_run : box29512_7_gram5_right.bind (run row29512Orientation.signs 1 0x8374) = box29512_7_gram7_run0 :=
  box29512_7_gram7_run0_eq

private def box29512_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram7_run0 0 0 0 8 (161441581636485) false).map Grid.toRows)
private def box29512_7_gram7_left : Option (Grid 12) := box29512_7_gram7_leftRows.map Grid.ofRows
private theorem box29512_7_gram7_left_eq : splitChild? row29512Orientation.signs box29512_7_gram7_run0 0 0 0 8 (161441581636485) false = box29512_7_gram7_left := by decide +kernel

private def box29512_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram7_run0 0 0 0 8 (161441581636485) true).map Grid.toRows)
private def box29512_7_gram7_right : Option (Grid 12) := box29512_7_gram7_rightRows.map Grid.ofRows
private theorem box29512_7_gram7_right_eq : splitChild? row29512Orientation.signs box29512_7_gram7_run0 0 0 0 8 (161441581636485) true = box29512_7_gram7_right := by decide +kernel

private def box29512_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram7_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_7_gram8_run0 : Option (Grid 12) := box29512_7_gram8_run0Rows.map Grid.ofRows
private theorem box29512_7_gram8_run0_eq : (box29512_7_gram7_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_7_gram8_run0 := by decide +kernel

private theorem box29512_7_gram8_run : box29512_7_gram7_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_7_gram8_run0 :=
  box29512_7_gram8_run0_eq

private def box29512_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram8_run0 0 0 4 8 (-137144582048528) false).map Grid.toRows)
private def box29512_7_gram8_left : Option (Grid 12) := box29512_7_gram8_leftRows.map Grid.ofRows
private theorem box29512_7_gram8_left_eq : splitChild? row29512Orientation.signs box29512_7_gram8_run0 0 0 4 8 (-137144582048528) false = box29512_7_gram8_left := by decide +kernel

private def box29512_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram8_run0 0 0 4 8 (-137144582048528) true).map Grid.toRows)
private def box29512_7_gram8_right : Option (Grid 12) := box29512_7_gram8_rightRows.map Grid.ofRows
private theorem box29512_7_gram8_right_eq : splitChild? row29512Orientation.signs box29512_7_gram8_run0 0 0 4 8 (-137144582048528) true = box29512_7_gram8_right := by decide +kernel

private def box29512_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram8_left.bind (run row29512Orientation.signs 6 0xa2833280213085a4a2848374))).map Grid.toRows)
private def box29512_7_gram9_run0 : Option (Grid 12) := box29512_7_gram9_run0Rows.map Grid.ofRows
private theorem box29512_7_gram9_run0_eq : (box29512_7_gram8_left.bind (run row29512Orientation.signs 6 0xa2833280213085a4a2848374)) = box29512_7_gram9_run0 := by decide +kernel

private theorem box29512_7_gram9_run : box29512_7_gram8_left.bind (run row29512Orientation.signs 6 0xa2833280213085a4a2848374) = box29512_7_gram9_run0 :=
  box29512_7_gram9_run0_eq

private def box29512_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram9_run0 0 0 0 8 (138790687257739) false).map Grid.toRows)
private def box29512_7_gram9_left : Option (Grid 12) := box29512_7_gram9_leftRows.map Grid.ofRows
private theorem box29512_7_gram9_left_eq : splitChild? row29512Orientation.signs box29512_7_gram9_run0 0 0 0 8 (138790687257739) false = box29512_7_gram9_left := by decide +kernel

private def box29512_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram9_run0 0 0 0 8 (138790687257739) true).map Grid.toRows)
private def box29512_7_gram9_right : Option (Grid 12) := box29512_7_gram9_rightRows.map Grid.ofRows
private theorem box29512_7_gram9_right_eq : splitChild? row29512Orientation.signs box29512_7_gram9_run0 0 0 0 8 (138790687257739) true = box29512_7_gram9_right := by decide +kernel

private def box29512_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram9_left.bind (run row29512Orientation.signs 2 0xa084a082))).map Grid.toRows)
private def box29512_7_gram10_run0 : Option (Grid 12) := box29512_7_gram10_run0Rows.map Grid.ofRows
private theorem box29512_7_gram10_run0_eq : (box29512_7_gram9_left.bind (run row29512Orientation.signs 2 0xa084a082)) = box29512_7_gram10_run0 := by decide +kernel

private theorem box29512_7_gram10_run : box29512_7_gram9_left.bind (run row29512Orientation.signs 2 0xa084a082) = box29512_7_gram10_run0 :=
  box29512_7_gram10_run0_eq

def box29512_7_gram10 : Tree 12 := .close 2 0xa084a082
private theorem box29512_7_gram10_checked : box29512_7_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram10_run (by decide +kernel)

private def box29512_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram9_right.bind (run row29512Orientation.signs 14 0x876187407140708276818761618581a485a3a1323280834081408130))).map Grid.toRows)
private def box29512_7_gram11_run0 : Option (Grid 12) := box29512_7_gram11_run0Rows.map Grid.ofRows
private theorem box29512_7_gram11_run0_eq : (box29512_7_gram9_right.bind (run row29512Orientation.signs 14 0x876187407140708276818761618581a485a3a1323280834081408130)) = box29512_7_gram11_run0 := by decide +kernel

private theorem box29512_7_gram11_run : box29512_7_gram9_right.bind (run row29512Orientation.signs 14 0x876187407140708276818761618581a485a3a1323280834081408130) = box29512_7_gram11_run0 :=
  box29512_7_gram11_run0_eq

def box29512_7_gram11 : Tree 12 := .close 14 0x876187407140708276818761618581a485a3a1323280834081408130
private theorem box29512_7_gram11_checked : box29512_7_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram11_run (by decide +kernel)

def box29512_7_gram9 : Tree 12 := .split 6 0xa2833280213085a4a2848374 0 8 (138790687257739) box29512_7_gram10 box29512_7_gram11
private theorem box29512_7_gram9_checked : box29512_7_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram9_run box29512_7_gram9_left_eq box29512_7_gram9_right_eq box29512_7_gram10_checked box29512_7_gram11_checked

private def box29512_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram8_right.bind (run row29512Orientation.signs 2 0xa784a284))).map Grid.toRows)
private def box29512_7_gram12_run0 : Option (Grid 12) := box29512_7_gram12_run0Rows.map Grid.ofRows
private theorem box29512_7_gram12_run0_eq : (box29512_7_gram8_right.bind (run row29512Orientation.signs 2 0xa784a284)) = box29512_7_gram12_run0 := by decide +kernel

private theorem box29512_7_gram12_run : box29512_7_gram8_right.bind (run row29512Orientation.signs 2 0xa784a284) = box29512_7_gram12_run0 :=
  box29512_7_gram12_run0_eq

private def box29512_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram12_run0 0 0 0 8 (138790687257739) false).map Grid.toRows)
private def box29512_7_gram12_left : Option (Grid 12) := box29512_7_gram12_leftRows.map Grid.ofRows
private theorem box29512_7_gram12_left_eq : splitChild? row29512Orientation.signs box29512_7_gram12_run0 0 0 0 8 (138790687257739) false = box29512_7_gram12_left := by decide +kernel

private def box29512_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram12_run0 0 0 0 8 (138790687257739) true).map Grid.toRows)
private def box29512_7_gram12_right : Option (Grid 12) := box29512_7_gram12_rightRows.map Grid.ofRows
private theorem box29512_7_gram12_right_eq : splitChild? row29512Orientation.signs box29512_7_gram12_run0 0 0 0 8 (138790687257739) true = box29512_7_gram12_right := by decide +kernel

private def box29512_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram12_left.bind (run row29512Orientation.signs 5 0xa8748721a78087408140))).map Grid.toRows)
private def box29512_7_gram13_run0 : Option (Grid 12) := box29512_7_gram13_run0Rows.map Grid.ofRows
private theorem box29512_7_gram13_run0_eq : (box29512_7_gram12_left.bind (run row29512Orientation.signs 5 0xa8748721a78087408140)) = box29512_7_gram13_run0 := by decide +kernel

private theorem box29512_7_gram13_run : box29512_7_gram12_left.bind (run row29512Orientation.signs 5 0xa8748721a78087408140) = box29512_7_gram13_run0 :=
  box29512_7_gram13_run0_eq

def box29512_7_gram13 : Tree 12 := .close 5 0xa8748721a78087408140
private theorem box29512_7_gram13_checked : box29512_7_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram13_run (by decide +kernel)

private def box29512_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram12_right.bind (run row29512Orientation.signs 11 0x40a880a4a084a041a184a1322130a283328083408140))).map Grid.toRows)
private def box29512_7_gram14_run0 : Option (Grid 12) := box29512_7_gram14_run0Rows.map Grid.ofRows
private theorem box29512_7_gram14_run0_eq : (box29512_7_gram12_right.bind (run row29512Orientation.signs 11 0x40a880a4a084a041a184a1322130a283328083408140)) = box29512_7_gram14_run0 := by decide +kernel

private theorem box29512_7_gram14_run : box29512_7_gram12_right.bind (run row29512Orientation.signs 11 0x40a880a4a084a041a184a1322130a283328083408140) = box29512_7_gram14_run0 :=
  box29512_7_gram14_run0_eq

def box29512_7_gram14 : Tree 12 := .close 11 0x40a880a4a084a041a184a1322130a283328083408140
private theorem box29512_7_gram14_checked : box29512_7_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram14_run (by decide +kernel)

def box29512_7_gram12 : Tree 12 := .split 2 0xa784a284 0 8 (138790687257739) box29512_7_gram13 box29512_7_gram14
private theorem box29512_7_gram12_checked : box29512_7_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram12_run box29512_7_gram12_left_eq box29512_7_gram12_right_eq box29512_7_gram13_checked box29512_7_gram14_checked

def box29512_7_gram8 : Tree 12 := .split 1 0x8130 4 8 (-137144582048528) box29512_7_gram9 box29512_7_gram12
private theorem box29512_7_gram8_checked : box29512_7_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram8_run box29512_7_gram8_left_eq box29512_7_gram8_right_eq box29512_7_gram9_checked box29512_7_gram12_checked

private def box29512_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram7_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_7_gram15_run0 : Option (Grid 12) := box29512_7_gram15_run0Rows.map Grid.ofRows
private theorem box29512_7_gram15_run0_eq : (box29512_7_gram7_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_7_gram15_run0 := by decide +kernel

private theorem box29512_7_gram15_run : box29512_7_gram7_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_7_gram15_run0 :=
  box29512_7_gram15_run0_eq

private def box29512_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram15_run0 0 0 4 8 (-137144582048528) false).map Grid.toRows)
private def box29512_7_gram15_left : Option (Grid 12) := box29512_7_gram15_leftRows.map Grid.ofRows
private theorem box29512_7_gram15_left_eq : splitChild? row29512Orientation.signs box29512_7_gram15_run0 0 0 4 8 (-137144582048528) false = box29512_7_gram15_left := by decide +kernel

private def box29512_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram15_run0 0 0 4 8 (-137144582048528) true).map Grid.toRows)
private def box29512_7_gram15_right : Option (Grid 12) := box29512_7_gram15_rightRows.map Grid.ofRows
private theorem box29512_7_gram15_right_eq : splitChild? row29512Orientation.signs box29512_7_gram15_run0 0 0 4 8 (-137144582048528) true = box29512_7_gram15_right := by decide +kernel

private def box29512_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram15_left.bind (run row29512Orientation.signs 8 0x21309740943085a4a284908494818140))).map Grid.toRows)
private def box29512_7_gram16_run0 : Option (Grid 12) := box29512_7_gram16_run0Rows.map Grid.ofRows
private theorem box29512_7_gram16_run0_eq : (box29512_7_gram15_left.bind (run row29512Orientation.signs 8 0x21309740943085a4a284908494818140)) = box29512_7_gram16_run0 := by decide +kernel

private theorem box29512_7_gram16_run : box29512_7_gram15_left.bind (run row29512Orientation.signs 8 0x21309740943085a4a284908494818140) = box29512_7_gram16_run0 :=
  box29512_7_gram16_run0_eq

private def box29512_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram16_run0 0 0 0 8 (184092476015230) false).map Grid.toRows)
private def box29512_7_gram16_left : Option (Grid 12) := box29512_7_gram16_leftRows.map Grid.ofRows
private theorem box29512_7_gram16_left_eq : splitChild? row29512Orientation.signs box29512_7_gram16_run0 0 0 0 8 (184092476015230) false = box29512_7_gram16_left := by decide +kernel

private def box29512_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram16_run0 0 0 0 8 (184092476015230) true).map Grid.toRows)
private def box29512_7_gram16_right : Option (Grid 12) := box29512_7_gram16_rightRows.map Grid.ofRows
private theorem box29512_7_gram16_right_eq : splitChild? row29512Orientation.signs box29512_7_gram16_run0 0 0 0 8 (184092476015230) true = box29512_7_gram16_right := by decide +kernel

private def box29512_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram16_left.bind (run row29512Orientation.signs 10 0x638581a4a13281302130632085a3a28332808340))).map Grid.toRows)
private def box29512_7_gram17_run0 : Option (Grid 12) := box29512_7_gram17_run0Rows.map Grid.ofRows
private theorem box29512_7_gram17_run0_eq : (box29512_7_gram16_left.bind (run row29512Orientation.signs 10 0x638581a4a13281302130632085a3a28332808340)) = box29512_7_gram17_run0 := by decide +kernel

private theorem box29512_7_gram17_run : box29512_7_gram16_left.bind (run row29512Orientation.signs 10 0x638581a4a13281302130632085a3a28332808340) = box29512_7_gram17_run0 :=
  box29512_7_gram17_run0_eq

private def box29512_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram17_run0 0 0 4 8 (-148744380106103) false).map Grid.toRows)
private def box29512_7_gram17_left : Option (Grid 12) := box29512_7_gram17_leftRows.map Grid.ofRows
private theorem box29512_7_gram17_left_eq : splitChild? row29512Orientation.signs box29512_7_gram17_run0 0 0 4 8 (-148744380106103) false = box29512_7_gram17_left := by decide +kernel

private def box29512_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram17_run0 0 0 4 8 (-148744380106103) true).map Grid.toRows)
private def box29512_7_gram17_right : Option (Grid 12) := box29512_7_gram17_rightRows.map Grid.ofRows
private theorem box29512_7_gram17_right_eq : splitChild? row29512Orientation.signs box29512_7_gram17_run0 0 0 4 8 (-148744380106103) true = box29512_7_gram17_right := by decide +kernel

private def box29512_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram17_left.bind (run row29512Orientation.signs 32 0xa165a184a6726172a740714021303210a0988194a98421837082879176818761a94197407140943091302130618581a48194a184908485a3a283708276329481328087408340))).map Grid.toRows)
private def box29512_7_gram18_run0 : Option (Grid 12) := box29512_7_gram18_run0Rows.map Grid.ofRows
private theorem box29512_7_gram18_run0_eq : (box29512_7_gram17_left.bind (run row29512Orientation.signs 32 0xa165a184a6726172a740714021303210a0988194a98421837082879176818761a94197407140943091302130618581a48194a184908485a3a283708276329481328087408340)) = box29512_7_gram18_run0 := by decide +kernel

private def box29512_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram18_run0.bind (run row29512Orientation.signs 3 0xa165a184a672))).map Grid.toRows)
private def box29512_7_gram18_run32 : Option (Grid 12) := box29512_7_gram18_run32Rows.map Grid.ofRows
private theorem box29512_7_gram18_run32_eq : (box29512_7_gram18_run0.bind (run row29512Orientation.signs 3 0xa165a184a672)) = box29512_7_gram18_run32 := by decide +kernel

private theorem box29512_7_gram18_run : box29512_7_gram17_left.bind (run row29512Orientation.signs 35 0xa165a184a6726172a740714021303210a0988194a98421837082879176818761a94197407140943091302130618581a48194a184908485a3a283708276329481328087408340) = box29512_7_gram18_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0xa165a184a6726172a740714021303210a0988194a98421837082879176818761a94197407140943091302130618581a48194a184908485a3a283708276329481328087408340 box29512_7_gram18_run0_eq (box29512_7_gram18_run32_eq)

def box29512_7_gram18 : Tree 12 := .close 35 0xa165a184a6726172a740714021303210a0988194a98421837082879176818761a94197407140943091302130618581a48194a184908485a3a283708276329481328087408340
private theorem box29512_7_gram18_checked : box29512_7_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram18_run (by decide +kernel)

private def box29512_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram17_right.bind (run row29512Orientation.signs 32 0x8761872176217140213061877186817661a5a68587a485a321837082a672876132a0a740a340a14071406185a08485a370828791768153818761a0416185a18476819740814061858194948181a4))).map Grid.toRows)
private def box29512_7_gram19_run0 : Option (Grid 12) := box29512_7_gram19_run0Rows.map Grid.ofRows
private theorem box29512_7_gram19_run0_eq : (box29512_7_gram17_right.bind (run row29512Orientation.signs 32 0x8761872176217140213061877186817661a5a68587a485a321837082a672876132a0a740a340a14071406185a08485a370828791768153818761a0416185a18476819740814061858194948181a4)) = box29512_7_gram19_run0 := by decide +kernel

private def box29512_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram19_run0.bind (run row29512Orientation.signs 7 0x8761872176217140213061877186))).map Grid.toRows)
private def box29512_7_gram19_run32 : Option (Grid 12) := box29512_7_gram19_run32Rows.map Grid.ofRows
private theorem box29512_7_gram19_run32_eq : (box29512_7_gram19_run0.bind (run row29512Orientation.signs 7 0x8761872176217140213061877186)) = box29512_7_gram19_run32 := by decide +kernel

private theorem box29512_7_gram19_run : box29512_7_gram17_right.bind (run row29512Orientation.signs 39 0x8761872176217140213061877186817661a5a68587a485a321837082a672876132a0a740a340a14071406185a08485a370828791768153818761a0416185a18476819740814061858194948181a4) = box29512_7_gram19_run32 :=
  run_from_eq row29512Orientation.signs 32 7 0x8761872176217140213061877186817661a5a68587a485a321837082a672876132a0a740a340a14071406185a08485a370828791768153818761a0416185a18476819740814061858194948181a4 box29512_7_gram19_run0_eq (box29512_7_gram19_run32_eq)

def box29512_7_gram19 : Tree 12 := .close 39 0x8761872176217140213061877186817661a5a68587a485a321837082a672876132a0a740a340a14071406185a08485a370828791768153818761a0416185a18476819740814061858194948181a4
private theorem box29512_7_gram19_checked : box29512_7_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram19_run (by decide +kernel)

def box29512_7_gram17 : Tree 12 := .split 10 0x638581a4a13281302130632085a3a28332808340 4 8 (-148744380106103) box29512_7_gram18 box29512_7_gram19
private theorem box29512_7_gram17_checked : box29512_7_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram17_run box29512_7_gram17_left_eq box29512_7_gram17_right_eq box29512_7_gram18_checked box29512_7_gram19_checked

private def box29512_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram16_right.bind (run row29512Orientation.signs 32 0x6074648360437082608264728032768163818671876142318721762142803280834071408430813021303210618585a32183814370828672803287917681538132809740834071409430913081302130632032106185908485a32183814370828032879132808740834081408320))).map Grid.toRows)
private def box29512_7_gram20_run0 : Option (Grid 12) := box29512_7_gram20_run0Rows.map Grid.ofRows
private theorem box29512_7_gram20_run0_eq : (box29512_7_gram16_right.bind (run row29512Orientation.signs 32 0x6074648360437082608264728032768163818671876142318721762142803280834071408430813021303210618585a32183814370828672803287917681538132809740834071409430913081302130632032106185908485a32183814370828032879132808740834081408320)) = box29512_7_gram20_run0 := by decide +kernel

private def box29512_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram20_run0.bind (run row29512Orientation.signs 23 0x60746483604370826082647280327681638186718761423187217621428032808340714084308130213032106185))).map Grid.toRows)
private def box29512_7_gram20_run32 : Option (Grid 12) := box29512_7_gram20_run32Rows.map Grid.ofRows
private theorem box29512_7_gram20_run32_eq : (box29512_7_gram20_run0.bind (run row29512Orientation.signs 23 0x60746483604370826082647280327681638186718761423187217621428032808340714084308130213032106185)) = box29512_7_gram20_run32 := by decide +kernel

private theorem box29512_7_gram20_run : box29512_7_gram16_right.bind (run row29512Orientation.signs 55 0x6074648360437082608264728032768163818671876142318721762142803280834071408430813021303210618585a32183814370828672803287917681538132809740834071409430913081302130632032106185908485a32183814370828032879132808740834081408320) = box29512_7_gram20_run32 :=
  run_from_eq row29512Orientation.signs 32 23 0x6074648360437082608264728032768163818671876142318721762142803280834071408430813021303210618585a32183814370828672803287917681538132809740834071409430913081302130632032106185908485a32183814370828032879132808740834081408320 box29512_7_gram20_run0_eq (box29512_7_gram20_run32_eq)

def box29512_7_gram20 : Tree 12 := .close 55 0x6074648360437082608264728032768163818671876142318721762142803280834071408430813021303210618585a32183814370828672803287917681538132809740834071409430913081302130632032106185908485a32183814370828032879132808740834081408320
private theorem box29512_7_gram20_checked : box29512_7_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram20_run (by decide +kernel)

def box29512_7_gram16 : Tree 12 := .split 8 0x21309740943085a4a284908494818140 0 8 (184092476015230) box29512_7_gram17 box29512_7_gram20
private theorem box29512_7_gram16_checked : box29512_7_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram16_run box29512_7_gram16_left_eq box29512_7_gram16_right_eq box29512_7_gram17_checked box29512_7_gram20_checked

private theorem box29512_7_gram21_run : box29512_7_gram15_right.bind (run row29512Orientation.signs 0 0x0) = box29512_7_gram15_right :=
  run_from_zero row29512Orientation.signs 0 box29512_7_gram15_right

private def box29512_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram15_right 0 0 0 8 (184092476015230) false).map Grid.toRows)
private def box29512_7_gram21_left : Option (Grid 12) := box29512_7_gram21_leftRows.map Grid.ofRows
private theorem box29512_7_gram21_left_eq : splitChild? row29512Orientation.signs box29512_7_gram15_right 0 0 0 8 (184092476015230) false = box29512_7_gram21_left := by decide +kernel

private def box29512_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram15_right 0 0 0 8 (184092476015230) true).map Grid.toRows)
private def box29512_7_gram21_right : Option (Grid 12) := box29512_7_gram21_rightRows.map Grid.ofRows
private theorem box29512_7_gram21_right_eq : splitChild? row29512Orientation.signs box29512_7_gram15_right 0 0 0 8 (184092476015230) true = box29512_7_gram21_right := by decide +kernel

private def box29512_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram21_left.bind (run row29512Orientation.signs 7 0xa2832130a2844280328083408130))).map Grid.toRows)
private def box29512_7_gram22_run0 : Option (Grid 12) := box29512_7_gram22_run0Rows.map Grid.ofRows
private theorem box29512_7_gram22_run0_eq : (box29512_7_gram21_left.bind (run row29512Orientation.signs 7 0xa2832130a2844280328083408130)) = box29512_7_gram22_run0 := by decide +kernel

private theorem box29512_7_gram22_run : box29512_7_gram21_left.bind (run row29512Orientation.signs 7 0xa2832130a2844280328083408130) = box29512_7_gram22_run0 :=
  box29512_7_gram22_run0_eq

private def box29512_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram22_run0 0 0 4 8 (-125544783990953) false).map Grid.toRows)
private def box29512_7_gram22_left : Option (Grid 12) := box29512_7_gram22_leftRows.map Grid.ofRows
private theorem box29512_7_gram22_left_eq : splitChild? row29512Orientation.signs box29512_7_gram22_run0 0 0 4 8 (-125544783990953) false = box29512_7_gram22_left := by decide +kernel

private def box29512_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram22_run0 0 0 4 8 (-125544783990953) true).map Grid.toRows)
private def box29512_7_gram22_right : Option (Grid 12) := box29512_7_gram22_rightRows.map Grid.ofRows
private theorem box29512_7_gram22_right_eq : splitChild? row29512Orientation.signs box29512_7_gram22_run0 0 0 4 8 (-125544783990953) true = box29512_7_gram22_right := by decide +kernel

private def box29512_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram22_left.bind (run row29512Orientation.signs 32 0x80748764708264728762768164818671876142a0874061a5a68587a4a67264727681a740a1406185a08485a3a283a341a04161a585a481a4a184a1324280874083408140))).map Grid.toRows)
private def box29512_7_gram23_run0 : Option (Grid 12) := box29512_7_gram23_run0Rows.map Grid.ofRows
private theorem box29512_7_gram23_run0_eq : (box29512_7_gram22_left.bind (run row29512Orientation.signs 32 0x80748764708264728762768164818671876142a0874061a5a68587a4a67264727681a740a1406185a08485a3a283a341a04161a585a481a4a184a1324280874083408140)) = box29512_7_gram23_run0 := by decide +kernel

private def box29512_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram23_run0.bind (run row29512Orientation.signs 2 0x80748764))).map Grid.toRows)
private def box29512_7_gram23_run32 : Option (Grid 12) := box29512_7_gram23_run32Rows.map Grid.ofRows
private theorem box29512_7_gram23_run32_eq : (box29512_7_gram23_run0.bind (run row29512Orientation.signs 2 0x80748764)) = box29512_7_gram23_run32 := by decide +kernel

private theorem box29512_7_gram23_run : box29512_7_gram22_left.bind (run row29512Orientation.signs 34 0x80748764708264728762768164818671876142a0874061a5a68587a4a67264727681a740a1406185a08485a3a283a341a04161a585a481a4a184a1324280874083408140) = box29512_7_gram23_run32 :=
  run_from_eq row29512Orientation.signs 32 2 0x80748764708264728762768164818671876142a0874061a5a68587a4a67264727681a740a1406185a08485a3a283a341a04161a585a481a4a184a1324280874083408140 box29512_7_gram23_run0_eq (box29512_7_gram23_run32_eq)

def box29512_7_gram23 : Tree 12 := .close 34 0x80748764708264728762768164818671876142a0874061a5a68587a4a67264727681a740a1406185a08485a3a283a341a04161a585a481a4a184a1324280874083408140
private theorem box29512_7_gram23_checked : box29512_7_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram23_run (by decide +kernel)

private def box29512_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram22_right.bind (run row29512Orientation.signs 32 0x86718741718661a5a165a653a67263a7a263a6536381534163a761a554a3a65363a76381a651534163a060a761a554a37681a6516187618585a3874087a4a28354a1a740a340a14061a585a4a084a041632081a4a184a132328083408140))).map Grid.toRows)
private def box29512_7_gram24_run0 : Option (Grid 12) := box29512_7_gram24_run0Rows.map Grid.ofRows
private theorem box29512_7_gram24_run0_eq : (box29512_7_gram22_right.bind (run row29512Orientation.signs 32 0x86718741718661a5a165a653a67263a7a263a6536381534163a761a554a3a65363a76381a651534163a060a761a554a37681a6516187618585a3874087a4a28354a1a740a340a14061a585a4a084a041632081a4a184a132328083408140)) = box29512_7_gram24_run0 := by decide +kernel

private def box29512_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram24_run0.bind (run row29512Orientation.signs 15 0x86718741718661a5a165a653a67263a7a263a6536381534163a761a554a3))).map Grid.toRows)
private def box29512_7_gram24_run32 : Option (Grid 12) := box29512_7_gram24_run32Rows.map Grid.ofRows
private theorem box29512_7_gram24_run32_eq : (box29512_7_gram24_run0.bind (run row29512Orientation.signs 15 0x86718741718661a5a165a653a67263a7a263a6536381534163a761a554a3)) = box29512_7_gram24_run32 := by decide +kernel

private theorem box29512_7_gram24_run : box29512_7_gram22_right.bind (run row29512Orientation.signs 47 0x86718741718661a5a165a653a67263a7a263a6536381534163a761a554a3a65363a76381a651534163a060a761a554a37681a6516187618585a3874087a4a28354a1a740a340a14061a585a4a084a041632081a4a184a132328083408140) = box29512_7_gram24_run32 :=
  run_from_eq row29512Orientation.signs 32 15 0x86718741718661a5a165a653a67263a7a263a6536381534163a761a554a3a65363a76381a651534163a060a761a554a37681a6516187618585a3874087a4a28354a1a740a340a14061a585a4a084a041632081a4a184a132328083408140 box29512_7_gram24_run0_eq (box29512_7_gram24_run32_eq)

def box29512_7_gram24 : Tree 12 := .close 47 0x86718741718661a5a165a653a67263a7a263a6536381534163a761a554a3a65363a76381a651534163a060a761a554a37681a6516187618585a3874087a4a28354a1a740a340a14061a585a4a084a041632081a4a184a132328083408140
private theorem box29512_7_gram24_checked : box29512_7_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram24_run (by decide +kernel)

def box29512_7_gram22 : Tree 12 := .split 7 0xa2832130a2844280328083408130 4 8 (-125544783990953) box29512_7_gram23 box29512_7_gram24
private theorem box29512_7_gram22_checked : box29512_7_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram22_run box29512_7_gram22_left_eq box29512_7_gram22_right_eq box29512_7_gram23_checked box29512_7_gram24_checked

private def box29512_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram21_right.bind (run row29512Orientation.signs 5 0xa2842130328083408320))).map Grid.toRows)
private def box29512_7_gram25_run0 : Option (Grid 12) := box29512_7_gram25_run0Rows.map Grid.ofRows
private theorem box29512_7_gram25_run0_eq : (box29512_7_gram21_right.bind (run row29512Orientation.signs 5 0xa2842130328083408320)) = box29512_7_gram25_run0 := by decide +kernel

private theorem box29512_7_gram25_run : box29512_7_gram21_right.bind (run row29512Orientation.signs 5 0xa2842130328083408320) = box29512_7_gram25_run0 :=
  box29512_7_gram25_run0_eq

private def box29512_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram25_run0 0 0 4 8 (-125544783990953) false).map Grid.toRows)
private def box29512_7_gram25_left : Option (Grid 12) := box29512_7_gram25_leftRows.map Grid.ofRows
private theorem box29512_7_gram25_left_eq : splitChild? row29512Orientation.signs box29512_7_gram25_run0 0 0 4 8 (-125544783990953) false = box29512_7_gram25_left := by decide +kernel

private def box29512_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram25_run0 0 0 4 8 (-125544783990953) true).map Grid.toRows)
private def box29512_7_gram25_right : Option (Grid 12) := box29512_7_gram25_rightRows.map Grid.ofRows
private theorem box29512_7_gram25_right_eq : splitChild? row29512Orientation.signs box29512_7_gram25_run0 0 0 4 8 (-125544783990953) true = box29512_7_gram25_right := by decide +kernel

private def box29512_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram25_left.bind (run row29512Orientation.signs 6 0x8532a13252a3a28387408340))).map Grid.toRows)
private def box29512_7_gram26_run0 : Option (Grid 12) := box29512_7_gram26_run0Rows.map Grid.ofRows
private theorem box29512_7_gram26_run0_eq : (box29512_7_gram25_left.bind (run row29512Orientation.signs 6 0x8532a13252a3a28387408340)) = box29512_7_gram26_run0 := by decide +kernel

private theorem box29512_7_gram26_run : box29512_7_gram25_left.bind (run row29512Orientation.signs 6 0x8532a13252a3a28387408340) = box29512_7_gram26_run0 :=
  box29512_7_gram26_run0_eq

private def box29512_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram26_run0 0 0 0 8 (195417923204603) false).map Grid.toRows)
private def box29512_7_gram26_left : Option (Grid 12) := box29512_7_gram26_leftRows.map Grid.ofRows
private theorem box29512_7_gram26_left_eq : splitChild? row29512Orientation.signs box29512_7_gram26_run0 0 0 0 8 (195417923204603) false = box29512_7_gram26_left := by decide +kernel

private def box29512_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram26_run0 0 0 0 8 (195417923204603) true).map Grid.toRows)
private def box29512_7_gram26_right : Option (Grid 12) := box29512_7_gram26_rightRows.map Grid.ofRows
private theorem box29512_7_gram26_right_eq : splitChild? row29512Orientation.signs box29512_7_gram26_run0 0 0 0 8 (195417923204603) true = box29512_7_gram26_right := by decide +kernel

private def box29512_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram26_left.bind (run row29512Orientation.signs 24 0xa165a6726172a740a1407140a0847082768187212130a098618585a3a28321839083a932879192813280834081408130))).map Grid.toRows)
private def box29512_7_gram27_run0 : Option (Grid 12) := box29512_7_gram27_run0Rows.map Grid.ofRows
private theorem box29512_7_gram27_run0_eq : (box29512_7_gram26_left.bind (run row29512Orientation.signs 24 0xa165a6726172a740a1407140a0847082768187212130a098618585a3a28321839083a932879192813280834081408130)) = box29512_7_gram27_run0 := by decide +kernel

private theorem box29512_7_gram27_run : box29512_7_gram26_left.bind (run row29512Orientation.signs 24 0xa165a6726172a740a1407140a0847082768187212130a098618585a3a28321839083a932879192813280834081408130) = box29512_7_gram27_run0 :=
  box29512_7_gram27_run0_eq

def box29512_7_gram27 : Tree 12 := .close 24 0xa165a6726172a740a1407140a0847082768187212130a098618585a3a28321839083a932879192813280834081408130
private theorem box29512_7_gram27_checked : box29512_7_gram27.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram27_run (by decide +kernel)

private def box29512_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram26_right.bind (run row29512Orientation.signs 2 0x80438320))).map Grid.toRows)
private def box29512_7_gram28_run0 : Option (Grid 12) := box29512_7_gram28_run0Rows.map Grid.ofRows
private theorem box29512_7_gram28_run0_eq : (box29512_7_gram26_right.bind (run row29512Orientation.signs 2 0x80438320)) = box29512_7_gram28_run0 := by decide +kernel

private theorem box29512_7_gram28_run : box29512_7_gram26_right.bind (run row29512Orientation.signs 2 0x80438320) = box29512_7_gram28_run0 :=
  box29512_7_gram28_run0_eq

def box29512_7_gram28 : Tree 12 := .close 2 0x80438320
private theorem box29512_7_gram28_checked : box29512_7_gram28.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram28_run (by decide +kernel)

def box29512_7_gram26 : Tree 12 := .split 6 0x8532a13252a3a28387408340 0 8 (195417923204603) box29512_7_gram27 box29512_7_gram28
private theorem box29512_7_gram26_checked : box29512_7_gram26.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram26_run box29512_7_gram26_left_eq box29512_7_gram26_right_eq box29512_7_gram27_checked box29512_7_gram28_checked

private def box29512_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram25_right.bind (run row29512Orientation.signs 2 0xa283a284))).map Grid.toRows)
private def box29512_7_gram29_run0 : Option (Grid 12) := box29512_7_gram29_run0Rows.map Grid.ofRows
private theorem box29512_7_gram29_run0_eq : (box29512_7_gram25_right.bind (run row29512Orientation.signs 2 0xa283a284)) = box29512_7_gram29_run0 := by decide +kernel

private theorem box29512_7_gram29_run : box29512_7_gram25_right.bind (run row29512Orientation.signs 2 0xa283a284) = box29512_7_gram29_run0 :=
  box29512_7_gram29_run0_eq

private def box29512_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram29_run0 0 0 0 8 (195417923204603) false).map Grid.toRows)
private def box29512_7_gram29_left : Option (Grid 12) := box29512_7_gram29_leftRows.map Grid.ofRows
private theorem box29512_7_gram29_left_eq : splitChild? row29512Orientation.signs box29512_7_gram29_run0 0 0 0 8 (195417923204603) false = box29512_7_gram29_left := by decide +kernel

private def box29512_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram29_run0 0 0 0 8 (195417923204603) true).map Grid.toRows)
private def box29512_7_gram29_right : Option (Grid 12) := box29512_7_gram29_rightRows.map Grid.ofRows
private theorem box29512_7_gram29_right_eq : splitChild? row29512Orientation.signs box29512_7_gram29_run0 0 0 0 8 (195417923204603) true = box29512_7_gram29_right := by decide +kernel

private def box29512_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram29_left.bind (run row29512Orientation.signs 32 0x8310817661a5a165a68476846184867276816481876161a5a68476816481a65161a5a68461846481a140a68561856184a08485a364727681a341a041874061a5a18487428532a13242803280834081408130))).map Grid.toRows)
private def box29512_7_gram30_run0 : Option (Grid 12) := box29512_7_gram30_run0Rows.map Grid.ofRows
private theorem box29512_7_gram30_run0_eq : (box29512_7_gram29_left.bind (run row29512Orientation.signs 32 0x8310817661a5a165a68476846184867276816481876161a5a68476816481a65161a5a68461846481a140a68561856184a08485a364727681a341a041874061a5a18487428532a13242803280834081408130)) = box29512_7_gram30_run0 := by decide +kernel

private def box29512_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram30_run0.bind (run row29512Orientation.signs 9 0x8310817661a5a165a6847684618486727681))).map Grid.toRows)
private def box29512_7_gram30_run32 : Option (Grid 12) := box29512_7_gram30_run32Rows.map Grid.ofRows
private theorem box29512_7_gram30_run32_eq : (box29512_7_gram30_run0.bind (run row29512Orientation.signs 9 0x8310817661a5a165a6847684618486727681)) = box29512_7_gram30_run32 := by decide +kernel

private theorem box29512_7_gram30_run : box29512_7_gram29_left.bind (run row29512Orientation.signs 41 0x8310817661a5a165a68476846184867276816481876161a5a68476816481a65161a5a68461846481a140a68561856184a08485a364727681a341a041874061a5a18487428532a13242803280834081408130) = box29512_7_gram30_run32 :=
  run_from_eq row29512Orientation.signs 32 9 0x8310817661a5a165a68476846184867276816481876161a5a68476816481a65161a5a68461846481a140a68561856184a08485a364727681a341a041874061a5a18487428532a13242803280834081408130 box29512_7_gram30_run0_eq (box29512_7_gram30_run32_eq)

def box29512_7_gram30 : Tree 12 := .close 41 0x8310817661a5a165a68476846184867276816481876161a5a68476816481a65161a5a68461846481a140a68561856184a08485a364727681a341a041874061a5a18487428532a13242803280834081408130
private theorem box29512_7_gram30_checked : box29512_7_gram30.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box29512_7_gram30_run (by decide +kernel)

private def box29512_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram29_right.bind (run row29512Orientation.signs 32 0x70657584607485a350a37082608254a1648186716071507187617561a341704160418721762160217140648775867186817661a5a165a6848374708286726172756276816481526187217340714021303210648761a552837082a6728672617276818721a740a1407140213032106185a784a08470826472a04142318721213061a5a685a18485a3a28321838532a1328791328087408340814081308320))).map Grid.toRows)
private def box29512_7_gram31_run0 : Option (Grid 12) := box29512_7_gram31_run0Rows.map Grid.ofRows
private theorem box29512_7_gram31_run0_eq : (box29512_7_gram29_right.bind (run row29512Orientation.signs 32 0x70657584607485a350a37082608254a1648186716071507187617561a341704160418721762160217140648775867186817661a5a165a6848374708286726172756276816481526187217340714021303210648761a552837082a6728672617276818721a740a1407140213032106185a784a08470826472a04142318721213061a5a685a18485a3a28321838532a1328791328087408340814081308320)) = box29512_7_gram31_run0 := by decide +kernel

private def box29512_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram31_run0.bind (run row29512Orientation.signs 32 0x70657584607485a350a37082608254a1648186716071507187617561a341704160418721762160217140648775867186817661a5a165a6848374708286726172756276816481526187217340714021303210648761a552837082a6728672))).map Grid.toRows)
private def box29512_7_gram31_run32 : Option (Grid 12) := box29512_7_gram31_run32Rows.map Grid.ofRows
private theorem box29512_7_gram31_run32_eq : (box29512_7_gram31_run0.bind (run row29512Orientation.signs 32 0x70657584607485a350a37082608254a1648186716071507187617561a341704160418721762160217140648775867186817661a5a165a6848374708286726172756276816481526187217340714021303210648761a552837082a6728672)) = box29512_7_gram31_run32 := by decide +kernel

private def box29512_7_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_gram31_run32.bind (run row29512Orientation.signs 15 0x70657584607485a350a37082608254a1648186716071507187617561a341))).map Grid.toRows)
private def box29512_7_gram31_run64 : Option (Grid 12) := box29512_7_gram31_run64Rows.map Grid.ofRows
private theorem box29512_7_gram31_run64_eq : (box29512_7_gram31_run32.bind (run row29512Orientation.signs 15 0x70657584607485a350a37082608254a1648186716071507187617561a341)) = box29512_7_gram31_run64 := by decide +kernel

private theorem box29512_7_gram31_run : box29512_7_gram29_right.bind (run row29512Orientation.signs 79 0x70657584607485a350a37082608254a1648186716071507187617561a341704160418721762160217140648775867186817661a5a165a6848374708286726172756276816481526187217340714021303210648761a552837082a6728672617276818721a740a1407140213032106185a784a08470826472a04142318721213061a5a685a18485a3a28321838532a1328791328087408340814081308320) = box29512_7_gram31_run64 :=
  run_from_eq row29512Orientation.signs 32 47 0x70657584607485a350a37082608254a1648186716071507187617561a341704160418721762160217140648775867186817661a5a165a6848374708286726172756276816481526187217340714021303210648761a552837082a6728672617276818721a740a1407140213032106185a784a08470826472a04142318721213061a5a685a18485a3a28321838532a1328791328087408340814081308320 box29512_7_gram31_run0_eq (run_from_eq row29512Orientation.signs 32 15 0x70657584607485a350a37082608254a1648186716071507187617561a341704160418721762160217140648775867186817661a5a165a6848374708286726172756276816481526187217340714021303210648761a552837082a6728672 box29512_7_gram31_run32_eq (box29512_7_gram31_run64_eq))

def box29512_7_gram31 : Tree 12 := .close 79 0x70657584607485a350a37082608254a1648186716071507187617561a341704160418721762160217140648775867186817661a5a165a6848374708286726172756276816481526187217340714021303210648761a552837082a6728672617276818721a740a1407140213032106185a784a08470826472a04142318721213061a5a685a18485a3a28321838532a1328791328087408340814081308320
private theorem box29512_7_gram31_checked : box29512_7_gram31.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box29512_7_gram31_run (by decide +kernel)

def box29512_7_gram29 : Tree 12 := .split 2 0xa283a284 0 8 (195417923204603) box29512_7_gram30 box29512_7_gram31
private theorem box29512_7_gram29_checked : box29512_7_gram29.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram29_run box29512_7_gram29_left_eq box29512_7_gram29_right_eq box29512_7_gram30_checked box29512_7_gram31_checked

def box29512_7_gram25 : Tree 12 := .split 5 0xa2842130328083408320 4 8 (-125544783990953) box29512_7_gram26 box29512_7_gram29
private theorem box29512_7_gram25_checked : box29512_7_gram25.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram25_run box29512_7_gram25_left_eq box29512_7_gram25_right_eq box29512_7_gram26_checked box29512_7_gram29_checked

def box29512_7_gram21 : Tree 12 := .split 0 0x0 0 8 (184092476015230) box29512_7_gram22 box29512_7_gram25
private theorem box29512_7_gram21_checked : box29512_7_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram21_run box29512_7_gram21_left_eq box29512_7_gram21_right_eq box29512_7_gram22_checked box29512_7_gram25_checked

def box29512_7_gram15 : Tree 12 := .split 1 0x8320 4 8 (-137144582048528) box29512_7_gram16 box29512_7_gram21
private theorem box29512_7_gram15_checked : box29512_7_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram15_run box29512_7_gram15_left_eq box29512_7_gram15_right_eq box29512_7_gram16_checked box29512_7_gram21_checked

def box29512_7_gram7 : Tree 12 := .split 1 0x8374 0 8 (161441581636485) box29512_7_gram8 box29512_7_gram15
private theorem box29512_7_gram7_checked : box29512_7_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram7_run box29512_7_gram7_left_eq box29512_7_gram7_right_eq box29512_7_gram8_checked box29512_7_gram15_checked

def box29512_7_gram5 : Tree 12 := .split 0 0x0 4 8 (-160344178163677) box29512_7_gram6 box29512_7_gram7
private theorem box29512_7_gram5_checked : box29512_7_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_7_gram5_run box29512_7_gram5_left_eq box29512_7_gram5_right_eq box29512_7_gram6_checked box29512_7_gram7_checked

def box29512_7_gram1 : Tree 12 := .split 0 0x0 0 8 (116139792878994) box29512_7_gram2 box29512_7_gram5
theorem box29512_7_gram1_checked : box29512_7_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_7_gram1_run box29512_7_gram1_left_eq box29512_7_gram1_right_eq box29512_7_gram2_checked box29512_7_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

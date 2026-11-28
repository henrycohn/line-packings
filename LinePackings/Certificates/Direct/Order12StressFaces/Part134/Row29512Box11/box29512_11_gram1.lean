module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.Bounds

/-! # Gram checks for row 29512 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_11_gram1_run : box29512_11_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram0_left

private def box29512_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram0_left 0 0 0 8 (118922601472234) false).map Grid.toRows)
private def box29512_11_gram1_left : Option (Grid 12) := box29512_11_gram1_leftRows.map Grid.ofRows
private theorem box29512_11_gram1_left_eq : splitChild? row29512Orientation.signs box29512_11_gram0_left 0 0 0 8 (118922601472234) false = box29512_11_gram1_left := by decide +kernel

private def box29512_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram0_left 0 0 0 8 (118922601472234) true).map Grid.toRows)
private def box29512_11_gram1_right : Option (Grid 12) := box29512_11_gram1_rightRows.map Grid.ofRows
private theorem box29512_11_gram1_right_eq : splitChild? row29512Orientation.signs box29512_11_gram0_left 0 0 0 8 (118922601472234) true = box29512_11_gram1_right := by decide +kernel

private theorem box29512_11_gram2_run : box29512_11_gram1_left.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram1_left :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram1_left

private def box29512_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram1_left 0 0 4 8 (-162539828117555) false).map Grid.toRows)
private def box29512_11_gram2_left : Option (Grid 12) := box29512_11_gram2_leftRows.map Grid.ofRows
private theorem box29512_11_gram2_left_eq : splitChild? row29512Orientation.signs box29512_11_gram1_left 0 0 4 8 (-162539828117555) false = box29512_11_gram2_left := by decide +kernel

private def box29512_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram1_left 0 0 4 8 (-162539828117555) true).map Grid.toRows)
private def box29512_11_gram2_right : Option (Grid 12) := box29512_11_gram2_rightRows.map Grid.ofRows
private theorem box29512_11_gram2_right_eq : splitChild? row29512Orientation.signs box29512_11_gram1_left 0 0 4 8 (-162539828117555) true = box29512_11_gram2_right := by decide +kernel

private def box29512_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram2_left.bind (run row29512Orientation.signs 15 0xa870a74087408430872070a8a087a784874083408430a09887a483748043))).map Grid.toRows)
private def box29512_11_gram3_run0 : Option (Grid 12) := box29512_11_gram3_run0Rows.map Grid.ofRows
private theorem box29512_11_gram3_run0_eq : (box29512_11_gram2_left.bind (run row29512Orientation.signs 15 0xa870a74087408430872070a8a087a784874083408430a09887a483748043)) = box29512_11_gram3_run0 := by decide +kernel

private theorem box29512_11_gram3_run : box29512_11_gram2_left.bind (run row29512Orientation.signs 15 0xa870a74087408430872070a8a087a784874083408430a09887a483748043) = box29512_11_gram3_run0 :=
  box29512_11_gram3_run0_eq

def box29512_11_gram3 : Tree 12 := .close 15 0xa870a74087408430872070a8a087a784874083408430a09887a483748043
private theorem box29512_11_gram3_checked : box29512_11_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram3_run (by decide +kernel)

private def box29512_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram2_right.bind (run row29512Orientation.signs 2 0x834081a4))).map Grid.toRows)
private def box29512_11_gram4_run0 : Option (Grid 12) := box29512_11_gram4_run0Rows.map Grid.ofRows
private theorem box29512_11_gram4_run0_eq : (box29512_11_gram2_right.bind (run row29512Orientation.signs 2 0x834081a4)) = box29512_11_gram4_run0 := by decide +kernel

private theorem box29512_11_gram4_run : box29512_11_gram2_right.bind (run row29512Orientation.signs 2 0x834081a4) = box29512_11_gram4_run0 :=
  box29512_11_gram4_run0_eq

private def box29512_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram4_run0 0 0 0 8 (77018873349947) false).map Grid.toRows)
private def box29512_11_gram4_left : Option (Grid 12) := box29512_11_gram4_leftRows.map Grid.ofRows
private theorem box29512_11_gram4_left_eq : splitChild? row29512Orientation.signs box29512_11_gram4_run0 0 0 0 8 (77018873349947) false = box29512_11_gram4_left := by decide +kernel

private def box29512_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram4_run0 0 0 0 8 (77018873349947) true).map Grid.toRows)
private def box29512_11_gram4_right : Option (Grid 12) := box29512_11_gram4_rightRows.map Grid.ofRows
private theorem box29512_11_gram4_right_eq : splitChild? row29512Orientation.signs box29512_11_gram4_run0 0 0 0 8 (77018873349947) true = box29512_11_gram4_right := by decide +kernel

private def box29512_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720))).map Grid.toRows)
private def box29512_11_gram5_run0 : Option (Grid 12) := box29512_11_gram5_run0Rows.map Grid.ofRows
private theorem box29512_11_gram5_run0_eq : (box29512_11_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720)) = box29512_11_gram5_run0 := by decide +kernel

private theorem box29512_11_gram5_run : box29512_11_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720) = box29512_11_gram5_run0 :=
  box29512_11_gram5_run0_eq

def box29512_11_gram5 : Tree 12 := .close 3 0x847087408720
private theorem box29512_11_gram5_checked : box29512_11_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram5_run (by decide +kernel)

private def box29512_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram4_right.bind (run row29512Orientation.signs 6 0xa098a7848791814081308720))).map Grid.toRows)
private def box29512_11_gram6_run0 : Option (Grid 12) := box29512_11_gram6_run0Rows.map Grid.ofRows
private theorem box29512_11_gram6_run0_eq : (box29512_11_gram4_right.bind (run row29512Orientation.signs 6 0xa098a7848791814081308720)) = box29512_11_gram6_run0 := by decide +kernel

private theorem box29512_11_gram6_run : box29512_11_gram4_right.bind (run row29512Orientation.signs 6 0xa098a7848791814081308720) = box29512_11_gram6_run0 :=
  box29512_11_gram6_run0_eq

private def box29512_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram6_run0 0 0 4 8 (-139699185165479) false).map Grid.toRows)
private def box29512_11_gram6_left : Option (Grid 12) := box29512_11_gram6_leftRows.map Grid.ofRows
private theorem box29512_11_gram6_left_eq : splitChild? row29512Orientation.signs box29512_11_gram6_run0 0 0 4 8 (-139699185165479) false = box29512_11_gram6_left := by decide +kernel

private def box29512_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram6_run0 0 0 4 8 (-139699185165479) true).map Grid.toRows)
private def box29512_11_gram6_right : Option (Grid 12) := box29512_11_gram6_rightRows.map Grid.ofRows
private theorem box29512_11_gram6_right_eq : splitChild? row29512Orientation.signs box29512_11_gram6_run0 0 0 4 8 (-139699185165479) true = box29512_11_gram6_right := by decide +kernel

private def box29512_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram6_left.bind (run row29512Orientation.signs 3 0xa874a7808740))).map Grid.toRows)
private def box29512_11_gram7_run0 : Option (Grid 12) := box29512_11_gram7_run0Rows.map Grid.ofRows
private theorem box29512_11_gram7_run0_eq : (box29512_11_gram6_left.bind (run row29512Orientation.signs 3 0xa874a7808740)) = box29512_11_gram7_run0 := by decide +kernel

private theorem box29512_11_gram7_run : box29512_11_gram6_left.bind (run row29512Orientation.signs 3 0xa874a7808740) = box29512_11_gram7_run0 :=
  box29512_11_gram7_run0_eq

def box29512_11_gram7 : Tree 12 := .close 3 0xa874a7808740
private theorem box29512_11_gram7_checked : box29512_11_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram7_run (by decide +kernel)

private def box29512_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram6_right.bind (run row29512Orientation.signs 3 0xa874a7808740))).map Grid.toRows)
private def box29512_11_gram8_run0 : Option (Grid 12) := box29512_11_gram8_run0Rows.map Grid.ofRows
private theorem box29512_11_gram8_run0_eq : (box29512_11_gram6_right.bind (run row29512Orientation.signs 3 0xa874a7808740)) = box29512_11_gram8_run0 := by decide +kernel

private theorem box29512_11_gram8_run : box29512_11_gram6_right.bind (run row29512Orientation.signs 3 0xa874a7808740) = box29512_11_gram8_run0 :=
  box29512_11_gram8_run0_eq

def box29512_11_gram8 : Tree 12 := .close 3 0xa874a7808740
private theorem box29512_11_gram8_checked : box29512_11_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram8_run (by decide +kernel)

def box29512_11_gram6 : Tree 12 := .split 6 0xa098a7848791814081308720 4 8 (-139699185165479) box29512_11_gram7 box29512_11_gram8
private theorem box29512_11_gram6_checked : box29512_11_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram6_run box29512_11_gram6_left_eq box29512_11_gram6_right_eq box29512_11_gram7_checked box29512_11_gram8_checked

def box29512_11_gram4 : Tree 12 := .split 2 0x834081a4 0 8 (77018873349947) box29512_11_gram5 box29512_11_gram6
private theorem box29512_11_gram4_checked : box29512_11_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram4_run box29512_11_gram4_left_eq box29512_11_gram4_right_eq box29512_11_gram5_checked box29512_11_gram6_checked

def box29512_11_gram2 : Tree 12 := .split 0 0x0 4 8 (-162539828117555) box29512_11_gram3 box29512_11_gram4
private theorem box29512_11_gram2_checked : box29512_11_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram2_run box29512_11_gram2_left_eq box29512_11_gram2_right_eq box29512_11_gram3_checked box29512_11_gram4_checked

private theorem box29512_11_gram9_run : box29512_11_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram1_right

private def box29512_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram1_right 0 0 4 8 (-162539828117555) false).map Grid.toRows)
private def box29512_11_gram9_left : Option (Grid 12) := box29512_11_gram9_leftRows.map Grid.ofRows
private theorem box29512_11_gram9_left_eq : splitChild? row29512Orientation.signs box29512_11_gram1_right 0 0 4 8 (-162539828117555) false = box29512_11_gram9_left := by decide +kernel

private def box29512_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram1_right 0 0 4 8 (-162539828117555) true).map Grid.toRows)
private def box29512_11_gram9_right : Option (Grid 12) := box29512_11_gram9_rightRows.map Grid.ofRows
private theorem box29512_11_gram9_right_eq : splitChild? row29512Orientation.signs box29512_11_gram1_right 0 0 4 8 (-162539828117555) true = box29512_11_gram9_right := by decide +kernel

private def box29512_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram9_left.bind (run row29512Orientation.signs 32 0x836583746374734064b963b96498b49785a3978394837082867280329681768196718761618581a48374a17461837632327097407340714063858794b394819485a3948370828032639887a4a784908483748740))).map Grid.toRows)
private def box29512_11_gram10_run0 : Option (Grid 12) := box29512_11_gram10_run0Rows.map Grid.ofRows
private theorem box29512_11_gram10_run0_eq : (box29512_11_gram9_left.bind (run row29512Orientation.signs 32 0x836583746374734064b963b96498b49785a3978394837082867280329681768196718761618581a48374a17461837632327097407340714063858794b394819485a3948370828032639887a4a784908483748740)) = box29512_11_gram10_run0 := by decide +kernel

private def box29512_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram10_run0.bind (run row29512Orientation.signs 10 0x836583746374734064b963b96498b49785a39783))).map Grid.toRows)
private def box29512_11_gram10_run32 : Option (Grid 12) := box29512_11_gram10_run32Rows.map Grid.ofRows
private theorem box29512_11_gram10_run32_eq : (box29512_11_gram10_run0.bind (run row29512Orientation.signs 10 0x836583746374734064b963b96498b49785a39783)) = box29512_11_gram10_run32 := by decide +kernel

private theorem box29512_11_gram10_run : box29512_11_gram9_left.bind (run row29512Orientation.signs 42 0x836583746374734064b963b96498b49785a3978394837082867280329681768196718761618581a48374a17461837632327097407340714063858794b394819485a3948370828032639887a4a784908483748740) = box29512_11_gram10_run32 :=
  run_from_eq row29512Orientation.signs 32 10 0x836583746374734064b963b96498b49785a3978394837082867280329681768196718761618581a48374a17461837632327097407340714063858794b394819485a3948370828032639887a4a784908483748740 box29512_11_gram10_run0_eq (box29512_11_gram10_run32_eq)

def box29512_11_gram10 : Tree 12 := .close 42 0x836583746374734064b963b96498b49785a3978394837082867280329681768196718761618581a48374a17461837632327097407340714063858794b394819485a3948370828032639887a4a784908483748740
private theorem box29512_11_gram10_checked : box29512_11_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram10_run (by decide +kernel)

private theorem box29512_11_gram11_run : box29512_11_gram9_right.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram9_right :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram9_right

private def box29512_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram9_right 0 0 0 8 (163571857746970) false).map Grid.toRows)
private def box29512_11_gram11_left : Option (Grid 12) := box29512_11_gram11_leftRows.map Grid.ofRows
private theorem box29512_11_gram11_left_eq : splitChild? row29512Orientation.signs box29512_11_gram9_right 0 0 0 8 (163571857746970) false = box29512_11_gram11_left := by decide +kernel

private def box29512_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram9_right 0 0 0 8 (163571857746970) true).map Grid.toRows)
private def box29512_11_gram11_right : Option (Grid 12) := box29512_11_gram11_rightRows.map Grid.ofRows
private theorem box29512_11_gram11_right_eq : splitChild? row29512Orientation.signs box29512_11_gram9_right 0 0 0 8 (163571857746970) true = box29512_11_gram11_right := by decide +kernel

private theorem box29512_11_gram12_run : box29512_11_gram11_left.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram11_left :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram11_left

private def box29512_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram11_left 0 0 4 8 (-139699185165479) false).map Grid.toRows)
private def box29512_11_gram12_left : Option (Grid 12) := box29512_11_gram12_leftRows.map Grid.ofRows
private theorem box29512_11_gram12_left_eq : splitChild? row29512Orientation.signs box29512_11_gram11_left 0 0 4 8 (-139699185165479) false = box29512_11_gram12_left := by decide +kernel

private def box29512_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram11_left 0 0 4 8 (-139699185165479) true).map Grid.toRows)
private def box29512_11_gram12_right : Option (Grid 12) := box29512_11_gram12_rightRows.map Grid.ofRows
private theorem box29512_11_gram12_right_eq : splitChild? row29512Orientation.signs box29512_11_gram11_left 0 0 4 8 (-139699185165479) true = box29512_11_gram12_right := by decide +kernel

private def box29512_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram12_left.bind (run row29512Orientation.signs 5 0xa28385a4a28432808340))).map Grid.toRows)
private def box29512_11_gram13_run0 : Option (Grid 12) := box29512_11_gram13_run0Rows.map Grid.ofRows
private theorem box29512_11_gram13_run0_eq : (box29512_11_gram12_left.bind (run row29512Orientation.signs 5 0xa28385a4a28432808340)) = box29512_11_gram13_run0 := by decide +kernel

private theorem box29512_11_gram13_run : box29512_11_gram12_left.bind (run row29512Orientation.signs 5 0xa28385a4a28432808340) = box29512_11_gram13_run0 :=
  box29512_11_gram13_run0_eq

private def box29512_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram13_run0 0 0 0 8 (141247229609602) false).map Grid.toRows)
private def box29512_11_gram13_left : Option (Grid 12) := box29512_11_gram13_leftRows.map Grid.ofRows
private theorem box29512_11_gram13_left_eq : splitChild? row29512Orientation.signs box29512_11_gram13_run0 0 0 0 8 (141247229609602) false = box29512_11_gram13_left := by decide +kernel

private def box29512_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram13_run0 0 0 0 8 (141247229609602) true).map Grid.toRows)
private def box29512_11_gram13_right : Option (Grid 12) := box29512_11_gram13_rightRows.map Grid.ofRows
private theorem box29512_11_gram13_right_eq : splitChild? row29512Orientation.signs box29512_11_gram13_run0 0 0 0 8 (141247229609602) true = box29512_11_gram13_right := by decide +kernel

private def box29512_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram13_left.bind (run row29512Orientation.signs 3 0x80a4a084a082))).map Grid.toRows)
private def box29512_11_gram14_run0 : Option (Grid 12) := box29512_11_gram14_run0Rows.map Grid.ofRows
private theorem box29512_11_gram14_run0_eq : (box29512_11_gram13_left.bind (run row29512Orientation.signs 3 0x80a4a084a082)) = box29512_11_gram14_run0 := by decide +kernel

private theorem box29512_11_gram14_run : box29512_11_gram13_left.bind (run row29512Orientation.signs 3 0x80a4a084a082) = box29512_11_gram14_run0 :=
  box29512_11_gram14_run0_eq

def box29512_11_gram14 : Tree 12 := .close 3 0x80a4a084a082
private theorem box29512_11_gram14_checked : box29512_11_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram14_run (by decide +kernel)

private def box29512_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram13_right.bind (run row29512Orientation.signs 30 0x8176618586718740714061a5a68587a485a37082a67276818761a740a3406185a08485a37681a04161a581a4a184a1322130a2833280834081408130))).map Grid.toRows)
private def box29512_11_gram15_run0 : Option (Grid 12) := box29512_11_gram15_run0Rows.map Grid.ofRows
private theorem box29512_11_gram15_run0_eq : (box29512_11_gram13_right.bind (run row29512Orientation.signs 30 0x8176618586718740714061a5a68587a485a37082a67276818761a740a3406185a08485a37681a04161a581a4a184a1322130a2833280834081408130)) = box29512_11_gram15_run0 := by decide +kernel

private theorem box29512_11_gram15_run : box29512_11_gram13_right.bind (run row29512Orientation.signs 30 0x8176618586718740714061a5a68587a485a37082a67276818761a740a3406185a08485a37681a04161a581a4a184a1322130a2833280834081408130) = box29512_11_gram15_run0 :=
  box29512_11_gram15_run0_eq

def box29512_11_gram15 : Tree 12 := .close 30 0x8176618586718740714061a5a68587a485a37082a67276818761a740a3406185a08485a37681a04161a581a4a184a1322130a2833280834081408130
private theorem box29512_11_gram15_checked : box29512_11_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram15_run (by decide +kernel)

def box29512_11_gram13 : Tree 12 := .split 5 0xa28385a4a28432808340 0 8 (141247229609602) box29512_11_gram14 box29512_11_gram15
private theorem box29512_11_gram13_checked : box29512_11_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram13_run box29512_11_gram13_left_eq box29512_11_gram13_right_eq box29512_11_gram14_checked box29512_11_gram15_checked

private def box29512_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram12_right.bind (run row29512Orientation.signs 2 0xa2848340))).map Grid.toRows)
private def box29512_11_gram16_run0 : Option (Grid 12) := box29512_11_gram16_run0Rows.map Grid.ofRows
private theorem box29512_11_gram16_run0_eq : (box29512_11_gram12_right.bind (run row29512Orientation.signs 2 0xa2848340)) = box29512_11_gram16_run0 := by decide +kernel

private theorem box29512_11_gram16_run : box29512_11_gram12_right.bind (run row29512Orientation.signs 2 0xa2848340) = box29512_11_gram16_run0 :=
  box29512_11_gram16_run0_eq

private def box29512_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram16_run0 0 0 0 8 (141247229609602) false).map Grid.toRows)
private def box29512_11_gram16_left : Option (Grid 12) := box29512_11_gram16_leftRows.map Grid.ofRows
private theorem box29512_11_gram16_left_eq : splitChild? row29512Orientation.signs box29512_11_gram16_run0 0 0 0 8 (141247229609602) false = box29512_11_gram16_left := by decide +kernel

private def box29512_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram16_run0 0 0 0 8 (141247229609602) true).map Grid.toRows)
private def box29512_11_gram16_right : Option (Grid 12) := box29512_11_gram16_rightRows.map Grid.ofRows
private theorem box29512_11_gram16_right_eq : splitChild? row29512Orientation.signs box29512_11_gram16_run0 0 0 0 8 (141247229609602) true = box29512_11_gram16_right := by decide +kernel

private def box29512_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram16_left.bind (run row29512Orientation.signs 5 0x40a8a087a784a0828740))).map Grid.toRows)
private def box29512_11_gram17_run0 : Option (Grid 12) := box29512_11_gram17_run0Rows.map Grid.ofRows
private theorem box29512_11_gram17_run0_eq : (box29512_11_gram16_left.bind (run row29512Orientation.signs 5 0x40a8a087a784a0828740)) = box29512_11_gram17_run0 := by decide +kernel

private theorem box29512_11_gram17_run : box29512_11_gram16_left.bind (run row29512Orientation.signs 5 0x40a8a087a784a0828740) = box29512_11_gram17_run0 :=
  box29512_11_gram17_run0_eq

def box29512_11_gram17 : Tree 12 := .close 5 0x40a8a087a784a0828740
private theorem box29512_11_gram17_checked : box29512_11_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram17_run (by decide +kernel)

private def box29512_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram16_right.bind (run row29512Orientation.signs 32 0x61a5a651618761a57681a65161a5a672a65164516187a28376818721a7408740a3408340a14085a480a4a0848791a04161a581a4a184a68581a4a1322130a2833280834081408130))).map Grid.toRows)
private def box29512_11_gram18_run0 : Option (Grid 12) := box29512_11_gram18_run0Rows.map Grid.ofRows
private theorem box29512_11_gram18_run0_eq : (box29512_11_gram16_right.bind (run row29512Orientation.signs 32 0x61a5a651618761a57681a65161a5a672a65164516187a28376818721a7408740a3408340a14085a480a4a0848791a04161a581a4a184a68581a4a1322130a2833280834081408130)) = box29512_11_gram18_run0 := by decide +kernel

private def box29512_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram18_run0.bind (run row29512Orientation.signs 4 0x61a5a651618761a5))).map Grid.toRows)
private def box29512_11_gram18_run32 : Option (Grid 12) := box29512_11_gram18_run32Rows.map Grid.ofRows
private theorem box29512_11_gram18_run32_eq : (box29512_11_gram18_run0.bind (run row29512Orientation.signs 4 0x61a5a651618761a5)) = box29512_11_gram18_run32 := by decide +kernel

private theorem box29512_11_gram18_run : box29512_11_gram16_right.bind (run row29512Orientation.signs 36 0x61a5a651618761a57681a65161a5a672a65164516187a28376818721a7408740a3408340a14085a480a4a0848791a04161a581a4a184a68581a4a1322130a2833280834081408130) = box29512_11_gram18_run32 :=
  run_from_eq row29512Orientation.signs 32 4 0x61a5a651618761a57681a65161a5a672a65164516187a28376818721a7408740a3408340a14085a480a4a0848791a04161a581a4a184a68581a4a1322130a2833280834081408130 box29512_11_gram18_run0_eq (box29512_11_gram18_run32_eq)

private def box29512_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram18_run32 0 0 4 8 (-128278863689441) false).map Grid.toRows)
private def box29512_11_gram18_left : Option (Grid 12) := box29512_11_gram18_leftRows.map Grid.ofRows
private theorem box29512_11_gram18_left_eq : splitChild? row29512Orientation.signs box29512_11_gram18_run32 0 0 4 8 (-128278863689441) false = box29512_11_gram18_left := by decide +kernel

private def box29512_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram18_run32 0 0 4 8 (-128278863689441) true).map Grid.toRows)
private def box29512_11_gram18_right : Option (Grid 12) := box29512_11_gram18_rightRows.map Grid.ofRows
private theorem box29512_11_gram18_right_eq : splitChild? row29512Orientation.signs box29512_11_gram18_run32 0 0 4 8 (-128278863689441) true = box29512_11_gram18_right := by decide +kernel

private def box29512_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram18_left.bind (run row29512Orientation.signs 11 0x8165867485a364726481867187614280874083408140))).map Grid.toRows)
private def box29512_11_gram19_run0 : Option (Grid 12) := box29512_11_gram19_run0Rows.map Grid.ofRows
private theorem box29512_11_gram19_run0_eq : (box29512_11_gram18_left.bind (run row29512Orientation.signs 11 0x8165867485a364726481867187614280874083408140)) = box29512_11_gram19_run0 := by decide +kernel

private theorem box29512_11_gram19_run : box29512_11_gram18_left.bind (run row29512Orientation.signs 11 0x8165867485a364726481867187614280874083408140) = box29512_11_gram19_run0 :=
  box29512_11_gram19_run0_eq

def box29512_11_gram19 : Tree 12 := .close 11 0x8165867485a364726481867187614280874083408140
private theorem box29512_11_gram19_checked : box29512_11_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram19_run (by decide +kernel)

private def box29512_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram18_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140))).map Grid.toRows)
private def box29512_11_gram20_run0 : Option (Grid 12) := box29512_11_gram20_run0Rows.map Grid.ofRows
private theorem box29512_11_gram20_run0_eq : (box29512_11_gram18_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140)) = box29512_11_gram20_run0 := by decide +kernel

private theorem box29512_11_gram20_run : box29512_11_gram18_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140) = box29512_11_gram20_run0 :=
  box29512_11_gram20_run0_eq

def box29512_11_gram20 : Tree 12 := .close 8 0xa165a684a18461846472648142808140
private theorem box29512_11_gram20_checked : box29512_11_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram20_run (by decide +kernel)

def box29512_11_gram18 : Tree 12 := .split 36 0x61a5a651618761a57681a65161a5a672a65164516187a28376818721a7408740a3408340a14085a480a4a0848791a04161a581a4a184a68581a4a1322130a2833280834081408130 4 8 (-128278863689441) box29512_11_gram19 box29512_11_gram20
private theorem box29512_11_gram18_checked : box29512_11_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram18_run box29512_11_gram18_left_eq box29512_11_gram18_right_eq box29512_11_gram19_checked box29512_11_gram20_checked

def box29512_11_gram16 : Tree 12 := .split 2 0xa2848340 0 8 (141247229609602) box29512_11_gram17 box29512_11_gram18
private theorem box29512_11_gram16_checked : box29512_11_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram16_run box29512_11_gram16_left_eq box29512_11_gram16_right_eq box29512_11_gram17_checked box29512_11_gram18_checked

def box29512_11_gram12 : Tree 12 := .split 0 0x0 4 8 (-139699185165479) box29512_11_gram13 box29512_11_gram16
private theorem box29512_11_gram12_checked : box29512_11_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram12_run box29512_11_gram12_left_eq box29512_11_gram12_right_eq box29512_11_gram13_checked box29512_11_gram16_checked

private def box29512_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram11_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_11_gram21_run0 : Option (Grid 12) := box29512_11_gram21_run0Rows.map Grid.ofRows
private theorem box29512_11_gram21_run0_eq : (box29512_11_gram11_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_11_gram21_run0 := by decide +kernel

private theorem box29512_11_gram21_run : box29512_11_gram11_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_11_gram21_run0 :=
  box29512_11_gram21_run0_eq

private def box29512_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram21_run0 0 0 4 8 (-139699185165479) false).map Grid.toRows)
private def box29512_11_gram21_left : Option (Grid 12) := box29512_11_gram21_leftRows.map Grid.ofRows
private theorem box29512_11_gram21_left_eq : splitChild? row29512Orientation.signs box29512_11_gram21_run0 0 0 4 8 (-139699185165479) false = box29512_11_gram21_left := by decide +kernel

private def box29512_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram21_run0 0 0 4 8 (-139699185165479) true).map Grid.toRows)
private def box29512_11_gram21_right : Option (Grid 12) := box29512_11_gram21_rightRows.map Grid.ofRows
private theorem box29512_11_gram21_right_eq : splitChild? row29512Orientation.signs box29512_11_gram21_run0 0 0 4 8 (-139699185165479) true = box29512_11_gram21_right := by decide +kernel

private def box29512_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram21_left.bind (run row29512Orientation.signs 7 0x81949430a2849084948187408140))).map Grid.toRows)
private def box29512_11_gram22_run0 : Option (Grid 12) := box29512_11_gram22_run0Rows.map Grid.ofRows
private theorem box29512_11_gram22_run0_eq : (box29512_11_gram21_left.bind (run row29512Orientation.signs 7 0x81949430a2849084948187408140)) = box29512_11_gram22_run0 := by decide +kernel

private theorem box29512_11_gram22_run : box29512_11_gram21_left.bind (run row29512Orientation.signs 7 0x81949430a2849084948187408140) = box29512_11_gram22_run0 :=
  box29512_11_gram22_run0_eq

private def box29512_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram22_run0 0 0 0 8 (185896485884338) false).map Grid.toRows)
private def box29512_11_gram22_left : Option (Grid 12) := box29512_11_gram22_leftRows.map Grid.ofRows
private theorem box29512_11_gram22_left_eq : splitChild? row29512Orientation.signs box29512_11_gram22_run0 0 0 0 8 (185896485884338) false = box29512_11_gram22_left := by decide +kernel

private def box29512_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram22_run0 0 0 0 8 (185896485884338) true).map Grid.toRows)
private def box29512_11_gram22_right : Option (Grid 12) := box29512_11_gram22_rightRows.map Grid.ofRows
private theorem box29512_11_gram22_right_eq : splitChild? row29512Orientation.signs box29512_11_gram22_run0 0 0 0 8 (185896485884338) true = box29512_11_gram22_right := by decide +kernel

private def box29512_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram22_left.bind (run row29512Orientation.signs 7 0x71407082a1322130a28332808340))).map Grid.toRows)
private def box29512_11_gram23_run0 : Option (Grid 12) := box29512_11_gram23_run0Rows.map Grid.ofRows
private theorem box29512_11_gram23_run0_eq : (box29512_11_gram22_left.bind (run row29512Orientation.signs 7 0x71407082a1322130a28332808340)) = box29512_11_gram23_run0 := by decide +kernel

private theorem box29512_11_gram23_run : box29512_11_gram22_left.bind (run row29512Orientation.signs 7 0x71407082a1322130a28332808340) = box29512_11_gram23_run0 :=
  box29512_11_gram23_run0_eq

private def box29512_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram23_run0 0 0 4 8 (-151119506641517) false).map Grid.toRows)
private def box29512_11_gram23_left : Option (Grid 12) := box29512_11_gram23_leftRows.map Grid.ofRows
private theorem box29512_11_gram23_left_eq : splitChild? row29512Orientation.signs box29512_11_gram23_run0 0 0 4 8 (-151119506641517) false = box29512_11_gram23_left := by decide +kernel

private def box29512_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram23_run0 0 0 4 8 (-151119506641517) true).map Grid.toRows)
private def box29512_11_gram23_right : Option (Grid 12) := box29512_11_gram23_rightRows.map Grid.ofRows
private theorem box29512_11_gram23_right_eq : splitChild? row29512Orientation.signs box29512_11_gram23_run0 0 0 4 8 (-151119506641517) true = box29512_11_gram23_right := by decide +kernel

private def box29512_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram23_left.bind (run row29512Orientation.signs 28 0x817661858794819485a38672617287917681538187619740714094309130618587948194908485a321837082879176819481874083408140))).map Grid.toRows)
private def box29512_11_gram24_run0 : Option (Grid 12) := box29512_11_gram24_run0Rows.map Grid.ofRows
private theorem box29512_11_gram24_run0_eq : (box29512_11_gram23_left.bind (run row29512Orientation.signs 28 0x817661858794819485a38672617287917681538187619740714094309130618587948194908485a321837082879176819481874083408140)) = box29512_11_gram24_run0 := by decide +kernel

private theorem box29512_11_gram24_run : box29512_11_gram23_left.bind (run row29512Orientation.signs 28 0x817661858794819485a38672617287917681538187619740714094309130618587948194908485a321837082879176819481874083408140) = box29512_11_gram24_run0 :=
  box29512_11_gram24_run0_eq

def box29512_11_gram24 : Tree 12 := .close 28 0x817661858794819485a38672617287917681538187619740714094309130618587948194908485a321837082879176819481874083408140
private theorem box29512_11_gram24_checked : box29512_11_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram24_run (by decide +kernel)

private def box29512_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram23_right.bind (run row29512Orientation.signs 21 0x61a5a672768161a5a6727681a740714061a5708287a4a28332a0a740a08470828791a04181a4a1848140))).map Grid.toRows)
private def box29512_11_gram25_run0 : Option (Grid 12) := box29512_11_gram25_run0Rows.map Grid.ofRows
private theorem box29512_11_gram25_run0_eq : (box29512_11_gram23_right.bind (run row29512Orientation.signs 21 0x61a5a672768161a5a6727681a740714061a5708287a4a28332a0a740a08470828791a04181a4a1848140)) = box29512_11_gram25_run0 := by decide +kernel

private theorem box29512_11_gram25_run : box29512_11_gram23_right.bind (run row29512Orientation.signs 21 0x61a5a672768161a5a6727681a740714061a5708287a4a28332a0a740a08470828791a04181a4a1848140) = box29512_11_gram25_run0 :=
  box29512_11_gram25_run0_eq

private def box29512_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram25_run0 0 0 0 8 (174734171815654) false).map Grid.toRows)
private def box29512_11_gram25_left : Option (Grid 12) := box29512_11_gram25_leftRows.map Grid.ofRows
private theorem box29512_11_gram25_left_eq : splitChild? row29512Orientation.signs box29512_11_gram25_run0 0 0 0 8 (174734171815654) false = box29512_11_gram25_left := by decide +kernel

private def box29512_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram25_run0 0 0 0 8 (174734171815654) true).map Grid.toRows)
private def box29512_11_gram25_right : Option (Grid 12) := box29512_11_gram25_rightRows.map Grid.ofRows
private theorem box29512_11_gram25_right_eq : splitChild? row29512Orientation.signs box29512_11_gram25_run0 0 0 0 8 (174734171815654) true = box29512_11_gram25_right := by decide +kernel

private def box29512_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram25_left.bind (run row29512Orientation.signs 14 0x8671874071406185618485a370828672647276814280874083408140))).map Grid.toRows)
private def box29512_11_gram26_run0 : Option (Grid 12) := box29512_11_gram26_run0Rows.map Grid.ofRows
private theorem box29512_11_gram26_run0_eq : (box29512_11_gram25_left.bind (run row29512Orientation.signs 14 0x8671874071406185618485a370828672647276814280874083408140)) = box29512_11_gram26_run0 := by decide +kernel

private theorem box29512_11_gram26_run : box29512_11_gram25_left.bind (run row29512Orientation.signs 14 0x8671874071406185618485a370828672647276814280874083408140) = box29512_11_gram26_run0 :=
  box29512_11_gram26_run0_eq

def box29512_11_gram26 : Tree 12 := .close 14 0x8671874071406185618485a370828672647276814280874083408140
private theorem box29512_11_gram26_checked : box29512_11_gram26.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram26_run (by decide +kernel)

private def box29512_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram25_right.bind (run row29512Orientation.signs 17 0xa165a184a672617276818721a74071402130a2832183708232808740834081408320))).map Grid.toRows)
private def box29512_11_gram27_run0 : Option (Grid 12) := box29512_11_gram27_run0Rows.map Grid.ofRows
private theorem box29512_11_gram27_run0_eq : (box29512_11_gram25_right.bind (run row29512Orientation.signs 17 0xa165a184a672617276818721a74071402130a2832183708232808740834081408320)) = box29512_11_gram27_run0 := by decide +kernel

private theorem box29512_11_gram27_run : box29512_11_gram25_right.bind (run row29512Orientation.signs 17 0xa165a184a672617276818721a74071402130a2832183708232808740834081408320) = box29512_11_gram27_run0 :=
  box29512_11_gram27_run0_eq

def box29512_11_gram27 : Tree 12 := .close 17 0xa165a184a672617276818721a74071402130a2832183708232808740834081408320
private theorem box29512_11_gram27_checked : box29512_11_gram27.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram27_run (by decide +kernel)

def box29512_11_gram25 : Tree 12 := .split 21 0x61a5a672768161a5a6727681a740714061a5708287a4a28332a0a740a08470828791a04181a4a1848140 0 8 (174734171815654) box29512_11_gram26 box29512_11_gram27
private theorem box29512_11_gram25_checked : box29512_11_gram25.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram25_run box29512_11_gram25_left_eq box29512_11_gram25_right_eq box29512_11_gram26_checked box29512_11_gram27_checked

def box29512_11_gram23 : Tree 12 := .split 7 0x71407082a1322130a28332808340 4 8 (-151119506641517) box29512_11_gram24 box29512_11_gram25
private theorem box29512_11_gram23_checked : box29512_11_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram23_run box29512_11_gram23_left_eq box29512_11_gram23_right_eq box29512_11_gram24_checked box29512_11_gram25_checked

private def box29512_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram22_right.bind (run row29512Orientation.signs 2 0x80438320))).map Grid.toRows)
private def box29512_11_gram28_run0 : Option (Grid 12) := box29512_11_gram28_run0Rows.map Grid.ofRows
private theorem box29512_11_gram28_run0_eq : (box29512_11_gram22_right.bind (run row29512Orientation.signs 2 0x80438320)) = box29512_11_gram28_run0 := by decide +kernel

private theorem box29512_11_gram28_run : box29512_11_gram22_right.bind (run row29512Orientation.signs 2 0x80438320) = box29512_11_gram28_run0 :=
  box29512_11_gram28_run0_eq

def box29512_11_gram28 : Tree 12 := .close 2 0x80438320
private theorem box29512_11_gram28_checked : box29512_11_gram28.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram28_run (by decide +kernel)

def box29512_11_gram22 : Tree 12 := .split 7 0x81949430a2849084948187408140 0 8 (185896485884338) box29512_11_gram23 box29512_11_gram28
private theorem box29512_11_gram22_checked : box29512_11_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram22_run box29512_11_gram22_left_eq box29512_11_gram22_right_eq box29512_11_gram23_checked box29512_11_gram28_checked

private def box29512_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram21_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_11_gram29_run0 : Option (Grid 12) := box29512_11_gram29_run0Rows.map Grid.ofRows
private theorem box29512_11_gram29_run0_eq : (box29512_11_gram21_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_11_gram29_run0 := by decide +kernel

private theorem box29512_11_gram29_run : box29512_11_gram21_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_11_gram29_run0 :=
  box29512_11_gram29_run0_eq

private def box29512_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram29_run0 0 0 0 8 (185896485884338) false).map Grid.toRows)
private def box29512_11_gram29_left : Option (Grid 12) := box29512_11_gram29_leftRows.map Grid.ofRows
private theorem box29512_11_gram29_left_eq : splitChild? row29512Orientation.signs box29512_11_gram29_run0 0 0 0 8 (185896485884338) false = box29512_11_gram29_left := by decide +kernel

private def box29512_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram29_run0 0 0 0 8 (185896485884338) true).map Grid.toRows)
private def box29512_11_gram29_right : Option (Grid 12) := box29512_11_gram29_rightRows.map Grid.ofRows
private theorem box29512_11_gram29_right_eq : splitChild? row29512Orientation.signs box29512_11_gram29_run0 0 0 0 8 (185896485884338) true = box29512_11_gram29_right := by decide +kernel

private def box29512_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram29_left.bind (run row29512Orientation.signs 7 0xa28381302130a284428032808340))).map Grid.toRows)
private def box29512_11_gram30_run0 : Option (Grid 12) := box29512_11_gram30_run0Rows.map Grid.ofRows
private theorem box29512_11_gram30_run0_eq : (box29512_11_gram29_left.bind (run row29512Orientation.signs 7 0xa28381302130a284428032808340)) = box29512_11_gram30_run0 := by decide +kernel

private theorem box29512_11_gram30_run : box29512_11_gram29_left.bind (run row29512Orientation.signs 7 0xa28381302130a284428032808340) = box29512_11_gram30_run0 :=
  box29512_11_gram30_run0_eq

private def box29512_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram30_run0 0 0 4 8 (-128278863689441) false).map Grid.toRows)
private def box29512_11_gram30_left : Option (Grid 12) := box29512_11_gram30_leftRows.map Grid.ofRows
private theorem box29512_11_gram30_left_eq : splitChild? row29512Orientation.signs box29512_11_gram30_run0 0 0 4 8 (-128278863689441) false = box29512_11_gram30_left := by decide +kernel

private def box29512_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram30_run0 0 0 4 8 (-128278863689441) true).map Grid.toRows)
private def box29512_11_gram30_right : Option (Grid 12) := box29512_11_gram30_rightRows.map Grid.ofRows
private theorem box29512_11_gram30_right_eq : splitChild? row29512Orientation.signs box29512_11_gram30_run0 0 0 4 8 (-128278863689441) true = box29512_11_gram30_right := by decide +kernel

private def box29512_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram30_left.bind (run row29512Orientation.signs 12 0x7082874087a4a740a340a084a04161a5a1848532a1328140))).map Grid.toRows)
private def box29512_11_gram31_run0 : Option (Grid 12) := box29512_11_gram31_run0Rows.map Grid.ofRows
private theorem box29512_11_gram31_run0_eq : (box29512_11_gram30_left.bind (run row29512Orientation.signs 12 0x7082874087a4a740a340a084a04161a5a1848532a1328140)) = box29512_11_gram31_run0 := by decide +kernel

private theorem box29512_11_gram31_run : box29512_11_gram30_left.bind (run row29512Orientation.signs 12 0x7082874087a4a740a340a084a04161a5a1848532a1328140) = box29512_11_gram31_run0 :=
  box29512_11_gram31_run0_eq

private def box29512_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram31_run0 0 0 0 8 (174734171815654) false).map Grid.toRows)
private def box29512_11_gram31_left : Option (Grid 12) := box29512_11_gram31_leftRows.map Grid.ofRows
private theorem box29512_11_gram31_left_eq : splitChild? row29512Orientation.signs box29512_11_gram31_run0 0 0 0 8 (174734171815654) false = box29512_11_gram31_left := by decide +kernel

private def box29512_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram31_run0 0 0 0 8 (174734171815654) true).map Grid.toRows)
private def box29512_11_gram31_right : Option (Grid 12) := box29512_11_gram31_rightRows.map Grid.ofRows
private theorem box29512_11_gram31_right_eq : splitChild? row29512Orientation.signs box29512_11_gram31_run0 0 0 0 8 (174734171815654) true = box29512_11_gram31_right := by decide +kernel

private def box29512_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram31_left.bind (run row29512Orientation.signs 18 0xa165a684618464818671876171406185a184618485a37082647276814280874083408140))).map Grid.toRows)
private def box29512_11_gram32_run0 : Option (Grid 12) := box29512_11_gram32_run0Rows.map Grid.ofRows
private theorem box29512_11_gram32_run0_eq : (box29512_11_gram31_left.bind (run row29512Orientation.signs 18 0xa165a684618464818671876171406185a184618485a37082647276814280874083408140)) = box29512_11_gram32_run0 := by decide +kernel

private theorem box29512_11_gram32_run : box29512_11_gram31_left.bind (run row29512Orientation.signs 18 0xa165a684618464818671876171406185a184618485a37082647276814280874083408140) = box29512_11_gram32_run0 :=
  box29512_11_gram32_run0_eq

def box29512_11_gram32 : Tree 12 := .close 18 0xa165a684618464818671876171406185a184618485a37082647276814280874083408140
private theorem box29512_11_gram32_checked : box29512_11_gram32.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram32_run (by decide +kernel)

private def box29512_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram31_right.bind (run row29512Orientation.signs 28 0x8761874176217186817661a5a685a165a672867261727681a7408740a140714021306185a08485a3a2832183708232808740834081408320))).map Grid.toRows)
private def box29512_11_gram33_run0 : Option (Grid 12) := box29512_11_gram33_run0Rows.map Grid.ofRows
private theorem box29512_11_gram33_run0_eq : (box29512_11_gram31_right.bind (run row29512Orientation.signs 28 0x8761874176217186817661a5a685a165a672867261727681a7408740a140714021306185a08485a3a2832183708232808740834081408320)) = box29512_11_gram33_run0 := by decide +kernel

private theorem box29512_11_gram33_run : box29512_11_gram31_right.bind (run row29512Orientation.signs 28 0x8761874176217186817661a5a685a165a672867261727681a7408740a140714021306185a08485a3a2832183708232808740834081408320) = box29512_11_gram33_run0 :=
  box29512_11_gram33_run0_eq

def box29512_11_gram33 : Tree 12 := .close 28 0x8761874176217186817661a5a685a165a672867261727681a7408740a140714021306185a08485a3a2832183708232808740834081408320
private theorem box29512_11_gram33_checked : box29512_11_gram33.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram33_run (by decide +kernel)

def box29512_11_gram31 : Tree 12 := .split 12 0x7082874087a4a740a340a084a04161a5a1848532a1328140 0 8 (174734171815654) box29512_11_gram32 box29512_11_gram33
private theorem box29512_11_gram31_checked : box29512_11_gram31.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram31_run box29512_11_gram31_left_eq box29512_11_gram31_right_eq box29512_11_gram32_checked box29512_11_gram33_checked

private def box29512_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram30_right.bind (run row29512Orientation.signs 11 0x61a5a68587a4a740a34085a4a084a041a184a1328140))).map Grid.toRows)
private def box29512_11_gram34_run0 : Option (Grid 12) := box29512_11_gram34_run0Rows.map Grid.ofRows
private theorem box29512_11_gram34_run0_eq : (box29512_11_gram30_right.bind (run row29512Orientation.signs 11 0x61a5a68587a4a740a34085a4a084a041a184a1328140)) = box29512_11_gram34_run0 := by decide +kernel

private theorem box29512_11_gram34_run : box29512_11_gram30_right.bind (run row29512Orientation.signs 11 0x61a5a68587a4a740a34085a4a084a041a184a1328140) = box29512_11_gram34_run0 :=
  box29512_11_gram34_run0_eq

private def box29512_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram34_run0 0 0 0 8 (174734171815654) false).map Grid.toRows)
private def box29512_11_gram34_left : Option (Grid 12) := box29512_11_gram34_leftRows.map Grid.ofRows
private theorem box29512_11_gram34_left_eq : splitChild? row29512Orientation.signs box29512_11_gram34_run0 0 0 0 8 (174734171815654) false = box29512_11_gram34_left := by decide +kernel

private def box29512_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram34_run0 0 0 0 8 (174734171815654) true).map Grid.toRows)
private def box29512_11_gram34_right : Option (Grid 12) := box29512_11_gram34_rightRows.map Grid.ofRows
private theorem box29512_11_gram34_right_eq : splitChild? row29512Orientation.signs box29512_11_gram34_run0 0 0 0 8 (174734171815654) true = box29512_11_gram34_right := by decide +kernel

private def box29512_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram34_left.bind (run row29512Orientation.signs 14 0xa165a672a740a140a2846184a084a283647276814280874083408140))).map Grid.toRows)
private def box29512_11_gram35_run0 : Option (Grid 12) := box29512_11_gram35_run0Rows.map Grid.ofRows
private theorem box29512_11_gram35_run0_eq : (box29512_11_gram34_left.bind (run row29512Orientation.signs 14 0xa165a672a740a140a2846184a084a283647276814280874083408140)) = box29512_11_gram35_run0 := by decide +kernel

private theorem box29512_11_gram35_run : box29512_11_gram34_left.bind (run row29512Orientation.signs 14 0xa165a672a740a140a2846184a084a283647276814280874083408140) = box29512_11_gram35_run0 :=
  box29512_11_gram35_run0_eq

def box29512_11_gram35 : Tree 12 := .close 14 0xa165a672a740a140a2846184a084a283647276814280874083408140
private theorem box29512_11_gram35_checked : box29512_11_gram35.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram35_run (by decide +kernel)

private def box29512_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram34_right.bind (run row29512Orientation.signs 10 0x7140618585a37082647276814280874083408140))).map Grid.toRows)
private def box29512_11_gram36_run0 : Option (Grid 12) := box29512_11_gram36_run0Rows.map Grid.ofRows
private theorem box29512_11_gram36_run0_eq : (box29512_11_gram34_right.bind (run row29512Orientation.signs 10 0x7140618585a37082647276814280874083408140)) = box29512_11_gram36_run0 := by decide +kernel

private theorem box29512_11_gram36_run : box29512_11_gram34_right.bind (run row29512Orientation.signs 10 0x7140618585a37082647276814280874083408140) = box29512_11_gram36_run0 :=
  box29512_11_gram36_run0_eq

private def box29512_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram36_run0 0 0 4 8 (-122568702951422) false).map Grid.toRows)
private def box29512_11_gram36_left : Option (Grid 12) := box29512_11_gram36_leftRows.map Grid.ofRows
private theorem box29512_11_gram36_left_eq : splitChild? row29512Orientation.signs box29512_11_gram36_run0 0 0 4 8 (-122568702951422) false = box29512_11_gram36_left := by decide +kernel

private def box29512_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram36_run0 0 0 4 8 (-122568702951422) true).map Grid.toRows)
private def box29512_11_gram36_right : Option (Grid 12) := box29512_11_gram36_rightRows.map Grid.ofRows
private theorem box29512_11_gram36_right_eq : splitChild? row29512Orientation.signs box29512_11_gram36_run0 0 0 4 8 (-122568702951422) true = box29512_11_gram36_right := by decide +kernel

private def box29512_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram36_left.bind (run row29512Orientation.signs 13 0xa410a165a684a1846184a0848672647276816481428087408140))).map Grid.toRows)
private def box29512_11_gram37_run0 : Option (Grid 12) := box29512_11_gram37_run0Rows.map Grid.ofRows
private theorem box29512_11_gram37_run0_eq : (box29512_11_gram36_left.bind (run row29512Orientation.signs 13 0xa410a165a684a1846184a0848672647276816481428087408140)) = box29512_11_gram37_run0 := by decide +kernel

private theorem box29512_11_gram37_run : box29512_11_gram36_left.bind (run row29512Orientation.signs 13 0xa410a165a684a1846184a0848672647276816481428087408140) = box29512_11_gram37_run0 :=
  box29512_11_gram37_run0_eq

def box29512_11_gram37 : Tree 12 := .close 13 0xa410a165a684a1846184a0848672647276816481428087408140
private theorem box29512_11_gram37_checked : box29512_11_gram37.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram37_run (by decide +kernel)

private def box29512_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram36_right.bind (run row29512Orientation.signs 10 0xa410a165a684a1846184a0846472648142808140))).map Grid.toRows)
private def box29512_11_gram38_run0 : Option (Grid 12) := box29512_11_gram38_run0Rows.map Grid.ofRows
private theorem box29512_11_gram38_run0_eq : (box29512_11_gram36_right.bind (run row29512Orientation.signs 10 0xa410a165a684a1846184a0846472648142808140)) = box29512_11_gram38_run0 := by decide +kernel

private theorem box29512_11_gram38_run : box29512_11_gram36_right.bind (run row29512Orientation.signs 10 0xa410a165a684a1846184a0846472648142808140) = box29512_11_gram38_run0 :=
  box29512_11_gram38_run0_eq

def box29512_11_gram38 : Tree 12 := .close 10 0xa410a165a684a1846184a0846472648142808140
private theorem box29512_11_gram38_checked : box29512_11_gram38.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram38_run (by decide +kernel)

def box29512_11_gram36 : Tree 12 := .split 10 0x7140618585a37082647276814280874083408140 4 8 (-122568702951422) box29512_11_gram37 box29512_11_gram38
private theorem box29512_11_gram36_checked : box29512_11_gram36.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram36_run box29512_11_gram36_left_eq box29512_11_gram36_right_eq box29512_11_gram37_checked box29512_11_gram38_checked

def box29512_11_gram34 : Tree 12 := .split 11 0x61a5a68587a4a740a34085a4a084a041a184a1328140 0 8 (174734171815654) box29512_11_gram35 box29512_11_gram36
private theorem box29512_11_gram34_checked : box29512_11_gram34.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram34_run box29512_11_gram34_left_eq box29512_11_gram34_right_eq box29512_11_gram35_checked box29512_11_gram36_checked

def box29512_11_gram30 : Tree 12 := .split 7 0xa28381302130a284428032808340 4 8 (-128278863689441) box29512_11_gram31 box29512_11_gram34
private theorem box29512_11_gram30_checked : box29512_11_gram30.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram30_run box29512_11_gram30_left_eq box29512_11_gram30_right_eq box29512_11_gram31_checked box29512_11_gram34_checked

private def box29512_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram29_right.bind (run row29512Orientation.signs 5 0x2130a283328083408320))).map Grid.toRows)
private def box29512_11_gram39_run0 : Option (Grid 12) := box29512_11_gram39_run0Rows.map Grid.ofRows
private theorem box29512_11_gram39_run0_eq : (box29512_11_gram29_right.bind (run row29512Orientation.signs 5 0x2130a283328083408320)) = box29512_11_gram39_run0 := by decide +kernel

private theorem box29512_11_gram39_run : box29512_11_gram29_right.bind (run row29512Orientation.signs 5 0x2130a283328083408320) = box29512_11_gram39_run0 :=
  box29512_11_gram39_run0_eq

private def box29512_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram39_run0 0 0 4 8 (-128278863689441) false).map Grid.toRows)
private def box29512_11_gram39_left : Option (Grid 12) := box29512_11_gram39_leftRows.map Grid.ofRows
private theorem box29512_11_gram39_left_eq : splitChild? row29512Orientation.signs box29512_11_gram39_run0 0 0 4 8 (-128278863689441) false = box29512_11_gram39_left := by decide +kernel

private def box29512_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram39_run0 0 0 4 8 (-128278863689441) true).map Grid.toRows)
private def box29512_11_gram39_right : Option (Grid 12) := box29512_11_gram39_rightRows.map Grid.ofRows
private theorem box29512_11_gram39_right_eq : splitChild? row29512Orientation.signs box29512_11_gram39_run0 0 0 4 8 (-128278863689441) true = box29512_11_gram39_right := by decide +kernel

private def box29512_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram39_left.bind (run row29512Orientation.signs 32 0x6271762171402130321061a5a165a18421837082a672617281328032768171402130321061a5a784a1848374a283218370828721a7408340734081407140213032102183708280328721834081407140213032102183708280328791834081407140213032102183708280328791834081402130321081942183803283408140943091302130a0849084a132803294813280874083408140))).map Grid.toRows)
private def box29512_11_gram40_run0 : Option (Grid 12) := box29512_11_gram40_run0Rows.map Grid.ofRows
private theorem box29512_11_gram40_run0_eq : (box29512_11_gram39_left.bind (run row29512Orientation.signs 32 0x6271762171402130321061a5a165a18421837082a672617281328032768171402130321061a5a784a1848374a283218370828721a7408340734081407140213032102183708280328721834081407140213032102183708280328791834081407140213032102183708280328791834081402130321081942183803283408140943091302130a0849084a132803294813280874083408140)) = box29512_11_gram40_run0 := by decide +kernel

private def box29512_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram40_run0.bind (run row29512Orientation.signs 32 0x6271762171402130321061a5a165a18421837082a672617281328032768171402130321061a5a784a1848374a283218370828721a74083407340814071402130321021837082803287218340814071402130321021837082))).map Grid.toRows)
private def box29512_11_gram40_run32 : Option (Grid 12) := box29512_11_gram40_run32Rows.map Grid.ofRows
private theorem box29512_11_gram40_run32_eq : (box29512_11_gram40_run0.bind (run row29512Orientation.signs 32 0x6271762171402130321061a5a165a18421837082a672617281328032768171402130321061a5a784a1848374a283218370828721a74083407340814071402130321021837082803287218340814071402130321021837082)) = box29512_11_gram40_run32 := by decide +kernel

private def box29512_11_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram40_run32.bind (run row29512Orientation.signs 12 0x6271762171402130321061a5a165a18421837082a6726172))).map Grid.toRows)
private def box29512_11_gram40_run64 : Option (Grid 12) := box29512_11_gram40_run64Rows.map Grid.ofRows
private theorem box29512_11_gram40_run64_eq : (box29512_11_gram40_run32.bind (run row29512Orientation.signs 12 0x6271762171402130321061a5a165a18421837082a6726172)) = box29512_11_gram40_run64 := by decide +kernel

private theorem box29512_11_gram40_run : box29512_11_gram39_left.bind (run row29512Orientation.signs 76 0x6271762171402130321061a5a165a18421837082a672617281328032768171402130321061a5a784a1848374a283218370828721a7408340734081407140213032102183708280328721834081407140213032102183708280328791834081407140213032102183708280328791834081402130321081942183803283408140943091302130a0849084a132803294813280874083408140) = box29512_11_gram40_run64 :=
  run_from_eq row29512Orientation.signs 32 44 0x6271762171402130321061a5a165a18421837082a672617281328032768171402130321061a5a784a1848374a283218370828721a7408340734081407140213032102183708280328721834081407140213032102183708280328791834081407140213032102183708280328791834081402130321081942183803283408140943091302130a0849084a132803294813280874083408140 box29512_11_gram40_run0_eq (run_from_eq row29512Orientation.signs 32 12 0x6271762171402130321061a5a165a18421837082a672617281328032768171402130321061a5a784a1848374a283218370828721a74083407340814071402130321021837082803287218340814071402130321021837082 box29512_11_gram40_run32_eq (box29512_11_gram40_run64_eq))

def box29512_11_gram40 : Tree 12 := .close 76 0x6271762171402130321061a5a165a18421837082a672617281328032768171402130321061a5a784a1848374a283218370828721a7408340734081407140213032102183708280328721834081407140213032102183708280328791834081407140213032102183708280328791834081402130321081942183803283408140943091302130a0849084a132803294813280874083408140
private theorem box29512_11_gram40_checked : box29512_11_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram40_run (by decide +kernel)

private theorem box29512_11_gram41_run : box29512_11_gram39_right.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram39_right :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram39_right

private def box29512_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram39_right 0 0 0 8 (197058799953022) false).map Grid.toRows)
private def box29512_11_gram41_left : Option (Grid 12) := box29512_11_gram41_leftRows.map Grid.ofRows
private theorem box29512_11_gram41_left_eq : splitChild? row29512Orientation.signs box29512_11_gram39_right 0 0 0 8 (197058799953022) false = box29512_11_gram41_left := by decide +kernel

private def box29512_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram39_right 0 0 0 8 (197058799953022) true).map Grid.toRows)
private def box29512_11_gram41_right : Option (Grid 12) := box29512_11_gram41_rightRows.map Grid.ofRows
private theorem box29512_11_gram41_right_eq : splitChild? row29512Orientation.signs box29512_11_gram39_right 0 0 0 8 (197058799953022) true = box29512_11_gram41_right := by decide +kernel

private def box29512_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram41_left.bind (run row29512Orientation.signs 29 0x708287407082874070828740708287407082874087a485a3a740a340a08464326381a041632061a5a685a1848532a13242803280834081408130))).map Grid.toRows)
private def box29512_11_gram42_run0 : Option (Grid 12) := box29512_11_gram42_run0Rows.map Grid.ofRows
private theorem box29512_11_gram42_run0_eq : (box29512_11_gram41_left.bind (run row29512Orientation.signs 29 0x708287407082874070828740708287407082874087a485a3a740a340a08464326381a041632061a5a685a1848532a13242803280834081408130)) = box29512_11_gram42_run0 := by decide +kernel

private theorem box29512_11_gram42_run : box29512_11_gram41_left.bind (run row29512Orientation.signs 29 0x708287407082874070828740708287407082874087a485a3a740a340a08464326381a041632061a5a685a1848532a13242803280834081408130) = box29512_11_gram42_run0 :=
  box29512_11_gram42_run0_eq

private def box29512_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram42_run0 0 0 4 8 (-122568702951422) false).map Grid.toRows)
private def box29512_11_gram42_left : Option (Grid 12) := box29512_11_gram42_leftRows.map Grid.ofRows
private theorem box29512_11_gram42_left_eq : splitChild? row29512Orientation.signs box29512_11_gram42_run0 0 0 4 8 (-122568702951422) false = box29512_11_gram42_left := by decide +kernel

private def box29512_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram42_run0 0 0 4 8 (-122568702951422) true).map Grid.toRows)
private def box29512_11_gram42_right : Option (Grid 12) := box29512_11_gram42_rightRows.map Grid.ofRows
private theorem box29512_11_gram42_right_eq : splitChild? row29512Orientation.signs box29512_11_gram42_run0 0 0 4 8 (-122568702951422) true = box29512_11_gram42_right := by decide +kernel

private def box29512_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram42_left.bind (run row29512Orientation.signs 26 0x62717621714021303210718661a5a1657082a672867261727681a740874071402130a184a084a283218370823280874083408140))).map Grid.toRows)
private def box29512_11_gram43_run0 : Option (Grid 12) := box29512_11_gram43_run0Rows.map Grid.ofRows
private theorem box29512_11_gram43_run0_eq : (box29512_11_gram42_left.bind (run row29512Orientation.signs 26 0x62717621714021303210718661a5a1657082a672867261727681a740874071402130a184a084a283218370823280874083408140)) = box29512_11_gram43_run0 := by decide +kernel

private theorem box29512_11_gram43_run : box29512_11_gram42_left.bind (run row29512Orientation.signs 26 0x62717621714021303210718661a5a1657082a672867261727681a740874071402130a184a084a283218370823280874083408140) = box29512_11_gram43_run0 :=
  box29512_11_gram43_run0_eq

def box29512_11_gram43 : Tree 12 := .close 26 0x62717621714021303210718661a5a1657082a672867261727681a740874071402130a184a084a283218370823280874083408140
private theorem box29512_11_gram43_checked : box29512_11_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram43_run (by decide +kernel)

private def box29512_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram42_right.bind (run row29512Orientation.signs 32 0x876187417186817661a5a165a684768461848672768164818761a65187407140648761a57082a67286727681a651a740874071406185a284a1846184a08485a3a28370828672647276816481538142808740834081407140))).map Grid.toRows)
private def box29512_11_gram44_run0 : Option (Grid 12) := box29512_11_gram44_run0Rows.map Grid.ofRows
private theorem box29512_11_gram44_run0_eq : (box29512_11_gram42_right.bind (run row29512Orientation.signs 32 0x876187417186817661a5a165a684768461848672768164818761a65187407140648761a57082a67286727681a651a740874071406185a284a1846184a08485a3a28370828672647276816481538142808740834081407140)) = box29512_11_gram44_run0 := by decide +kernel

private def box29512_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram44_run0.bind (run row29512Orientation.signs 12 0x876187417186817661a5a165a68476846184867276816481))).map Grid.toRows)
private def box29512_11_gram44_run32 : Option (Grid 12) := box29512_11_gram44_run32Rows.map Grid.ofRows
private theorem box29512_11_gram44_run32_eq : (box29512_11_gram44_run0.bind (run row29512Orientation.signs 12 0x876187417186817661a5a165a68476846184867276816481)) = box29512_11_gram44_run32 := by decide +kernel

private theorem box29512_11_gram44_run : box29512_11_gram42_right.bind (run row29512Orientation.signs 44 0x876187417186817661a5a165a684768461848672768164818761a65187407140648761a57082a67286727681a651a740874071406185a284a1846184a08485a3a28370828672647276816481538142808740834081407140) = box29512_11_gram44_run32 :=
  run_from_eq row29512Orientation.signs 32 12 0x876187417186817661a5a165a684768461848672768164818761a65187407140648761a57082a67286727681a651a740874071406185a284a1846184a08485a3a28370828672647276816481538142808740834081407140 box29512_11_gram44_run0_eq (box29512_11_gram44_run32_eq)

def box29512_11_gram44 : Tree 12 := .close 44 0x876187417186817661a5a165a684768461848672768164818761a65187407140648761a57082a67286727681a651a740874071406185a284a1846184a08485a3a28370828672647276816481538142808740834081407140
private theorem box29512_11_gram44_checked : box29512_11_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram44_run (by decide +kernel)

def box29512_11_gram42 : Tree 12 := .split 29 0x708287407082874070828740708287407082874087a485a3a740a340a08464326381a041632061a5a685a1848532a13242803280834081408130 4 8 (-122568702951422) box29512_11_gram43 box29512_11_gram44
private theorem box29512_11_gram42_checked : box29512_11_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram42_run box29512_11_gram42_left_eq box29512_11_gram42_right_eq box29512_11_gram43_checked box29512_11_gram44_checked

private def box29512_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram41_right.bind (run row29512Orientation.signs 32 0x817661a5a165a684a18481438672647261727681648142318721428083407140813021303210618585a3218381437082867264726172803276814231872132808340714081302130321061a5a685a384a1842183814370828532a1328032879132808740834081408320))).map Grid.toRows)
private def box29512_11_gram45_run0 : Option (Grid 12) := box29512_11_gram45_run0Rows.map Grid.ofRows
private theorem box29512_11_gram45_run0_eq : (box29512_11_gram41_right.bind (run row29512Orientation.signs 32 0x817661a5a165a684a18481438672647261727681648142318721428083407140813021303210618585a3218381437082867264726172803276814231872132808340714081302130321061a5a685a384a1842183814370828532a1328032879132808740834081408320)) = box29512_11_gram45_run0 := by decide +kernel

private def box29512_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram45_run0.bind (run row29512Orientation.signs 21 0x817661a5a165a684a18481438672647261727681648142318721428083407140813021303210618585a3))).map Grid.toRows)
private def box29512_11_gram45_run32 : Option (Grid 12) := box29512_11_gram45_run32Rows.map Grid.ofRows
private theorem box29512_11_gram45_run32_eq : (box29512_11_gram45_run0.bind (run row29512Orientation.signs 21 0x817661a5a165a684a18481438672647261727681648142318721428083407140813021303210618585a3)) = box29512_11_gram45_run32 := by decide +kernel

private theorem box29512_11_gram45_run : box29512_11_gram41_right.bind (run row29512Orientation.signs 53 0x817661a5a165a684a18481438672647261727681648142318721428083407140813021303210618585a3218381437082867264726172803276814231872132808340714081302130321061a5a685a384a1842183814370828532a1328032879132808740834081408320) = box29512_11_gram45_run32 :=
  run_from_eq row29512Orientation.signs 32 21 0x817661a5a165a684a18481438672647261727681648142318721428083407140813021303210618585a3218381437082867264726172803276814231872132808340714081302130321061a5a685a384a1842183814370828532a1328032879132808740834081408320 box29512_11_gram45_run0_eq (box29512_11_gram45_run32_eq)

def box29512_11_gram45 : Tree 12 := .close 53 0x817661a5a165a684a18481438672647261727681648142318721428083407140813021303210618585a3218381437082867264726172803276814231872132808340714081302130321061a5a685a384a1842183814370828532a1328032879132808740834081408320
private theorem box29512_11_gram45_checked : box29512_11_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram45_run (by decide +kernel)

def box29512_11_gram41 : Tree 12 := .split 0 0x0 0 8 (197058799953022) box29512_11_gram42 box29512_11_gram45
private theorem box29512_11_gram41_checked : box29512_11_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram41_run box29512_11_gram41_left_eq box29512_11_gram41_right_eq box29512_11_gram42_checked box29512_11_gram45_checked

def box29512_11_gram39 : Tree 12 := .split 5 0x2130a283328083408320 4 8 (-128278863689441) box29512_11_gram40 box29512_11_gram41
private theorem box29512_11_gram39_checked : box29512_11_gram39.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram39_run box29512_11_gram39_left_eq box29512_11_gram39_right_eq box29512_11_gram40_checked box29512_11_gram41_checked

def box29512_11_gram29 : Tree 12 := .split 1 0xa284 0 8 (185896485884338) box29512_11_gram30 box29512_11_gram39
private theorem box29512_11_gram29_checked : box29512_11_gram29.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram29_run box29512_11_gram29_left_eq box29512_11_gram29_right_eq box29512_11_gram30_checked box29512_11_gram39_checked

def box29512_11_gram21 : Tree 12 := .split 1 0x8320 4 8 (-139699185165479) box29512_11_gram22 box29512_11_gram29
private theorem box29512_11_gram21_checked : box29512_11_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram21_run box29512_11_gram21_left_eq box29512_11_gram21_right_eq box29512_11_gram22_checked box29512_11_gram29_checked

def box29512_11_gram11 : Tree 12 := .split 0 0x0 0 8 (163571857746970) box29512_11_gram12 box29512_11_gram21
private theorem box29512_11_gram11_checked : box29512_11_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram11_run box29512_11_gram11_left_eq box29512_11_gram11_right_eq box29512_11_gram12_checked box29512_11_gram21_checked

def box29512_11_gram9 : Tree 12 := .split 0 0x0 4 8 (-162539828117555) box29512_11_gram10 box29512_11_gram11
private theorem box29512_11_gram9_checked : box29512_11_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram9_run box29512_11_gram9_left_eq box29512_11_gram9_right_eq box29512_11_gram10_checked box29512_11_gram11_checked

def box29512_11_gram1 : Tree 12 := .split 0 0x0 0 8 (118922601472234) box29512_11_gram2 box29512_11_gram9
theorem box29512_11_gram1_checked : box29512_11_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram1_run box29512_11_gram1_left_eq box29512_11_gram1_right_eq box29512_11_gram2_checked box29512_11_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

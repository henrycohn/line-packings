module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box11.Bounds

/-! # Gram checks for row 19929 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19929_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram1_right.bind (run row19929Orientation.signs 5 0xa387a873a387a8b3a873))).map Grid.toRows)
private def box19929_11_gram3_run0 : Option (Grid 12) := box19929_11_gram3_run0Rows.map Grid.ofRows
private theorem box19929_11_gram3_run0_eq : (box19929_11_gram1_right.bind (run row19929Orientation.signs 5 0xa387a873a387a8b3a873)) = box19929_11_gram3_run0 := by decide +kernel

private theorem box19929_11_gram3_run : box19929_11_gram1_right.bind (run row19929Orientation.signs 5 0xa387a873a387a8b3a873) = box19929_11_gram3_run0 :=
  box19929_11_gram3_run0_eq

private def box19929_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram3_run0 0 0 0 10 (-136822467899450) false).map Grid.toRows)
private def box19929_11_gram3_left : Option (Grid 12) := box19929_11_gram3_leftRows.map Grid.ofRows
private theorem box19929_11_gram3_left_eq : splitChild? row19929Orientation.signs box19929_11_gram3_run0 0 0 0 10 (-136822467899450) false = box19929_11_gram3_left := by decide +kernel

private def box19929_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram3_run0 0 0 0 10 (-136822467899450) true).map Grid.toRows)
private def box19929_11_gram3_right : Option (Grid 12) := box19929_11_gram3_rightRows.map Grid.ofRows
private theorem box19929_11_gram3_right_eq : splitChild? row19929Orientation.signs box19929_11_gram3_run0 0 0 0 10 (-136822467899450) true = box19929_11_gram3_right := by decide +kernel

private def box19929_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram3_left.bind (run row19929Orientation.signs 2 0xb4a0a230))).map Grid.toRows)
private def box19929_11_gram4_run0 : Option (Grid 12) := box19929_11_gram4_run0Rows.map Grid.ofRows
private theorem box19929_11_gram4_run0_eq : (box19929_11_gram3_left.bind (run row19929Orientation.signs 2 0xb4a0a230)) = box19929_11_gram4_run0 := by decide +kernel

private theorem box19929_11_gram4_run : box19929_11_gram3_left.bind (run row19929Orientation.signs 2 0xb4a0a230) = box19929_11_gram4_run0 :=
  box19929_11_gram4_run0_eq

private def box19929_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram4_run0 0 0 0 7 (170807508478008) false).map Grid.toRows)
private def box19929_11_gram4_left : Option (Grid 12) := box19929_11_gram4_leftRows.map Grid.ofRows
private theorem box19929_11_gram4_left_eq : splitChild? row19929Orientation.signs box19929_11_gram4_run0 0 0 0 7 (170807508478008) false = box19929_11_gram4_left := by decide +kernel

private def box19929_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram4_run0 0 0 0 7 (170807508478008) true).map Grid.toRows)
private def box19929_11_gram4_right : Option (Grid 12) := box19929_11_gram4_rightRows.map Grid.ofRows
private theorem box19929_11_gram4_right_eq : splitChild? row19929Orientation.signs box19929_11_gram4_run0 0 0 0 7 (170807508478008) true = box19929_11_gram4_right := by decide +kernel

private def box19929_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram4_left.bind (run row19929Orientation.signs 7 0xa871a8b0a1808170b08380737130))).map Grid.toRows)
private def box19929_11_gram5_run0 : Option (Grid 12) := box19929_11_gram5_run0Rows.map Grid.ofRows
private theorem box19929_11_gram5_run0_eq : (box19929_11_gram4_left.bind (run row19929Orientation.signs 7 0xa871a8b0a1808170b08380737130)) = box19929_11_gram5_run0 := by decide +kernel

private theorem box19929_11_gram5_run : box19929_11_gram4_left.bind (run row19929Orientation.signs 7 0xa871a8b0a1808170b08380737130) = box19929_11_gram5_run0 :=
  box19929_11_gram5_run0_eq

def box19929_11_gram5 : Tree 12 := .close 7 0xa871a8b0a1808170b08380737130
private theorem box19929_11_gram5_checked : box19929_11_gram5.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box19929_11_gram5_run (by decide +kernel)

private def box19929_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram4_right.bind (run row19929Orientation.signs 32 0xa29692b3a983b25393b2b93293b092b032b0b980a230b3a8b0a8a38792a6a296a8b3b25390b2a971a87192b032b0a180b940a230b3a8b0a8a38792a69081a971a871a8b0a1808130908791749074807381707130))).map Grid.toRows)
private def box19929_11_gram6_run0 : Option (Grid 12) := box19929_11_gram6_run0Rows.map Grid.ofRows
private theorem box19929_11_gram6_run0_eq : (box19929_11_gram4_right.bind (run row19929Orientation.signs 32 0xa29692b3a983b25393b2b93293b092b032b0b980a230b3a8b0a8a38792a6a296a8b3b25390b2a971a87192b032b0a180b940a230b3a8b0a8a38792a69081a971a871a8b0a1808130908791749074807381707130)) = box19929_11_gram6_run0 := by decide +kernel

private def box19929_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram6_run0.bind (run row19929Orientation.signs 10 0xa29692b3a983b25393b2b93293b092b032b0b980))).map Grid.toRows)
private def box19929_11_gram6_run32 : Option (Grid 12) := box19929_11_gram6_run32Rows.map Grid.ofRows
private theorem box19929_11_gram6_run32_eq : (box19929_11_gram6_run0.bind (run row19929Orientation.signs 10 0xa29692b3a983b25393b2b93293b092b032b0b980)) = box19929_11_gram6_run32 := by decide +kernel

private theorem box19929_11_gram6_run : box19929_11_gram4_right.bind (run row19929Orientation.signs 42 0xa29692b3a983b25393b2b93293b092b032b0b980a230b3a8b0a8a38792a6a296a8b3b25390b2a971a87192b032b0a180b940a230b3a8b0a8a38792a69081a971a871a8b0a1808130908791749074807381707130) = box19929_11_gram6_run32 :=
  run_from_eq row19929Orientation.signs 32 10 0xa29692b3a983b25393b2b93293b092b032b0b980a230b3a8b0a8a38792a6a296a8b3b25390b2a971a87192b032b0a180b940a230b3a8b0a8a38792a69081a971a871a8b0a1808130908791749074807381707130 box19929_11_gram6_run0_eq (box19929_11_gram6_run32_eq)

def box19929_11_gram6 : Tree 12 := .close 42 0xa29692b3a983b25393b2b93293b092b032b0b980a230b3a8b0a8a38792a6a296a8b3b25390b2a971a87192b032b0a180b940a230b3a8b0a8a38792a69081a971a871a8b0a1808130908791749074807381707130
private theorem box19929_11_gram6_checked : box19929_11_gram6.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box19929_11_gram6_run (by decide +kernel)

def box19929_11_gram4 : Tree 12 := .split 2 0xb4a0a230 0 7 (170807508478008) box19929_11_gram5 box19929_11_gram6
private theorem box19929_11_gram4_checked : box19929_11_gram4.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box19929_11_gram4_run box19929_11_gram4_left_eq box19929_11_gram4_right_eq box19929_11_gram5_checked box19929_11_gram6_checked

private theorem box19929_11_gram7_run : box19929_11_gram3_right.bind (run row19929Orientation.signs 0 0x0) = box19929_11_gram3_right :=
  run_from_zero row19929Orientation.signs 0 box19929_11_gram3_right

private def box19929_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram3_right 0 0 0 7 (170807508478008) false).map Grid.toRows)
private def box19929_11_gram7_left : Option (Grid 12) := box19929_11_gram7_leftRows.map Grid.ofRows
private theorem box19929_11_gram7_left_eq : splitChild? row19929Orientation.signs box19929_11_gram3_right 0 0 0 7 (170807508478008) false = box19929_11_gram7_left := by decide +kernel

private def box19929_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram3_right 0 0 0 7 (170807508478008) true).map Grid.toRows)
private def box19929_11_gram7_right : Option (Grid 12) := box19929_11_gram7_rightRows.map Grid.ofRows
private theorem box19929_11_gram7_right_eq : splitChild? row19929Orientation.signs box19929_11_gram3_right 0 0 0 7 (170807508478008) true = box19929_11_gram7_right := by decide +kernel

private def box19929_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram7_left.bind (run row19929Orientation.signs 9 0x60b2b0a3a8b090879174b083807372307130))).map Grid.toRows)
private def box19929_11_gram8_run0 : Option (Grid 12) := box19929_11_gram8_run0Rows.map Grid.ofRows
private theorem box19929_11_gram8_run0_eq : (box19929_11_gram7_left.bind (run row19929Orientation.signs 9 0x60b2b0a3a8b090879174b083807372307130)) = box19929_11_gram8_run0 := by decide +kernel

private theorem box19929_11_gram8_run : box19929_11_gram7_left.bind (run row19929Orientation.signs 9 0x60b2b0a3a8b090879174b083807372307130) = box19929_11_gram8_run0 :=
  box19929_11_gram8_run0_eq

private def box19929_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram8_run0 0 0 0 10 (-100938426884855) false).map Grid.toRows)
private def box19929_11_gram8_left : Option (Grid 12) := box19929_11_gram8_leftRows.map Grid.ofRows
private theorem box19929_11_gram8_left_eq : splitChild? row19929Orientation.signs box19929_11_gram8_run0 0 0 0 10 (-100938426884855) false = box19929_11_gram8_left := by decide +kernel

private def box19929_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram8_run0 0 0 0 10 (-100938426884855) true).map Grid.toRows)
private def box19929_11_gram8_right : Option (Grid 12) := box19929_11_gram8_rightRows.map Grid.ofRows
private theorem box19929_11_gram8_right_eq : splitChild? row19929Orientation.signs box19929_11_gram8_run0 0 0 0 10 (-100938426884855) true = box19929_11_gram8_right := by decide +kernel

private def box19929_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram8_left.bind (run row19929Orientation.signs 5 0xa83080a7a387a087a8b0))).map Grid.toRows)
private def box19929_11_gram9_run0 : Option (Grid 12) := box19929_11_gram9_run0Rows.map Grid.ofRows
private theorem box19929_11_gram9_run0_eq : (box19929_11_gram8_left.bind (run row19929Orientation.signs 5 0xa83080a7a387a087a8b0)) = box19929_11_gram9_run0 := by decide +kernel

private theorem box19929_11_gram9_run : box19929_11_gram8_left.bind (run row19929Orientation.signs 5 0xa83080a7a387a087a8b0) = box19929_11_gram9_run0 :=
  box19929_11_gram9_run0_eq

def box19929_11_gram9 : Tree 12 := .close 5 0xa83080a7a387a087a8b0
private theorem box19929_11_gram9_checked : box19929_11_gram9.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box19929_11_gram9_run (by decide +kernel)

private def box19929_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram8_right.bind (run row19929Orientation.signs 8 0x60b261a4b0a36480a130a38784a0a870))).map Grid.toRows)
private def box19929_11_gram10_run0 : Option (Grid 12) := box19929_11_gram10_run0Rows.map Grid.ofRows
private theorem box19929_11_gram10_run0_eq : (box19929_11_gram8_right.bind (run row19929Orientation.signs 8 0x60b261a4b0a36480a130a38784a0a870)) = box19929_11_gram10_run0 := by decide +kernel

private theorem box19929_11_gram10_run : box19929_11_gram8_right.bind (run row19929Orientation.signs 8 0x60b261a4b0a36480a130a38784a0a870) = box19929_11_gram10_run0 :=
  box19929_11_gram10_run0_eq

private def box19929_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram10_run0 0 0 0 7 (151915987752692) false).map Grid.toRows)
private def box19929_11_gram10_left : Option (Grid 12) := box19929_11_gram10_leftRows.map Grid.ofRows
private theorem box19929_11_gram10_left_eq : splitChild? row19929Orientation.signs box19929_11_gram10_run0 0 0 0 7 (151915987752692) false = box19929_11_gram10_left := by decide +kernel

private def box19929_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram10_run0 0 0 0 7 (151915987752692) true).map Grid.toRows)
private def box19929_11_gram10_right : Option (Grid 12) := box19929_11_gram10_rightRows.map Grid.ofRows
private theorem box19929_11_gram10_right_eq : splitChild? row19929Orientation.signs box19929_11_gram10_run0 0 0 0 7 (151915987752692) true = box19929_11_gram10_right := by decide +kernel

private def box19929_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram10_left.bind (run row19929Orientation.signs 15 0x80618690817061708130807360b2b062906292719071607176a071307210))).map Grid.toRows)
private def box19929_11_gram11_run0 : Option (Grid 12) := box19929_11_gram11_run0Rows.map Grid.ofRows
private theorem box19929_11_gram11_run0_eq : (box19929_11_gram10_left.bind (run row19929Orientation.signs 15 0x80618690817061708130807360b2b062906292719071607176a071307210)) = box19929_11_gram11_run0 := by decide +kernel

private theorem box19929_11_gram11_run : box19929_11_gram10_left.bind (run row19929Orientation.signs 15 0x80618690817061708130807360b2b062906292719071607176a071307210) = box19929_11_gram11_run0 :=
  box19929_11_gram11_run0_eq

def box19929_11_gram11 : Tree 12 := .close 15 0x80618690817061708130807360b2b062906292719071607176a071307210
private theorem box19929_11_gram11_checked : box19929_11_gram11.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box19929_11_gram11_run (by decide +kernel)

private def box19929_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram10_right.bind (run row19929Orientation.signs 21 0x61a4a16464717461a1806180a870816081307610807360b2b062869176916081647176a0618081707130))).map Grid.toRows)
private def box19929_11_gram12_run0 : Option (Grid 12) := box19929_11_gram12_run0Rows.map Grid.ofRows
private theorem box19929_11_gram12_run0_eq : (box19929_11_gram10_right.bind (run row19929Orientation.signs 21 0x61a4a16464717461a1806180a870816081307610807360b2b062869176916081647176a0618081707130)) = box19929_11_gram12_run0 := by decide +kernel

private theorem box19929_11_gram12_run : box19929_11_gram10_right.bind (run row19929Orientation.signs 21 0x61a4a16464717461a1806180a870816081307610807360b2b062869176916081647176a0618081707130) = box19929_11_gram12_run0 :=
  box19929_11_gram12_run0_eq

def box19929_11_gram12 : Tree 12 := .close 21 0x61a4a16464717461a1806180a870816081307610807360b2b062869176916081647176a0618081707130
private theorem box19929_11_gram12_checked : box19929_11_gram12.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box19929_11_gram12_run (by decide +kernel)

def box19929_11_gram10 : Tree 12 := .split 8 0x60b261a4b0a36480a130a38784a0a870 0 7 (151915987752692) box19929_11_gram11 box19929_11_gram12
private theorem box19929_11_gram10_checked : box19929_11_gram10.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box19929_11_gram10_run box19929_11_gram10_left_eq box19929_11_gram10_right_eq box19929_11_gram11_checked box19929_11_gram12_checked

def box19929_11_gram8 : Tree 12 := .split 9 0x60b2b0a3a8b090879174b083807372307130 0 10 (-100938426884855) box19929_11_gram9 box19929_11_gram10
private theorem box19929_11_gram8_checked : box19929_11_gram8.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box19929_11_gram8_run box19929_11_gram8_left_eq box19929_11_gram8_right_eq box19929_11_gram9_checked box19929_11_gram10_checked

private def box19929_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram7_right.bind (run row19929Orientation.signs 7 0x8471813090878073817072307130))).map Grid.toRows)
private def box19929_11_gram13_run0 : Option (Grid 12) := box19929_11_gram13_run0Rows.map Grid.ofRows
private theorem box19929_11_gram13_run0_eq : (box19929_11_gram7_right.bind (run row19929Orientation.signs 7 0x8471813090878073817072307130)) = box19929_11_gram13_run0 := by decide +kernel

private theorem box19929_11_gram13_run : box19929_11_gram7_right.bind (run row19929Orientation.signs 7 0x8471813090878073817072307130) = box19929_11_gram13_run0 :=
  box19929_11_gram13_run0_eq

private def box19929_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram13_run0 0 0 0 10 (-100938426884855) false).map Grid.toRows)
private def box19929_11_gram13_left : Option (Grid 12) := box19929_11_gram13_leftRows.map Grid.ofRows
private theorem box19929_11_gram13_left_eq : splitChild? row19929Orientation.signs box19929_11_gram13_run0 0 0 0 10 (-100938426884855) false = box19929_11_gram13_left := by decide +kernel

private def box19929_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram13_run0 0 0 0 10 (-100938426884855) true).map Grid.toRows)
private def box19929_11_gram13_right : Option (Grid 12) := box19929_11_gram13_rightRows.map Grid.ofRows
private theorem box19929_11_gram13_right_eq : splitChild? row19929Orientation.signs box19929_11_gram13_run0 0 0 0 10 (-100938426884855) true = box19929_11_gram13_right := by decide +kernel

private def box19929_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram13_left.bind (run row19929Orientation.signs 2 0x60b2b0a3))).map Grid.toRows)
private def box19929_11_gram14_run0 : Option (Grid 12) := box19929_11_gram14_run0Rows.map Grid.ofRows
private theorem box19929_11_gram14_run0_eq : (box19929_11_gram13_left.bind (run row19929Orientation.signs 2 0x60b2b0a3)) = box19929_11_gram14_run0 := by decide +kernel

private theorem box19929_11_gram14_run : box19929_11_gram13_left.bind (run row19929Orientation.signs 2 0x60b2b0a3) = box19929_11_gram14_run0 :=
  box19929_11_gram14_run0_eq

private def box19929_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram14_run0 0 0 0 7 (189699029203324) false).map Grid.toRows)
private def box19929_11_gram14_left : Option (Grid 12) := box19929_11_gram14_leftRows.map Grid.ofRows
private theorem box19929_11_gram14_left_eq : splitChild? row19929Orientation.signs box19929_11_gram14_run0 0 0 0 7 (189699029203324) false = box19929_11_gram14_left := by decide +kernel

private def box19929_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram14_run0 0 0 0 7 (189699029203324) true).map Grid.toRows)
private def box19929_11_gram14_right : Option (Grid 12) := box19929_11_gram14_rightRows.map Grid.ofRows
private theorem box19929_11_gram14_right_eq : splitChild? row19929Orientation.signs box19929_11_gram14_run0 0 0 0 7 (189699029203324) true = box19929_11_gram14_right := by decide +kernel

private def box19929_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram14_left.bind (run row19929Orientation.signs 32 0x60212160213061203210619721a67196a276917676a5a16561a46094a1649064a5b3a56363b2647261729062753265324081927142717261762176a08490b380a23021306320321042a621a661a4b062906276816481908160814081867192b076a072a086908490b980a18091806180a26090628691608192b086a0b980618086b975b8b7a8a38792a690a661a4b0a3a9836081a871b9806480a1806180b940a940a2308510b0a8a387a18761a460b29381908140818471a8b0b4a06480a180a87081309174b08380737130))).map Grid.toRows)
private def box19929_11_gram15_run0 : Option (Grid 12) := box19929_11_gram15_run0Rows.map Grid.ofRows
private theorem box19929_11_gram15_run0_eq : (box19929_11_gram14_left.bind (run row19929Orientation.signs 32 0x60212160213061203210619721a67196a276917676a5a16561a46094a1649064a5b3a56363b2647261729062753265324081927142717261762176a08490b380a23021306320321042a621a661a4b062906276816481908160814081867192b076a072a086908490b980a18091806180a26090628691608192b086a0b980618086b975b8b7a8a38792a690a661a4b0a3a9836081a871b9806480a1806180b940a940a2308510b0a8a387a18761a460b29381908140818471a8b0b4a06480a180a87081309174b08380737130)) = box19929_11_gram15_run0 := by decide +kernel

private def box19929_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram15_run0.bind (run row19929Orientation.signs 32 0x60212160213061203210619721a67196a276917676a5a16561a46094a1649064a5b3a56363b2647261729062753265324081927142717261762176a08490b380a23021306320321042a621a661a4b062906276816481908160814081867192b076a072a086908490b980a18091806180a26090628691608192b086a0b980618086b975b8b7a8a38792a690a6))).map Grid.toRows)
private def box19929_11_gram15_run32 : Option (Grid 12) := box19929_11_gram15_run32Rows.map Grid.ofRows
private theorem box19929_11_gram15_run32_eq : (box19929_11_gram15_run0.bind (run row19929Orientation.signs 32 0x60212160213061203210619721a67196a276917676a5a16561a46094a1649064a5b3a56363b2647261729062753265324081927142717261762176a08490b380a23021306320321042a621a661a4b062906276816481908160814081867192b076a072a086908490b980a18091806180a26090628691608192b086a0b980618086b975b8b7a8a38792a690a6)) = box19929_11_gram15_run32 := by decide +kernel

private def box19929_11_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram15_run32.bind (run row19929Orientation.signs 32 0x60212160213061203210619721a67196a276917676a5a16561a46094a1649064a5b3a56363b2647261729062753265324081927142717261762176a08490b380a23021306320321042a621a6))).map Grid.toRows)
private def box19929_11_gram15_run64 : Option (Grid 12) := box19929_11_gram15_run64Rows.map Grid.ofRows
private theorem box19929_11_gram15_run64_eq : (box19929_11_gram15_run32.bind (run row19929Orientation.signs 32 0x60212160213061203210619721a67196a276917676a5a16561a46094a1649064a5b3a56363b2647261729062753265324081927142717261762176a08490b380a23021306320321042a621a6)) = box19929_11_gram15_run64 := by decide +kernel

private def box19929_11_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram15_run64.bind (run row19929Orientation.signs 6 0x602121602130612032106197))).map Grid.toRows)
private def box19929_11_gram15_run96 : Option (Grid 12) := box19929_11_gram15_run96Rows.map Grid.ofRows
private theorem box19929_11_gram15_run96_eq : (box19929_11_gram15_run64.bind (run row19929Orientation.signs 6 0x602121602130612032106197)) = box19929_11_gram15_run96 := by decide +kernel

private theorem box19929_11_gram15_run : box19929_11_gram14_left.bind (run row19929Orientation.signs 102 0x60212160213061203210619721a67196a276917676a5a16561a46094a1649064a5b3a56363b2647261729062753265324081927142717261762176a08490b380a23021306320321042a621a661a4b062906276816481908160814081867192b076a072a086908490b980a18091806180a26090628691608192b086a0b980618086b975b8b7a8a38792a690a661a4b0a3a9836081a871b9806480a1806180b940a940a2308510b0a8a387a18761a460b29381908140818471a8b0b4a06480a180a87081309174b08380737130) = box19929_11_gram15_run96 :=
  run_from_eq row19929Orientation.signs 32 70 0x60212160213061203210619721a67196a276917676a5a16561a46094a1649064a5b3a56363b2647261729062753265324081927142717261762176a08490b380a23021306320321042a621a661a4b062906276816481908160814081867192b076a072a086908490b980a18091806180a26090628691608192b086a0b980618086b975b8b7a8a38792a690a661a4b0a3a9836081a871b9806480a1806180b940a940a2308510b0a8a387a18761a460b29381908140818471a8b0b4a06480a180a87081309174b08380737130 box19929_11_gram15_run0_eq (run_from_eq row19929Orientation.signs 32 38 0x60212160213061203210619721a67196a276917676a5a16561a46094a1649064a5b3a56363b2647261729062753265324081927142717261762176a08490b380a23021306320321042a621a661a4b062906276816481908160814081867192b076a072a086908490b980a18091806180a26090628691608192b086a0b980618086b975b8b7a8a38792a690a6 box19929_11_gram15_run32_eq (run_from_eq row19929Orientation.signs 32 6 0x60212160213061203210619721a67196a276917676a5a16561a46094a1649064a5b3a56363b2647261729062753265324081927142717261762176a08490b380a23021306320321042a621a6 box19929_11_gram15_run64_eq (box19929_11_gram15_run96_eq)))

def box19929_11_gram15 : Tree 12 := .close 102 0x60212160213061203210619721a67196a276917676a5a16561a46094a1649064a5b3a56363b2647261729062753265324081927142717261762176a08490b380a23021306320321042a621a661a4b062906276816481908160814081867192b076a072a086908490b980a18091806180a26090628691608192b086a0b980618086b975b8b7a8a38792a690a661a4b0a3a9836081a871b9806480a1806180b940a940a2308510b0a8a387a18761a460b29381908140818471a8b0b4a06480a180a87081309174b08380737130
private theorem box19929_11_gram15_checked : box19929_11_gram15.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box19929_11_gram15_run (by decide +kernel)

private def box19929_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram14_right.bind (run row19929Orientation.signs 20 0x6081619464816194403143714381908184716480618081309174a8b38073a2538471a37072307130))).map Grid.toRows)
private def box19929_11_gram16_run0 : Option (Grid 12) := box19929_11_gram16_run0Rows.map Grid.ofRows
private theorem box19929_11_gram16_run0_eq : (box19929_11_gram14_right.bind (run row19929Orientation.signs 20 0x6081619464816194403143714381908184716480618081309174a8b38073a2538471a37072307130)) = box19929_11_gram16_run0 := by decide +kernel

private theorem box19929_11_gram16_run : box19929_11_gram14_right.bind (run row19929Orientation.signs 20 0x6081619464816194403143714381908184716480618081309174a8b38073a2538471a37072307130) = box19929_11_gram16_run0 :=
  box19929_11_gram16_run0_eq

private def box19929_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram16_run0 0 0 0 10 (-118880447392153) false).map Grid.toRows)
private def box19929_11_gram16_left : Option (Grid 12) := box19929_11_gram16_leftRows.map Grid.ofRows
private theorem box19929_11_gram16_left_eq : splitChild? row19929Orientation.signs box19929_11_gram16_run0 0 0 0 10 (-118880447392153) false = box19929_11_gram16_left := by decide +kernel

private def box19929_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram16_run0 0 0 0 10 (-118880447392153) true).map Grid.toRows)
private def box19929_11_gram16_right : Option (Grid 12) := box19929_11_gram16_rightRows.map Grid.ofRows
private theorem box19929_11_gram16_right_eq : splitChild? row19929Orientation.signs box19929_11_gram16_run0 0 0 0 10 (-118880447392153) true = box19929_11_gram16_right := by decide +kernel

private def box19929_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram16_left.bind (run row19929Orientation.signs 32 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083a25393b290b261727681908192b0b98091802130321086b9b0a892a621a6429661a4a8b3a2b3b25390b26172a971a87192b076a072a0b980a180a23021303210b0a8a38792a642a621a661a4a8b3a2b3b25390b26172906260326081a971a87192b086a076a063a072a032a0b980a180a230213086b9b0a8a38792a661a4a2b39062603264816081a871927186a063a072a032a0b980a180b940a230b0a8a38792a661a4a2b361726032a871a8b076a0b4a063a072a0a180a870a370a270a940))).map Grid.toRows)
private def box19929_11_gram17_run0 : Option (Grid 12) := box19929_11_gram17_run0Rows.map Grid.ofRows
private theorem box19929_11_gram17_run0_eq : (box19929_11_gram16_left.bind (run row19929Orientation.signs 32 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083a25393b290b261727681908192b0b98091802130321086b9b0a892a621a6429661a4a8b3a2b3b25390b26172a971a87192b076a072a0b980a180a23021303210b0a8a38792a642a621a661a4a8b3a2b3b25390b26172906260326081a971a87192b086a076a063a072a032a0b980a180a230213086b9b0a8a38792a661a4a2b39062603264816081a871927186a063a072a032a0b980a180b940a230b0a8a38792a661a4a2b361726032a871a8b076a0b4a063a072a0a180a870a370a270a940)) = box19929_11_gram17_run0 := by decide +kernel

private def box19929_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram17_run0.bind (run row19929Orientation.signs 32 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083a25393b290b261727681908192b0b98091802130321086b9b0a892a621a6429661a4a8b3a2b3b25390b26172a971a87192b076a072a0b980a180a23021303210b0a8a38792a642a621a661a4a8b3a2b3b25390b26172906260326081a971a87192b086a076a063a072a032a0b980a180a230213086b9b0a8a38792a661a4a2b3))).map Grid.toRows)
private def box19929_11_gram17_run32 : Option (Grid 12) := box19929_11_gram17_run32Rows.map Grid.ofRows
private theorem box19929_11_gram17_run32_eq : (box19929_11_gram17_run0.bind (run row19929Orientation.signs 32 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083a25393b290b261727681908192b0b98091802130321086b9b0a892a621a6429661a4a8b3a2b3b25390b26172a971a87192b076a072a0b980a180a23021303210b0a8a38792a642a621a661a4a8b3a2b3b25390b26172906260326081a971a87192b086a076a063a072a032a0b980a180a230213086b9b0a8a38792a661a4a2b3)) = box19929_11_gram17_run32 := by decide +kernel

private def box19929_11_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram17_run32.bind (run row19929Orientation.signs 32 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083a25393b290b261727681908192b0b98091802130321086b9b0a892a621a6429661a4a8b3a2b3b25390b26172a971a87192b076a072a0b980a180a23021303210))).map Grid.toRows)
private def box19929_11_gram17_run64 : Option (Grid 12) := box19929_11_gram17_run64Rows.map Grid.ofRows
private theorem box19929_11_gram17_run64_eq : (box19929_11_gram17_run32.bind (run row19929Orientation.signs 32 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083a25393b290b261727681908192b0b98091802130321086b9b0a892a621a6429661a4a8b3a2b3b25390b26172a971a87192b076a072a0b980a180a23021303210)) = box19929_11_gram17_run64 := by decide +kernel

private def box19929_11_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram17_run64.bind (run row19929Orientation.signs 18 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083))).map Grid.toRows)
private def box19929_11_gram17_run96 : Option (Grid 12) := box19929_11_gram17_run96Rows.map Grid.ofRows
private theorem box19929_11_gram17_run96_eq : (box19929_11_gram17_run64.bind (run row19929Orientation.signs 18 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083)) = box19929_11_gram17_run96 := by decide +kernel

private theorem box19929_11_gram17_run : box19929_11_gram16_left.bind (run row19929Orientation.signs 114 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083a25393b290b261727681908192b0b98091802130321086b9b0a892a621a6429661a4a8b3a2b3b25390b26172a971a87192b076a072a0b980a180a23021303210b0a8a38792a642a621a661a4a8b3a2b3b25390b26172906260326081a971a87192b086a076a063a072a032a0b980a180a230213086b9b0a8a38792a661a4a2b39062603264816081a871927186a063a072a032a0b980a180b940a230b0a8a38792a661a4a2b361726032a871a8b076a0b4a063a072a0a180a870a370a270a940) = box19929_11_gram17_run96 :=
  run_from_eq row19929Orientation.signs 32 82 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083a25393b290b261727681908192b0b98091802130321086b9b0a892a621a6429661a4a8b3a2b3b25390b26172a971a87192b076a072a0b980a180a23021303210b0a8a38792a642a621a661a4a8b3a2b3b25390b26172906260326081a971a87192b086a076a063a072a032a0b980a180a230213086b9b0a8a38792a661a4a2b39062603264816081a871927186a063a072a032a0b980a180b940a230b0a8a38792a661a4a2b361726032a871a8b076a0b4a063a072a0a180a870a370a270a940 box19929_11_gram17_run0_eq (run_from_eq row19929Orientation.signs 32 50 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083a25393b290b261727681908192b0b98091802130321086b9b0a892a621a6429661a4a8b3a2b3b25390b26172a971a87192b076a072a0b980a180a23021303210b0a8a38792a642a621a661a4a8b3a2b3b25390b26172906260326081a971a87192b086a076a063a072a032a0b980a180a230213086b9b0a8a38792a661a4a2b3 box19929_11_gram17_run32_eq (run_from_eq row19929Orientation.signs 32 18 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083a25393b290b261727681908192b0b98091802130321086b9b0a892a621a6429661a4a8b3a2b3b25390b26172a971a87192b076a072a0b980a180a23021303210 box19929_11_gram17_run64_eq (box19929_11_gram17_run96_eq)))

def box19929_11_gram17 : Tree 12 := .close 114 0x43212130321042a621a6a29692b3b25393b26172b980a9407240a2302130321021a69083a25393b290b261727681908192b0b98091802130321086b9b0a892a621a6429661a4a8b3a2b3b25390b26172a971a87192b076a072a0b980a180a23021303210b0a8a38792a642a621a661a4a8b3a2b3b25390b26172906260326081a971a87192b086a076a063a072a032a0b980a180a230213086b9b0a8a38792a661a4a2b39062603264816081a871927186a063a072a032a0b980a180b940a230b0a8a38792a661a4a2b361726032a871a8b076a0b4a063a072a0a180a870a370a270a940
private theorem box19929_11_gram17_checked : box19929_11_gram17.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box19929_11_gram17_run (by decide +kernel)

private def box19929_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram16_right.bind (run row19929Orientation.signs 32 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b062906264819281608176a032a0b980a26082407240213086b942a68273b253215360b26172b06290626481928160818261423176a032a0b980a26082407240a230213086b942a68273b2536172b062906264819281608176a032a0b980a260824060b26172b062906292816081423176a082407240a230213086b942a68273b2532153423132a0b980a26060b26172b06264816081213086b942a6b253617276a072a032a0b980a260b940b0626081618086b961a460b26481b940a230a13061a4b0a3b4a0a370a130))).map Grid.toRows)
private def box19929_11_gram18_run0 : Option (Grid 12) := box19929_11_gram18_run0Rows.map Grid.ofRows
private theorem box19929_11_gram18_run0_eq : (box19929_11_gram16_right.bind (run row19929Orientation.signs 32 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b062906264819281608176a032a0b980a26082407240213086b942a68273b253215360b26172b06290626481928160818261423176a032a0b980a26082407240a230213086b942a68273b2536172b062906264819281608176a032a0b980a260824060b26172b062906292816081423176a082407240a230213086b942a68273b2532153423132a0b980a26060b26172b06264816081213086b942a6b253617276a072a032a0b980a260b940b0626081618086b961a460b26481b940a230a13061a4b0a3b4a0a370a130)) = box19929_11_gram18_run0 := by decide +kernel

private def box19929_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram18_run0.bind (run row19929Orientation.signs 32 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b062906264819281608176a032a0b980a26082407240213086b942a68273b253215360b26172b06290626481928160818261423176a032a0b980a26082407240a230213086b942a68273b2536172b062906264819281608176a032a0b980a260824060b26172b062906292816081423176a082407240a230213086b942a68273b2532153423132a0b980))).map Grid.toRows)
private def box19929_11_gram18_run32 : Option (Grid 12) := box19929_11_gram18_run32Rows.map Grid.ofRows
private theorem box19929_11_gram18_run32_eq : (box19929_11_gram18_run0.bind (run row19929Orientation.signs 32 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b062906264819281608176a032a0b980a26082407240213086b942a68273b253215360b26172b06290626481928160818261423176a032a0b980a26082407240a230213086b942a68273b2536172b062906264819281608176a032a0b980a260824060b26172b062906292816081423176a082407240a230213086b942a68273b2532153423132a0b980)) = box19929_11_gram18_run32 := by decide +kernel

private def box19929_11_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram18_run32.bind (run row19929Orientation.signs 32 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b062906264819281608176a032a0b980a26082407240213086b942a68273b253215360b26172b06290626481928160818261423176a032a0b980a26082407240a230213086b942a68273))).map Grid.toRows)
private def box19929_11_gram18_run64 : Option (Grid 12) := box19929_11_gram18_run64Rows.map Grid.ofRows
private theorem box19929_11_gram18_run64_eq : (box19929_11_gram18_run32.bind (run row19929Orientation.signs 32 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b062906264819281608176a032a0b980a26082407240213086b942a68273b253215360b26172b06290626481928160818261423176a032a0b980a26082407240a230213086b942a68273)) = box19929_11_gram18_run64 := by decide +kernel

private def box19929_11_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram18_run64.bind (run row19929Orientation.signs 32 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b0629062648192816081))).map Grid.toRows)
private def box19929_11_gram18_run96 : Option (Grid 12) := box19929_11_gram18_run96Rows.map Grid.ofRows
private theorem box19929_11_gram18_run96_eq : (box19929_11_gram18_run64.bind (run row19929Orientation.signs 32 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b0629062648192816081)) = box19929_11_gram18_run96 := by decide +kernel

private def box19929_11_gram18_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram18_run96.bind (run row19929Orientation.signs 13 0x86b942a6215360b261726481608176a032a0b980a2607240a230))).map Grid.toRows)
private def box19929_11_gram18_run128 : Option (Grid 12) := box19929_11_gram18_run128Rows.map Grid.ofRows
private theorem box19929_11_gram18_run128_eq : (box19929_11_gram18_run96.bind (run row19929Orientation.signs 13 0x86b942a6215360b261726481608176a032a0b980a2607240a230)) = box19929_11_gram18_run128 := by decide +kernel

private theorem box19929_11_gram18_run : box19929_11_gram16_right.bind (run row19929Orientation.signs 141 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b062906264819281608176a032a0b980a26082407240213086b942a68273b253215360b26172b06290626481928160818261423176a032a0b980a26082407240a230213086b942a68273b2536172b062906264819281608176a032a0b980a260824060b26172b062906292816081423176a082407240a230213086b942a68273b2532153423132a0b980a26060b26172b06264816081213086b942a6b253617276a072a032a0b980a260b940b0626081618086b961a460b26481b940a230a13061a4b0a3b4a0a370a130) = box19929_11_gram18_run128 :=
  run_from_eq row19929Orientation.signs 32 109 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b062906264819281608176a032a0b980a26082407240213086b942a68273b253215360b26172b06290626481928160818261423176a032a0b980a26082407240a230213086b942a68273b2536172b062906264819281608176a032a0b980a260824060b26172b062906292816081423176a082407240a230213086b942a68273b2532153423132a0b980a26060b26172b06264816081213086b942a6b253617276a072a032a0b980a260b940b0626081618086b961a460b26481b940a230a13061a4b0a3b4a0a370a130 box19929_11_gram18_run0_eq (run_from_eq row19929Orientation.signs 32 77 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b062906264819281608176a032a0b980a26082407240213086b942a68273b253215360b26172b06290626481928160818261423176a032a0b980a26082407240a230213086b942a68273b2536172b062906264819281608176a032a0b980a260824060b26172b062906292816081423176a082407240a230213086b942a68273b2532153423132a0b980 box19929_11_gram18_run32_eq (run_from_eq row19929Orientation.signs 32 45 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b062906264819281608176a032a0b980a26082407240213086b942a68273b253215360b26172b06290626481928160818261423176a032a0b980a26082407240a230213086b942a68273 box19929_11_gram18_run64_eq (run_from_eq row19929Orientation.signs 32 13 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b0629062648192816081 box19929_11_gram18_run96_eq (box19929_11_gram18_run128_eq))))

private def box19929_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram18_run128 0 0 0 7 (199144789565982) false).map Grid.toRows)
private def box19929_11_gram18_left : Option (Grid 12) := box19929_11_gram18_leftRows.map Grid.ofRows
private theorem box19929_11_gram18_left_eq : splitChild? row19929Orientation.signs box19929_11_gram18_run128 0 0 0 7 (199144789565982) false = box19929_11_gram18_left := by decide +kernel

private def box19929_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram18_run128 0 0 0 7 (199144789565982) true).map Grid.toRows)
private def box19929_11_gram18_right : Option (Grid 12) := box19929_11_gram18_rightRows.map Grid.ofRows
private theorem box19929_11_gram18_right_eq : splitChild? row19929Orientation.signs box19929_11_gram18_run128 0 0 0 7 (199144789565982) true = box19929_11_gram18_right := by decide +kernel

private def box19929_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram18_left.bind (run row19929Orientation.signs 18 0x7261724176a072402130321042a621a661a46172603276a063a0a180a870a370a2707240))).map Grid.toRows)
private def box19929_11_gram19_run0 : Option (Grid 12) := box19929_11_gram19_run0Rows.map Grid.ofRows
private theorem box19929_11_gram19_run0_eq : (box19929_11_gram18_left.bind (run row19929Orientation.signs 18 0x7261724176a072402130321042a621a661a46172603276a063a0a180a870a370a2707240)) = box19929_11_gram19_run0 := by decide +kernel

private theorem box19929_11_gram19_run : box19929_11_gram18_left.bind (run row19929Orientation.signs 18 0x7261724176a072402130321042a621a661a46172603276a063a0a180a870a370a2707240) = box19929_11_gram19_run0 :=
  box19929_11_gram19_run0_eq

def box19929_11_gram19 : Tree 12 := .close 18 0x7261724176a072402130321042a621a661a46172603276a063a0a180a870a370a2707240
private theorem box19929_11_gram19_checked : box19929_11_gram19.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box19929_11_gram19_run (by decide +kernel)

private def box19929_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram18_right.bind (run row19929Orientation.signs 20 0x72412130321042a621a6a263617276816481847176a032a0a370a270a26072407230713021306320))).map Grid.toRows)
private def box19929_11_gram20_run0 : Option (Grid 12) := box19929_11_gram20_run0Rows.map Grid.ofRows
private theorem box19929_11_gram20_run0_eq : (box19929_11_gram18_right.bind (run row19929Orientation.signs 20 0x72412130321042a621a6a263617276816481847176a032a0a370a270a26072407230713021306320)) = box19929_11_gram20_run0 := by decide +kernel

private theorem box19929_11_gram20_run : box19929_11_gram18_right.bind (run row19929Orientation.signs 20 0x72412130321042a621a6a263617276816481847176a032a0a370a270a26072407230713021306320) = box19929_11_gram20_run0 :=
  box19929_11_gram20_run0_eq

def box19929_11_gram20 : Tree 12 := .close 20 0x72412130321042a621a6a263617276816481847176a032a0a370a270a26072407230713021306320
private theorem box19929_11_gram20_checked : box19929_11_gram20.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box19929_11_gram20_run (by decide +kernel)

def box19929_11_gram18 : Tree 12 := .split 141 0x86b942a6215360b261726481608176a032a0b980a2607240a230213086b942a6b253215360b26172b062906264819281608176a032a0b980a26082407240a230213086b942a68273b253215360b26172b062906264819281608176a032a0b980a26082407240213086b942a68273b253215360b26172b06290626481928160818261423176a032a0b980a26082407240a230213086b942a68273b2536172b062906264819281608176a032a0b980a260824060b26172b062906292816081423176a082407240a230213086b942a68273b2532153423132a0b980a26060b26172b06264816081213086b942a6b253617276a072a032a0b980a260b940b0626081618086b961a460b26481b940a230a13061a4b0a3b4a0a370a130 0 7 (199144789565982) box19929_11_gram19 box19929_11_gram20
private theorem box19929_11_gram18_checked : box19929_11_gram18.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box19929_11_gram18_run box19929_11_gram18_left_eq box19929_11_gram18_right_eq box19929_11_gram19_checked box19929_11_gram20_checked

def box19929_11_gram16 : Tree 12 := .split 20 0x6081619464816194403143714381908184716480618081309174a8b38073a2538471a37072307130 0 10 (-118880447392153) box19929_11_gram17 box19929_11_gram18
private theorem box19929_11_gram16_checked : box19929_11_gram16.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box19929_11_gram16_run box19929_11_gram16_left_eq box19929_11_gram16_right_eq box19929_11_gram17_checked box19929_11_gram18_checked

def box19929_11_gram14 : Tree 12 := .split 2 0x60b2b0a3 0 7 (189699029203324) box19929_11_gram15 box19929_11_gram16
private theorem box19929_11_gram14_checked : box19929_11_gram14.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box19929_11_gram14_run box19929_11_gram14_left_eq box19929_11_gram14_right_eq box19929_11_gram15_checked box19929_11_gram16_checked

private def box19929_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram13_right.bind (run row19929Orientation.signs 32 0x61a460b2b0626081648061a460b2b06260816480618061a460b2b0626081648061a460b2b06260816480618060b2b062608161a46480618060b2b062608161a46480618060b2b062608161a46480618060b2b0a3a130))).map Grid.toRows)
private def box19929_11_gram21_run0 : Option (Grid 12) := box19929_11_gram21_run0Rows.map Grid.ofRows
private theorem box19929_11_gram21_run0_eq : (box19929_11_gram13_right.bind (run row19929Orientation.signs 32 0x61a460b2b0626081648061a460b2b06260816480618061a460b2b0626081648061a460b2b06260816480618060b2b062608161a46480618060b2b062608161a46480618060b2b062608161a46480618060b2b0a3a130)) = box19929_11_gram21_run0 := by decide +kernel

private def box19929_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram21_run0.bind (run row19929Orientation.signs 11 0x61a460b2b0626081648061a460b2b062608164806180))).map Grid.toRows)
private def box19929_11_gram21_run32 : Option (Grid 12) := box19929_11_gram21_run32Rows.map Grid.ofRows
private theorem box19929_11_gram21_run32_eq : (box19929_11_gram21_run0.bind (run row19929Orientation.signs 11 0x61a460b2b0626081648061a460b2b062608164806180)) = box19929_11_gram21_run32 := by decide +kernel

private theorem box19929_11_gram21_run : box19929_11_gram13_right.bind (run row19929Orientation.signs 43 0x61a460b2b0626081648061a460b2b06260816480618061a460b2b0626081648061a460b2b06260816480618060b2b062608161a46480618060b2b062608161a46480618060b2b062608161a46480618060b2b0a3a130) = box19929_11_gram21_run32 :=
  run_from_eq row19929Orientation.signs 32 11 0x61a460b2b0626081648061a460b2b06260816480618061a460b2b0626081648061a460b2b06260816480618060b2b062608161a46480618060b2b062608161a46480618060b2b062608161a46480618060b2b0a3a130 box19929_11_gram21_run0_eq (box19929_11_gram21_run32_eq)

private def box19929_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram21_run32 0 0 0 7 (189699029203324) false).map Grid.toRows)
private def box19929_11_gram21_left : Option (Grid 12) := box19929_11_gram21_leftRows.map Grid.ofRows
private theorem box19929_11_gram21_left_eq : splitChild? row19929Orientation.signs box19929_11_gram21_run32 0 0 0 7 (189699029203324) false = box19929_11_gram21_left := by decide +kernel

private def box19929_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_11_gram21_run32 0 0 0 7 (189699029203324) true).map Grid.toRows)
private def box19929_11_gram21_right : Option (Grid 12) := box19929_11_gram21_rightRows.map Grid.ofRows
private theorem box19929_11_gram21_right_eq : splitChild? row19929Orientation.signs box19929_11_gram21_run32 0 0 0 7 (189699029203324) true = box19929_11_gram21_right := by decide +kernel

private def box19929_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram21_left.bind (run row19929Orientation.signs 32 0xa074a073a372a34274324081427172418421742143218490a26072402130321042a62174a2b38273b25360b2906260814081427192b032a08490b9806180a26072402130321042a62174a2b3b253b0629062869160819271427132a06180a260724042a68691608164a072a064806180a26061a460a460b2b0628691648190816081408184716180a130813061a49174a2b3b083807360b2b062608164806180a3707130))).map Grid.toRows)
private def box19929_11_gram22_run0 : Option (Grid 12) := box19929_11_gram22_run0Rows.map Grid.ofRows
private theorem box19929_11_gram22_run0_eq : (box19929_11_gram21_left.bind (run row19929Orientation.signs 32 0xa074a073a372a34274324081427172418421742143218490a26072402130321042a62174a2b38273b25360b2906260814081427192b032a08490b9806180a26072402130321042a62174a2b3b253b0629062869160819271427132a06180a260724042a68691608164a072a064806180a26061a460a460b2b0628691648190816081408184716180a130813061a49174a2b3b083807360b2b062608164806180a3707130)) = box19929_11_gram22_run0 := by decide +kernel

private def box19929_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram22_run0.bind (run row19929Orientation.signs 32 0xa074a073a372a34274324081427172418421742143218490a26072402130321042a62174a2b38273b25360b2906260814081427192b032a08490b9806180a26072402130321042a62174a2b3b253b0629062869160819271427132a06180a260724042a6))).map Grid.toRows)
private def box19929_11_gram22_run32 : Option (Grid 12) := box19929_11_gram22_run32Rows.map Grid.ofRows
private theorem box19929_11_gram22_run32_eq : (box19929_11_gram22_run0.bind (run row19929Orientation.signs 32 0xa074a073a372a34274324081427172418421742143218490a26072402130321042a62174a2b38273b25360b2906260814081427192b032a08490b9806180a26072402130321042a62174a2b3b253b0629062869160819271427132a06180a260724042a6)) = box19929_11_gram22_run32 := by decide +kernel

private def box19929_11_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram22_run32.bind (run row19929Orientation.signs 18 0xa074a073a372a34274324081427172418421742143218490a26072402130321042a62174))).map Grid.toRows)
private def box19929_11_gram22_run64 : Option (Grid 12) := box19929_11_gram22_run64Rows.map Grid.ofRows
private theorem box19929_11_gram22_run64_eq : (box19929_11_gram22_run32.bind (run row19929Orientation.signs 18 0xa074a073a372a34274324081427172418421742143218490a26072402130321042a62174)) = box19929_11_gram22_run64 := by decide +kernel

private theorem box19929_11_gram22_run : box19929_11_gram21_left.bind (run row19929Orientation.signs 82 0xa074a073a372a34274324081427172418421742143218490a26072402130321042a62174a2b38273b25360b2906260814081427192b032a08490b9806180a26072402130321042a62174a2b3b253b0629062869160819271427132a06180a260724042a68691608164a072a064806180a26061a460a460b2b0628691648190816081408184716180a130813061a49174a2b3b083807360b2b062608164806180a3707130) = box19929_11_gram22_run64 :=
  run_from_eq row19929Orientation.signs 32 50 0xa074a073a372a34274324081427172418421742143218490a26072402130321042a62174a2b38273b25360b2906260814081427192b032a08490b9806180a26072402130321042a62174a2b3b253b0629062869160819271427132a06180a260724042a68691608164a072a064806180a26061a460a460b2b0628691648190816081408184716180a130813061a49174a2b3b083807360b2b062608164806180a3707130 box19929_11_gram22_run0_eq (run_from_eq row19929Orientation.signs 32 18 0xa074a073a372a34274324081427172418421742143218490a26072402130321042a62174a2b38273b25360b2906260814081427192b032a08490b9806180a26072402130321042a62174a2b3b253b0629062869160819271427132a06180a260724042a6 box19929_11_gram22_run32_eq (box19929_11_gram22_run64_eq))

def box19929_11_gram22 : Tree 12 := .close 82 0xa074a073a372a34274324081427172418421742143218490a26072402130321042a62174a2b38273b25360b2906260814081427192b032a08490b9806180a26072402130321042a62174a2b3b253b0629062869160819271427132a06180a260724042a68691608164a072a064806180a26061a460a460b2b0628691648190816081408184716180a130813061a49174a2b3b083807360b2b062608164806180a3707130
private theorem box19929_11_gram22_checked : box19929_11_gram22.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box19929_11_gram22_run (by decide +kernel)

private def box19929_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram21_right.bind (run row19929Orientation.signs 32 0x431040a660a460b24031432164a02130321042a62174b0a3b253a25360b2403132a07240a38742a6a5b3a2b3b0a3a873b2534371423164a0a2604210a38760a460b2b06264814381608140818471a8308130b0a3a8738073a37072307130))).map Grid.toRows)
private def box19929_11_gram23_run0 : Option (Grid 12) := box19929_11_gram23_run0Rows.map Grid.ofRows
private theorem box19929_11_gram23_run0_eq : (box19929_11_gram21_right.bind (run row19929Orientation.signs 32 0x431040a660a460b24031432164a02130321042a62174b0a3b253a25360b2403132a07240a38742a6a5b3a2b3b0a3a873b2534371423164a0a2604210a38760a460b2b06264814381608140818471a8308130b0a3a8738073a37072307130)) = box19929_11_gram23_run0 := by decide +kernel

private def box19929_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_11_gram23_run0.bind (run row19929Orientation.signs 15 0x431040a660a460b24031432164a02130321042a62174b0a3b253a25360b2))).map Grid.toRows)
private def box19929_11_gram23_run32 : Option (Grid 12) := box19929_11_gram23_run32Rows.map Grid.ofRows
private theorem box19929_11_gram23_run32_eq : (box19929_11_gram23_run0.bind (run row19929Orientation.signs 15 0x431040a660a460b24031432164a02130321042a62174b0a3b253a25360b2)) = box19929_11_gram23_run32 := by decide +kernel

private theorem box19929_11_gram23_run : box19929_11_gram21_right.bind (run row19929Orientation.signs 47 0x431040a660a460b24031432164a02130321042a62174b0a3b253a25360b2403132a07240a38742a6a5b3a2b3b0a3a873b2534371423164a0a2604210a38760a460b2b06264814381608140818471a8308130b0a3a8738073a37072307130) = box19929_11_gram23_run32 :=
  run_from_eq row19929Orientation.signs 32 15 0x431040a660a460b24031432164a02130321042a62174b0a3b253a25360b2403132a07240a38742a6a5b3a2b3b0a3a873b2534371423164a0a2604210a38760a460b2b06264814381608140818471a8308130b0a3a8738073a37072307130 box19929_11_gram23_run0_eq (box19929_11_gram23_run32_eq)

def box19929_11_gram23 : Tree 12 := .close 47 0x431040a660a460b24031432164a02130321042a62174b0a3b253a25360b2403132a07240a38742a6a5b3a2b3b0a3a873b2534371423164a0a2604210a38760a460b2b06264814381608140818471a8308130b0a3a8738073a37072307130
private theorem box19929_11_gram23_checked : box19929_11_gram23.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box19929_11_gram23_run (by decide +kernel)

def box19929_11_gram21 : Tree 12 := .split 43 0x61a460b2b0626081648061a460b2b06260816480618061a460b2b0626081648061a460b2b06260816480618060b2b062608161a46480618060b2b062608161a46480618060b2b062608161a46480618060b2b0a3a130 0 7 (189699029203324) box19929_11_gram22 box19929_11_gram23
private theorem box19929_11_gram21_checked : box19929_11_gram21.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box19929_11_gram21_run box19929_11_gram21_left_eq box19929_11_gram21_right_eq box19929_11_gram22_checked box19929_11_gram23_checked

def box19929_11_gram13 : Tree 12 := .split 7 0x8471813090878073817072307130 0 10 (-100938426884855) box19929_11_gram14 box19929_11_gram21
private theorem box19929_11_gram13_checked : box19929_11_gram13.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box19929_11_gram13_run box19929_11_gram13_left_eq box19929_11_gram13_right_eq box19929_11_gram14_checked box19929_11_gram21_checked

def box19929_11_gram7 : Tree 12 := .split 0 0x0 0 7 (170807508478008) box19929_11_gram8 box19929_11_gram13
private theorem box19929_11_gram7_checked : box19929_11_gram7.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box19929_11_gram7_run box19929_11_gram7_left_eq box19929_11_gram7_right_eq box19929_11_gram8_checked box19929_11_gram13_checked

def box19929_11_gram3 : Tree 12 := .split 5 0xa387a873a387a8b3a873 0 10 (-136822467899450) box19929_11_gram4 box19929_11_gram7
theorem box19929_11_gram3_checked : box19929_11_gram3.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box19929_11_gram3_run box19929_11_gram3_left_eq box19929_11_gram3_right_eq box19929_11_gram4_checked box19929_11_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

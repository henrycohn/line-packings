module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box12.Bounds

/-! # Gram checks for row 19929 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19929_12_gram7_run : box19929_12_gram3_right.bind (run row19929Orientation.signs 0 0x0) = box19929_12_gram3_right :=
  run_from_zero row19929Orientation.signs 0 box19929_12_gram3_right

private def box19929_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram3_right 0 0 0 7 (170467560315835) false).map Grid.toRows)
private def box19929_12_gram7_left : Option (Grid 12) := box19929_12_gram7_leftRows.map Grid.ofRows
private theorem box19929_12_gram7_left_eq : splitChild? row19929Orientation.signs box19929_12_gram3_right 0 0 0 7 (170467560315835) false = box19929_12_gram7_left := by decide +kernel

private def box19929_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram3_right 0 0 0 7 (170467560315835) true).map Grid.toRows)
private def box19929_12_gram7_right : Option (Grid 12) := box19929_12_gram7_rightRows.map Grid.ofRows
private theorem box19929_12_gram7_right_eq : splitChild? row19929Orientation.signs box19929_12_gram3_right 0 0 0 7 (170467560315835) true = box19929_12_gram7_right := by decide +kernel

private def box19929_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram7_left.bind (run row19929Orientation.signs 11 0x60b2b0a3a387a8b0a87090879174b083807372307130))).map Grid.toRows)
private def box19929_12_gram8_run0 : Option (Grid 12) := box19929_12_gram8_run0Rows.map Grid.ofRows
private theorem box19929_12_gram8_run0_eq : (box19929_12_gram7_left.bind (run row19929Orientation.signs 11 0x60b2b0a3a387a8b0a87090879174b083807372307130)) = box19929_12_gram8_run0 := by decide +kernel

private theorem box19929_12_gram8_run : box19929_12_gram7_left.bind (run row19929Orientation.signs 11 0x60b2b0a3a387a8b0a87090879174b083807372307130) = box19929_12_gram8_run0 :=
  box19929_12_gram8_run0_eq

private def box19929_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram8_run0 0 0 0 10 (-99282966148598) false).map Grid.toRows)
private def box19929_12_gram8_left : Option (Grid 12) := box19929_12_gram8_leftRows.map Grid.ofRows
private theorem box19929_12_gram8_left_eq : splitChild? row19929Orientation.signs box19929_12_gram8_run0 0 0 0 10 (-99282966148598) false = box19929_12_gram8_left := by decide +kernel

private def box19929_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram8_run0 0 0 0 10 (-99282966148598) true).map Grid.toRows)
private def box19929_12_gram8_right : Option (Grid 12) := box19929_12_gram8_rightRows.map Grid.ofRows
private theorem box19929_12_gram8_right_eq : splitChild? row19929Orientation.signs box19929_12_gram8_run0 0 0 0 10 (-99282966148598) true = box19929_12_gram8_right := by decide +kernel

private def box19929_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram8_left.bind (run row19929Orientation.signs 5 0xa83080a7a387a087a8b0))).map Grid.toRows)
private def box19929_12_gram9_run0 : Option (Grid 12) := box19929_12_gram9_run0Rows.map Grid.ofRows
private theorem box19929_12_gram9_run0_eq : (box19929_12_gram8_left.bind (run row19929Orientation.signs 5 0xa83080a7a387a087a8b0)) = box19929_12_gram9_run0 := by decide +kernel

private theorem box19929_12_gram9_run : box19929_12_gram8_left.bind (run row19929Orientation.signs 5 0xa83080a7a387a087a8b0) = box19929_12_gram9_run0 :=
  box19929_12_gram9_run0_eq

def box19929_12_gram9 : Tree 12 := .close 5 0xa83080a7a387a087a8b0
private theorem box19929_12_gram9_checked : box19929_12_gram9.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box19929_12_gram9_run (by decide +kernel)

private def box19929_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram8_right.bind (run row19929Orientation.signs 4 0x61a46480a13084a0))).map Grid.toRows)
private def box19929_12_gram10_run0 : Option (Grid 12) := box19929_12_gram10_run0Rows.map Grid.ofRows
private theorem box19929_12_gram10_run0_eq : (box19929_12_gram8_right.bind (run row19929Orientation.signs 4 0x61a46480a13084a0)) = box19929_12_gram10_run0 := by decide +kernel

private theorem box19929_12_gram10_run : box19929_12_gram8_right.bind (run row19929Orientation.signs 4 0x61a46480a13084a0) = box19929_12_gram10_run0 :=
  box19929_12_gram10_run0_eq

private def box19929_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram10_run0 0 0 0 7 (151221347555966) false).map Grid.toRows)
private def box19929_12_gram10_left : Option (Grid 12) := box19929_12_gram10_leftRows.map Grid.ofRows
private theorem box19929_12_gram10_left_eq : splitChild? row19929Orientation.signs box19929_12_gram10_run0 0 0 0 7 (151221347555966) false = box19929_12_gram10_left := by decide +kernel

private def box19929_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram10_run0 0 0 0 7 (151221347555966) true).map Grid.toRows)
private def box19929_12_gram10_right : Option (Grid 12) := box19929_12_gram10_rightRows.map Grid.ofRows
private theorem box19929_12_gram10_right_eq : splitChild? row19929Orientation.signs box19929_12_gram10_run0 0 0 0 7 (151221347555966) true = box19929_12_gram10_right := by decide +kernel

private def box19929_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram10_left.bind (run row19929Orientation.signs 29 0x40969086609460b2b06290629271907186a086909180a8706470817060a49174b0838173807360b2b0629062927190716071407176a071307210))).map Grid.toRows)
private def box19929_12_gram11_run0 : Option (Grid 12) := box19929_12_gram11_run0Rows.map Grid.ofRows
private theorem box19929_12_gram11_run0_eq : (box19929_12_gram10_left.bind (run row19929Orientation.signs 29 0x40969086609460b2b06290629271907186a086909180a8706470817060a49174b0838173807360b2b0629062927190716071407176a071307210)) = box19929_12_gram11_run0 := by decide +kernel

private theorem box19929_12_gram11_run : box19929_12_gram10_left.bind (run row19929Orientation.signs 29 0x40969086609460b2b06290629271907186a086909180a8706470817060a49174b0838173807360b2b0629062927190716071407176a071307210) = box19929_12_gram11_run0 :=
  box19929_12_gram11_run0_eq

def box19929_12_gram11 : Tree 12 := .close 29 0x40969086609460b2b06290629271907186a086909180a8706470817060a49174b0838173807360b2b0629062927190716071407176a071307210
private theorem box19929_12_gram11_checked : box19929_12_gram11.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box19929_12_gram11_run (by decide +kernel)

private def box19929_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram10_right.bind (run row19929Orientation.signs 30 0x40969086908160814081869084908160861061a460b2b062906286919081608192719071a1806180a13081307210a3879174b0838073a87081707130))).map Grid.toRows)
private def box19929_12_gram12_run0 : Option (Grid 12) := box19929_12_gram12_run0Rows.map Grid.ofRows
private theorem box19929_12_gram12_run0_eq : (box19929_12_gram10_right.bind (run row19929Orientation.signs 30 0x40969086908160814081869084908160861061a460b2b062906286919081608192719071a1806180a13081307210a3879174b0838073a87081707130)) = box19929_12_gram12_run0 := by decide +kernel

private theorem box19929_12_gram12_run : box19929_12_gram10_right.bind (run row19929Orientation.signs 30 0x40969086908160814081869084908160861061a460b2b062906286919081608192719071a1806180a13081307210a3879174b0838073a87081707130) = box19929_12_gram12_run0 :=
  box19929_12_gram12_run0_eq

def box19929_12_gram12 : Tree 12 := .close 30 0x40969086908160814081869084908160861061a460b2b062906286919081608192719071a1806180a13081307210a3879174b0838073a87081707130
private theorem box19929_12_gram12_checked : box19929_12_gram12.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box19929_12_gram12_run (by decide +kernel)

def box19929_12_gram10 : Tree 12 := .split 4 0x61a46480a13084a0 0 7 (151221347555966) box19929_12_gram11 box19929_12_gram12
private theorem box19929_12_gram10_checked : box19929_12_gram10.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box19929_12_gram10_run box19929_12_gram10_left_eq box19929_12_gram10_right_eq box19929_12_gram11_checked box19929_12_gram12_checked

def box19929_12_gram8 : Tree 12 := .split 11 0x60b2b0a3a387a8b0a87090879174b083807372307130 0 10 (-99282966148598) box19929_12_gram9 box19929_12_gram10
private theorem box19929_12_gram8_checked : box19929_12_gram8.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box19929_12_gram8_run box19929_12_gram8_left_eq box19929_12_gram8_right_eq box19929_12_gram9_checked box19929_12_gram10_checked

private def box19929_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram7_right.bind (run row19929Orientation.signs 5 0x84718130807381707230))).map Grid.toRows)
private def box19929_12_gram13_run0 : Option (Grid 12) := box19929_12_gram13_run0Rows.map Grid.ofRows
private theorem box19929_12_gram13_run0_eq : (box19929_12_gram7_right.bind (run row19929Orientation.signs 5 0x84718130807381707230)) = box19929_12_gram13_run0 := by decide +kernel

private theorem box19929_12_gram13_run : box19929_12_gram7_right.bind (run row19929Orientation.signs 5 0x84718130807381707230) = box19929_12_gram13_run0 :=
  box19929_12_gram13_run0_eq

private def box19929_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram13_run0 0 0 0 10 (-99282966148598) false).map Grid.toRows)
private def box19929_12_gram13_left : Option (Grid 12) := box19929_12_gram13_leftRows.map Grid.ofRows
private theorem box19929_12_gram13_left_eq : splitChild? row19929Orientation.signs box19929_12_gram13_run0 0 0 0 10 (-99282966148598) false = box19929_12_gram13_left := by decide +kernel

private def box19929_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram13_run0 0 0 0 10 (-99282966148598) true).map Grid.toRows)
private def box19929_12_gram13_right : Option (Grid 12) := box19929_12_gram13_rightRows.map Grid.ofRows
private theorem box19929_12_gram13_right_eq : splitChild? row19929Orientation.signs box19929_12_gram13_run0 0 0 0 10 (-99282966148598) true = box19929_12_gram13_right := by decide +kernel

private theorem box19929_12_gram14_run : box19929_12_gram13_left.bind (run row19929Orientation.signs 0 0x0) = box19929_12_gram13_left :=
  run_from_zero row19929Orientation.signs 0 box19929_12_gram13_left

private def box19929_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram13_left 0 0 0 7 (189713773075704) false).map Grid.toRows)
private def box19929_12_gram14_left : Option (Grid 12) := box19929_12_gram14_leftRows.map Grid.ofRows
private theorem box19929_12_gram14_left_eq : splitChild? row19929Orientation.signs box19929_12_gram13_left 0 0 0 7 (189713773075704) false = box19929_12_gram14_left := by decide +kernel

private def box19929_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram13_left 0 0 0 7 (189713773075704) true).map Grid.toRows)
private def box19929_12_gram14_right : Option (Grid 12) := box19929_12_gram14_rightRows.map Grid.ofRows
private theorem box19929_12_gram14_right_eq : splitChild? row19929Orientation.signs box19929_12_gram13_left 0 0 0 7 (189713773075704) true = box19929_12_gram14_right := by decide +kernel

private def box19929_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram14_left.bind (run row19929Orientation.signs 32 0x86b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b0b980618086b99062608192b086a0b980618086b99062608192b0b98086b961a4b0a3b9806480a1806180b940a230b0a8a387a18760b29081408184719271a8b0b4a0a87081307210908791749074b0a3b083807372a07130))).map Grid.toRows)
private def box19929_12_gram15_run0 : Option (Grid 12) := box19929_12_gram15_run0Rows.map Grid.ofRows
private theorem box19929_12_gram15_run0_eq : (box19929_12_gram14_left.bind (run row19929Orientation.signs 32 0x86b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b0b980618086b99062608192b086a0b980618086b99062608192b0b98086b961a4b0a3b9806480a1806180b940a230b0a8a387a18760b29081408184719271a8b0b4a0a87081307210908791749074b0a3b083807372a07130)) = box19929_12_gram15_run0 := by decide +kernel

private def box19929_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram15_run0.bind (run row19929Orientation.signs 32 0x86b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b0b980618086b99062608192b086a0b980618086b990626081))).map Grid.toRows)
private def box19929_12_gram15_run32 : Option (Grid 12) := box19929_12_gram15_run32Rows.map Grid.ofRows
private theorem box19929_12_gram15_run32_eq : (box19929_12_gram15_run0.bind (run row19929Orientation.signs 32 0x86b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b0b980618086b99062608192b086a0b980618086b990626081)) = box19929_12_gram15_run32 := by decide +kernel

private def box19929_12_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram15_run32.bind (run row19929Orientation.signs 26 0x86b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0))).map Grid.toRows)
private def box19929_12_gram15_run64 : Option (Grid 12) := box19929_12_gram15_run64Rows.map Grid.ofRows
private theorem box19929_12_gram15_run64_eq : (box19929_12_gram15_run32.bind (run row19929Orientation.signs 26 0x86b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0)) = box19929_12_gram15_run64 := by decide +kernel

private theorem box19929_12_gram15_run : box19929_12_gram14_left.bind (run row19929Orientation.signs 90 0x86b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b0b980618086b99062608192b086a0b980618086b99062608192b0b98086b961a4b0a3b9806480a1806180b940a230b0a8a387a18760b29081408184719271a8b0b4a0a87081307210908791749074b0a3b083807372a07130) = box19929_12_gram15_run64 :=
  run_from_eq row19929Orientation.signs 32 58 0x86b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b0b980618086b99062608192b086a0b980618086b99062608192b0b98086b961a4b0a3b9806480a1806180b940a230b0a8a387a18760b29081408184719271a8b0b4a0a87081307210908791749074b0a3b083807372a07130 box19929_12_gram15_run0_eq (run_from_eq row19929Orientation.signs 32 26 0x86b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b0b980618086b99062608192b086a0b980618086b990626081 box19929_12_gram15_run32_eq (box19929_12_gram15_run64_eq))

private def box19929_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram15_run64 0 0 0 10 (-117464811066210) false).map Grid.toRows)
private def box19929_12_gram15_left : Option (Grid 12) := box19929_12_gram15_leftRows.map Grid.ofRows
private theorem box19929_12_gram15_left_eq : splitChild? row19929Orientation.signs box19929_12_gram15_run64 0 0 0 10 (-117464811066210) false = box19929_12_gram15_left := by decide +kernel

private def box19929_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram15_run64 0 0 0 10 (-117464811066210) true).map Grid.toRows)
private def box19929_12_gram15_right : Option (Grid 12) := box19929_12_gram15_rightRows.map Grid.ofRows
private theorem box19929_12_gram15_right_eq : splitChild? row19929Orientation.signs box19929_12_gram15_run64 0 0 0 10 (-117464811066210) true = box19929_12_gram15_right := by decide +kernel

private def box19929_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram15_left.bind (run row19929Orientation.signs 23 0x72a1a261726176a0a180a23021307210321080a7a187a08721a6a29661a4a9719271a8b072a0a180a870a260a230))).map Grid.toRows)
private def box19929_12_gram16_run0 : Option (Grid 12) := box19929_12_gram16_run0Rows.map Grid.ofRows
private theorem box19929_12_gram16_run0_eq : (box19929_12_gram15_left.bind (run row19929Orientation.signs 23 0x72a1a261726176a0a180a23021307210321080a7a187a08721a6a29661a4a9719271a8b072a0a180a870a260a230)) = box19929_12_gram16_run0 := by decide +kernel

private theorem box19929_12_gram16_run : box19929_12_gram15_left.bind (run row19929Orientation.signs 23 0x72a1a261726176a0a180a23021307210321080a7a187a08721a6a29661a4a9719271a8b072a0a180a870a260a230) = box19929_12_gram16_run0 :=
  box19929_12_gram16_run0_eq

def box19929_12_gram16 : Tree 12 := .close 23 0x72a1a261726176a0a180a23021307210321080a7a187a08721a6a29661a4a9719271a8b072a0a180a870a260a230
private theorem box19929_12_gram16_checked : box19929_12_gram16.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box19929_12_gram16_run (by decide +kernel)

private def box19929_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram15_right.bind (run row19929Orientation.signs 32 0x917661a49174a16476a274a26472a1726172976292714271a2617261762176a072a09180a260a23021306120321092a642a621a661a460b26172906260816471927186a076a072a0a1806180a260a230a1302130321086b9a38792a621a661a4b25376816081a8b086a032a0b980a1806180a870a260a940a130))).map Grid.toRows)
private def box19929_12_gram17_run0 : Option (Grid 12) := box19929_12_gram17_run0Rows.map Grid.ofRows
private theorem box19929_12_gram17_run0_eq : (box19929_12_gram15_right.bind (run row19929Orientation.signs 32 0x917661a49174a16476a274a26472a1726172976292714271a2617261762176a072a09180a260a23021306120321092a642a621a661a460b26172906260816471927186a076a072a0a1806180a260a230a1302130321086b9a38792a621a661a4b25376816081a8b086a032a0b980a1806180a870a260a940a130)) = box19929_12_gram17_run0 := by decide +kernel

private def box19929_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram17_run0.bind (run row19929Orientation.signs 29 0x917661a49174a16476a274a26472a1726172976292714271a2617261762176a072a09180a260a23021306120321092a642a621a661a460b26172))).map Grid.toRows)
private def box19929_12_gram17_run32 : Option (Grid 12) := box19929_12_gram17_run32Rows.map Grid.ofRows
private theorem box19929_12_gram17_run32_eq : (box19929_12_gram17_run0.bind (run row19929Orientation.signs 29 0x917661a49174a16476a274a26472a1726172976292714271a2617261762176a072a09180a260a23021306120321092a642a621a661a460b26172)) = box19929_12_gram17_run32 := by decide +kernel

private theorem box19929_12_gram17_run : box19929_12_gram15_right.bind (run row19929Orientation.signs 61 0x917661a49174a16476a274a26472a1726172976292714271a2617261762176a072a09180a260a23021306120321092a642a621a661a460b26172906260816471927186a076a072a0a1806180a260a230a1302130321086b9a38792a621a661a4b25376816081a8b086a032a0b980a1806180a870a260a940a130) = box19929_12_gram17_run32 :=
  run_from_eq row19929Orientation.signs 32 29 0x917661a49174a16476a274a26472a1726172976292714271a2617261762176a072a09180a260a23021306120321092a642a621a661a460b26172906260816471927186a076a072a0a1806180a260a230a1302130321086b9a38792a621a661a4b25376816081a8b086a032a0b980a1806180a870a260a940a130 box19929_12_gram17_run0_eq (box19929_12_gram17_run32_eq)

def box19929_12_gram17 : Tree 12 := .close 61 0x917661a49174a16476a274a26472a1726172976292714271a2617261762176a072a09180a260a23021306120321092a642a621a661a460b26172906260816471927186a076a072a0a1806180a260a230a1302130321086b9a38792a621a661a4b25376816081a8b086a032a0b980a1806180a870a260a940a130
private theorem box19929_12_gram17_checked : box19929_12_gram17.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box19929_12_gram17_run (by decide +kernel)

def box19929_12_gram15 : Tree 12 := .split 90 0x86b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b086a0b980618086b99062608192b0b980618086b99062608192b086a0b980618086b99062608192b0b98086b961a4b0a3b9806480a1806180b940a230b0a8a387a18760b29081408184719271a8b0b4a0a87081307210908791749074b0a3b083807372a07130 0 10 (-117464811066210) box19929_12_gram16 box19929_12_gram17
private theorem box19929_12_gram15_checked : box19929_12_gram15.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box19929_12_gram15_run box19929_12_gram15_left_eq box19929_12_gram15_right_eq box19929_12_gram16_checked box19929_12_gram17_checked

private def box19929_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram14_right.bind (run row19929Orientation.signs 7 0x4381847181309087807372307130))).map Grid.toRows)
private def box19929_12_gram18_run0 : Option (Grid 12) := box19929_12_gram18_run0Rows.map Grid.ofRows
private theorem box19929_12_gram18_run0_eq : (box19929_12_gram14_right.bind (run row19929Orientation.signs 7 0x4381847181309087807372307130)) = box19929_12_gram18_run0 := by decide +kernel

private theorem box19929_12_gram18_run : box19929_12_gram14_right.bind (run row19929Orientation.signs 7 0x4381847181309087807372307130) = box19929_12_gram18_run0 :=
  box19929_12_gram18_run0_eq

private def box19929_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram18_run0 0 0 0 10 (-117464811066210) false).map Grid.toRows)
private def box19929_12_gram18_left : Option (Grid 12) := box19929_12_gram18_leftRows.map Grid.ofRows
private theorem box19929_12_gram18_left_eq : splitChild? row19929Orientation.signs box19929_12_gram18_run0 0 0 0 10 (-117464811066210) false = box19929_12_gram18_left := by decide +kernel

private def box19929_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram18_run0 0 0 0 10 (-117464811066210) true).map Grid.toRows)
private def box19929_12_gram18_right : Option (Grid 12) := box19929_12_gram18_rightRows.map Grid.ofRows
private theorem box19929_12_gram18_right_eq : splitChild? row19929Orientation.signs box19929_12_gram18_run0 0 0 0 10 (-117464811066210) true = box19929_12_gram18_right := by decide +kernel

private def box19929_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram18_left.bind (run row19929Orientation.signs 32 0x61a4a2b3215361726032608186a076a063a072a032a0a180a2302130a38742a661a4a8b3a2b321536172603264816081a87186a076a063a032a0a180a23086b9a38761a4a8b3a2b36172603264816081a87163a072a032a0a180a25361726032608176a063a0a230a38761a4a8b36032a87163a072a06480a180b940b0a8a3876032a871a8b0b4a063a0a180a870a370a940))).map Grid.toRows)
private def box19929_12_gram19_run0 : Option (Grid 12) := box19929_12_gram19_run0Rows.map Grid.ofRows
private theorem box19929_12_gram19_run0_eq : (box19929_12_gram18_left.bind (run row19929Orientation.signs 32 0x61a4a2b3215361726032608186a076a063a072a032a0a180a2302130a38742a661a4a8b3a2b321536172603264816081a87186a076a063a032a0a180a23086b9a38761a4a8b3a2b36172603264816081a87163a072a032a0a180a25361726032608176a063a0a230a38761a4a8b36032a87163a072a06480a180b940b0a8a3876032a871a8b0b4a063a0a180a870a370a940)) = box19929_12_gram19_run0 := by decide +kernel

private def box19929_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram19_run0.bind (run row19929Orientation.signs 32 0x61a4a2b3215361726032608186a076a063a072a032a0a180a2302130a38742a661a4a8b3a2b321536172603264816081a87186a076a063a032a0a180a23086b9a38761a4a8b3a2b36172603264816081a871))).map Grid.toRows)
private def box19929_12_gram19_run32 : Option (Grid 12) := box19929_12_gram19_run32Rows.map Grid.ofRows
private theorem box19929_12_gram19_run32_eq : (box19929_12_gram19_run0.bind (run row19929Orientation.signs 32 0x61a4a2b3215361726032608186a076a063a072a032a0a180a2302130a38742a661a4a8b3a2b321536172603264816081a87186a076a063a032a0a180a23086b9a38761a4a8b3a2b36172603264816081a871)) = box19929_12_gram19_run32 := by decide +kernel

private def box19929_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram19_run32.bind (run row19929Orientation.signs 9 0x61a4a2b3215361726032608186a076a063a0))).map Grid.toRows)
private def box19929_12_gram19_run64 : Option (Grid 12) := box19929_12_gram19_run64Rows.map Grid.ofRows
private theorem box19929_12_gram19_run64_eq : (box19929_12_gram19_run32.bind (run row19929Orientation.signs 9 0x61a4a2b3215361726032608186a076a063a0)) = box19929_12_gram19_run64 := by decide +kernel

private theorem box19929_12_gram19_run : box19929_12_gram18_left.bind (run row19929Orientation.signs 73 0x61a4a2b3215361726032608186a076a063a072a032a0a180a2302130a38742a661a4a8b3a2b321536172603264816081a87186a076a063a032a0a180a23086b9a38761a4a8b3a2b36172603264816081a87163a072a032a0a180a25361726032608176a063a0a230a38761a4a8b36032a87163a072a06480a180b940b0a8a3876032a871a8b0b4a063a0a180a870a370a940) = box19929_12_gram19_run64 :=
  run_from_eq row19929Orientation.signs 32 41 0x61a4a2b3215361726032608186a076a063a072a032a0a180a2302130a38742a661a4a8b3a2b321536172603264816081a87186a076a063a032a0a180a23086b9a38761a4a8b3a2b36172603264816081a87163a072a032a0a180a25361726032608176a063a0a230a38761a4a8b36032a87163a072a06480a180b940b0a8a3876032a871a8b0b4a063a0a180a870a370a940 box19929_12_gram19_run0_eq (run_from_eq row19929Orientation.signs 32 9 0x61a4a2b3215361726032608186a076a063a072a032a0a180a2302130a38742a661a4a8b3a2b321536172603264816081a87186a076a063a032a0a180a23086b9a38761a4a8b3a2b36172603264816081a871 box19929_12_gram19_run32_eq (box19929_12_gram19_run64_eq))

private def box19929_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram19_run64 0 0 0 7 (199336879455638) false).map Grid.toRows)
private def box19929_12_gram19_left : Option (Grid 12) := box19929_12_gram19_leftRows.map Grid.ofRows
private theorem box19929_12_gram19_left_eq : splitChild? row19929Orientation.signs box19929_12_gram19_run64 0 0 0 7 (199336879455638) false = box19929_12_gram19_left := by decide +kernel

private def box19929_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram19_run64 0 0 0 7 (199336879455638) true).map Grid.toRows)
private def box19929_12_gram19_right : Option (Grid 12) := box19929_12_gram19_rightRows.map Grid.ofRows
private theorem box19929_12_gram19_right_eq : splitChild? row19929Orientation.signs box19929_12_gram19_run64 0 0 0 7 (199336879455638) true = box19929_12_gram19_right := by decide +kernel

private def box19929_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram19_left.bind (run row19929Orientation.signs 28 0x312021a6a29661a461729281a971a180a870213082107210321021a661a49174827381738073a253617276a072a0a180a870a370a2707130))).map Grid.toRows)
private def box19929_12_gram20_run0 : Option (Grid 12) := box19929_12_gram20_run0Rows.map Grid.ofRows
private theorem box19929_12_gram20_run0_eq : (box19929_12_gram19_left.bind (run row19929Orientation.signs 28 0x312021a6a29661a461729281a971a180a870213082107210321021a661a49174827381738073a253617276a072a0a180a870a370a2707130)) = box19929_12_gram20_run0 := by decide +kernel

private theorem box19929_12_gram20_run : box19929_12_gram19_left.bind (run row19929Orientation.signs 28 0x312021a6a29661a461729281a971a180a870213082107210321021a661a49174827381738073a253617276a072a0a180a870a370a2707130) = box19929_12_gram20_run0 :=
  box19929_12_gram20_run0_eq

def box19929_12_gram20 : Tree 12 := .close 28 0x312021a6a29661a461729281a971a180a870213082107210321021a661a49174827381738073a253617276a072a0a180a870a370a2707130
private theorem box19929_12_gram20_checked : box19929_12_gram20.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box19929_12_gram20_run (by decide +kernel)

private def box19929_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram19_right.bind (run row19929Orientation.signs 32 0x762176a07290213061207210321092a621a690a6a29661a46094a9839083617290626032648193819281608184714031a8b086a076a063a0a180a94082407240213082103210908792a642a621a69174a8b3a2b382738173807361726032648160814081a87184714371423186a076a063a072a032a0a370a270723071302130))).map Grid.toRows)
private def box19929_12_gram21_run0 : Option (Grid 12) := box19929_12_gram21_run0Rows.map Grid.ofRows
private theorem box19929_12_gram21_run0_eq : (box19929_12_gram19_right.bind (run row19929Orientation.signs 32 0x762176a07290213061207210321092a621a690a6a29661a46094a9839083617290626032648193819281608184714031a8b086a076a063a0a180a94082407240213082103210908792a642a621a69174a8b3a2b382738173807361726032648160814081a87184714371423186a076a063a072a032a0a370a270723071302130)) = box19929_12_gram21_run0 := by decide +kernel

private def box19929_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram21_run0.bind (run row19929Orientation.signs 32 0x762176a07290213061207210321092a621a690a6a29661a46094a9839083617290626032648193819281608184714031a8b086a076a063a0a180a94082407240))).map Grid.toRows)
private def box19929_12_gram21_run32 : Option (Grid 12) := box19929_12_gram21_run32Rows.map Grid.ofRows
private theorem box19929_12_gram21_run32_eq : (box19929_12_gram21_run0.bind (run row19929Orientation.signs 32 0x762176a07290213061207210321092a621a690a6a29661a46094a9839083617290626032648193819281608184714031a8b086a076a063a0a180a94082407240)) = box19929_12_gram21_run32 := by decide +kernel

private theorem box19929_12_gram21_run : box19929_12_gram19_right.bind (run row19929Orientation.signs 64 0x762176a07290213061207210321092a621a690a6a29661a46094a9839083617290626032648193819281608184714031a8b086a076a063a0a180a94082407240213082103210908792a642a621a69174a8b3a2b382738173807361726032648160814081a87184714371423186a076a063a072a032a0a370a270723071302130) = box19929_12_gram21_run32 :=
  run_from_eq row19929Orientation.signs 32 32 0x762176a07290213061207210321092a621a690a6a29661a46094a9839083617290626032648193819281608184714031a8b086a076a063a0a180a94082407240213082103210908792a642a621a69174a8b3a2b382738173807361726032648160814081a87184714371423186a076a063a072a032a0a370a270723071302130 box19929_12_gram21_run0_eq (box19929_12_gram21_run32_eq)

def box19929_12_gram21 : Tree 12 := .close 64 0x762176a07290213061207210321092a621a690a6a29661a46094a9839083617290626032648193819281608184714031a8b086a076a063a0a180a94082407240213082103210908792a642a621a69174a8b3a2b382738173807361726032648160814081a87184714371423186a076a063a072a032a0a370a270723071302130
private theorem box19929_12_gram21_checked : box19929_12_gram21.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box19929_12_gram21_run (by decide +kernel)

def box19929_12_gram19 : Tree 12 := .split 73 0x61a4a2b3215361726032608186a076a063a072a032a0a180a2302130a38742a661a4a8b3a2b321536172603264816081a87186a076a063a032a0a180a23086b9a38761a4a8b3a2b36172603264816081a87163a072a032a0a180a25361726032608176a063a0a230a38761a4a8b36032a87163a072a06480a180b940b0a8a3876032a871a8b0b4a063a0a180a870a370a940 0 7 (199336879455638) box19929_12_gram20 box19929_12_gram21
private theorem box19929_12_gram19_checked : box19929_12_gram19.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box19929_12_gram19_run box19929_12_gram19_left_eq box19929_12_gram19_right_eq box19929_12_gram20_checked box19929_12_gram21_checked

private def box19929_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram18_right.bind (run row19929Orientation.signs 25 0x603263a0603263a0603263a061a46032648163a0618061a46032648163a0618061a4603263a06480a130a2b3603263a0a370))).map Grid.toRows)
private def box19929_12_gram22_run0 : Option (Grid 12) := box19929_12_gram22_run0Rows.map Grid.ofRows
private theorem box19929_12_gram22_run0_eq : (box19929_12_gram18_right.bind (run row19929Orientation.signs 25 0x603263a0603263a0603263a061a46032648163a0618061a46032648163a0618061a4603263a06480a130a2b3603263a0a370)) = box19929_12_gram22_run0 := by decide +kernel

private theorem box19929_12_gram22_run : box19929_12_gram18_right.bind (run row19929Orientation.signs 25 0x603263a0603263a0603263a061a46032648163a0618061a46032648163a0618061a4603263a06480a130a2b3603263a0a370) = box19929_12_gram22_run0 :=
  box19929_12_gram22_run0_eq

private def box19929_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram22_run0 0 0 0 7 (199336879455638) false).map Grid.toRows)
private def box19929_12_gram22_left : Option (Grid 12) := box19929_12_gram22_leftRows.map Grid.ofRows
private theorem box19929_12_gram22_left_eq : splitChild? row19929Orientation.signs box19929_12_gram22_run0 0 0 0 7 (199336879455638) false = box19929_12_gram22_left := by decide +kernel

private def box19929_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram22_run0 0 0 0 7 (199336879455638) true).map Grid.toRows)
private def box19929_12_gram22_right : Option (Grid 12) := box19929_12_gram22_rightRows.map Grid.ofRows
private theorem box19929_12_gram22_right_eq : splitChild? row19929Orientation.signs box19929_12_gram22_run0 0 0 0 7 (199336879455638) true = box19929_12_gram22_right := by decide +kernel

private def box19929_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram22_left.bind (run row19929Orientation.signs 32 0x312021a6a27661727261762176a072a0a2602130762061a460a42153603264816081403163a032a0a1806180a2b3817380736032437163a0a870a370a2707130))).map Grid.toRows)
private def box19929_12_gram23_run0 : Option (Grid 12) := box19929_12_gram23_run0Rows.map Grid.ofRows
private theorem box19929_12_gram23_run0_eq : (box19929_12_gram22_left.bind (run row19929Orientation.signs 32 0x312021a6a27661727261762176a072a0a2602130762061a460a42153603264816081403163a032a0a1806180a2b3817380736032437163a0a870a370a2707130)) = box19929_12_gram23_run0 := by decide +kernel

private theorem box19929_12_gram23_run : box19929_12_gram22_left.bind (run row19929Orientation.signs 32 0x312021a6a27661727261762176a072a0a2602130762061a460a42153603264816081403163a032a0a1806180a2b3817380736032437163a0a870a370a2707130) = box19929_12_gram23_run0 :=
  box19929_12_gram23_run0_eq

def box19929_12_gram23 : Tree 12 := .close 32 0x312021a6a27661727261762176a072a0a2602130762061a460a42153603264816081403163a032a0a1806180a2b3817380736032437163a0a870a370a2707130
private theorem box19929_12_gram23_checked : box19929_12_gram23.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box19929_12_gram23_run (by decide +kernel)

private def box19929_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram22_right.bind (run row19929Orientation.signs 32 0x312021a6a27661727261762176a072a0a2602130762061a460a421536172603264818471403176a063a032a0a180a830a13021307620a2b3a8738173807360326081437163a072a032a06180a370a27072307130))).map Grid.toRows)
private def box19929_12_gram24_run0 : Option (Grid 12) := box19929_12_gram24_run0Rows.map Grid.ofRows
private theorem box19929_12_gram24_run0_eq : (box19929_12_gram22_right.bind (run row19929Orientation.signs 32 0x312021a6a27661727261762176a072a0a2602130762061a460a421536172603264818471403176a063a032a0a180a830a13021307620a2b3a8738173807360326081437163a072a032a06180a370a27072307130)) = box19929_12_gram24_run0 := by decide +kernel

private def box19929_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram24_run0.bind (run row19929Orientation.signs 10 0x312021a6a27661727261762176a072a0a2602130))).map Grid.toRows)
private def box19929_12_gram24_run32 : Option (Grid 12) := box19929_12_gram24_run32Rows.map Grid.ofRows
private theorem box19929_12_gram24_run32_eq : (box19929_12_gram24_run0.bind (run row19929Orientation.signs 10 0x312021a6a27661727261762176a072a0a2602130)) = box19929_12_gram24_run32 := by decide +kernel

private theorem box19929_12_gram24_run : box19929_12_gram22_right.bind (run row19929Orientation.signs 42 0x312021a6a27661727261762176a072a0a2602130762061a460a421536172603264818471403176a063a032a0a180a830a13021307620a2b3a8738173807360326081437163a072a032a06180a370a27072307130) = box19929_12_gram24_run32 :=
  run_from_eq row19929Orientation.signs 32 10 0x312021a6a27661727261762176a072a0a2602130762061a460a421536172603264818471403176a063a032a0a180a830a13021307620a2b3a8738173807360326081437163a072a032a06180a370a27072307130 box19929_12_gram24_run0_eq (box19929_12_gram24_run32_eq)

def box19929_12_gram24 : Tree 12 := .close 42 0x312021a6a27661727261762176a072a0a2602130762061a460a421536172603264818471403176a063a032a0a180a830a13021307620a2b3a8738173807360326081437163a072a032a06180a370a27072307130
private theorem box19929_12_gram24_checked : box19929_12_gram24.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box19929_12_gram24_run (by decide +kernel)

def box19929_12_gram22 : Tree 12 := .split 25 0x603263a0603263a0603263a061a46032648163a0618061a46032648163a0618061a4603263a06480a130a2b3603263a0a370 0 7 (199336879455638) box19929_12_gram23 box19929_12_gram24
private theorem box19929_12_gram22_checked : box19929_12_gram22.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box19929_12_gram22_run box19929_12_gram22_left_eq box19929_12_gram22_right_eq box19929_12_gram23_checked box19929_12_gram24_checked

def box19929_12_gram18 : Tree 12 := .split 7 0x4381847181309087807372307130 0 10 (-117464811066210) box19929_12_gram19 box19929_12_gram22
private theorem box19929_12_gram18_checked : box19929_12_gram18.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box19929_12_gram18_run box19929_12_gram18_left_eq box19929_12_gram18_right_eq box19929_12_gram19_checked box19929_12_gram22_checked

def box19929_12_gram14 : Tree 12 := .split 0 0x0 0 7 (189713773075704) box19929_12_gram15 box19929_12_gram18
private theorem box19929_12_gram14_checked : box19929_12_gram14.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box19929_12_gram14_run box19929_12_gram14_left_eq box19929_12_gram14_right_eq box19929_12_gram15_checked box19929_12_gram18_checked

private def box19929_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram13_right.bind (run row19929Orientation.signs 2 0x6480a130))).map Grid.toRows)
private def box19929_12_gram25_run0 : Option (Grid 12) := box19929_12_gram25_run0Rows.map Grid.ofRows
private theorem box19929_12_gram25_run0_eq : (box19929_12_gram13_right.bind (run row19929Orientation.signs 2 0x6480a130)) = box19929_12_gram25_run0 := by decide +kernel

private theorem box19929_12_gram25_run : box19929_12_gram13_right.bind (run row19929Orientation.signs 2 0x6480a130) = box19929_12_gram25_run0 :=
  box19929_12_gram25_run0_eq

private def box19929_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram25_run0 0 0 0 7 (189713773075704) false).map Grid.toRows)
private def box19929_12_gram25_left : Option (Grid 12) := box19929_12_gram25_leftRows.map Grid.ofRows
private theorem box19929_12_gram25_left_eq : splitChild? row19929Orientation.signs box19929_12_gram25_run0 0 0 0 7 (189713773075704) false = box19929_12_gram25_left := by decide +kernel

private def box19929_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram25_run0 0 0 0 7 (189713773075704) true).map Grid.toRows)
private def box19929_12_gram25_right : Option (Grid 12) := box19929_12_gram25_rightRows.map Grid.ofRows
private theorem box19929_12_gram25_right_eq : splitChild? row19929Orientation.signs box19929_12_gram25_run0 0 0 0 7 (189713773075704) true = box19929_12_gram25_right := by decide +kernel

private def box19929_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram25_left.bind (run row19929Orientation.signs 30 0x64816081618086b9b96161a460b2b062648160816180b18761a460b2408184716480a1308130b7a89174b0a3b083a8738073a25384714371a3707130))).map Grid.toRows)
private def box19929_12_gram26_run0 : Option (Grid 12) := box19929_12_gram26_run0Rows.map Grid.ofRows
private theorem box19929_12_gram26_run0_eq : (box19929_12_gram25_left.bind (run row19929Orientation.signs 30 0x64816081618086b9b96161a460b2b062648160816180b18761a460b2408184716480a1308130b7a89174b0a3b083a8738073a25384714371a3707130)) = box19929_12_gram26_run0 := by decide +kernel

private theorem box19929_12_gram26_run : box19929_12_gram25_left.bind (run row19929Orientation.signs 30 0x64816081618086b9b96161a460b2b062648160816180b18761a460b2408184716480a1308130b7a89174b0a3b083a8738073a25384714371a3707130) = box19929_12_gram26_run0 :=
  box19929_12_gram26_run0_eq

private def box19929_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram26_run0 0 0 0 10 (-81101121230986) false).map Grid.toRows)
private def box19929_12_gram26_left : Option (Grid 12) := box19929_12_gram26_leftRows.map Grid.ofRows
private theorem box19929_12_gram26_left_eq : splitChild? row19929Orientation.signs box19929_12_gram26_run0 0 0 0 10 (-81101121230986) false = box19929_12_gram26_left := by decide +kernel

private def box19929_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_12_gram26_run0 0 0 0 10 (-81101121230986) true).map Grid.toRows)
private def box19929_12_gram26_right : Option (Grid 12) := box19929_12_gram26_rightRows.map Grid.ofRows
private theorem box19929_12_gram26_right_eq : splitChild? row19929Orientation.signs box19929_12_gram26_run0 0 0 0 10 (-81101121230986) true = box19929_12_gram26_right := by decide +kernel

private def box19929_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram26_left.bind (run row19929Orientation.signs 32 0xa261a2412130321042a621a6a27661a4a2b3b253617242717261762176a032a0a2607240a130213042a621a661a460a4a2b3b25364a072a032a0a370a260a130))).map Grid.toRows)
private def box19929_12_gram27_run0 : Option (Grid 12) := box19929_12_gram27_run0Rows.map Grid.ofRows
private theorem box19929_12_gram27_run0_eq : (box19929_12_gram26_left.bind (run row19929Orientation.signs 32 0xa261a2412130321042a621a6a27661a4a2b3b253617242717261762176a032a0a2607240a130213042a621a661a460a4a2b3b25364a072a032a0a370a260a130)) = box19929_12_gram27_run0 := by decide +kernel

private theorem box19929_12_gram27_run : box19929_12_gram26_left.bind (run row19929Orientation.signs 32 0xa261a2412130321042a621a6a27661a4a2b3b253617242717261762176a032a0a2607240a130213042a621a661a460a4a2b3b25364a072a032a0a370a260a130) = box19929_12_gram27_run0 :=
  box19929_12_gram27_run0_eq

def box19929_12_gram27 : Tree 12 := .close 32 0xa261a2412130321042a621a6a27661a4a2b3b253617242717261762176a032a0a2607240a130213042a621a661a460a4a2b3b25364a072a032a0a370a260a130
private theorem box19929_12_gram27_checked : box19929_12_gram27.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box19929_12_gram27_run (by decide +kernel)

private def box19929_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram26_right.bind (run row19929Orientation.signs 25 0xa16565a4a154a5326532543254a1a261432132a0a260a1302130632042a621a661a460a4a5b3a2b364a032a0a370a260a130))).map Grid.toRows)
private def box19929_12_gram28_run0 : Option (Grid 12) := box19929_12_gram28_run0Rows.map Grid.ofRows
private theorem box19929_12_gram28_run0_eq : (box19929_12_gram26_right.bind (run row19929Orientation.signs 25 0xa16565a4a154a5326532543254a1a261432132a0a260a1302130632042a621a661a460a4a5b3a2b364a032a0a370a260a130)) = box19929_12_gram28_run0 := by decide +kernel

private theorem box19929_12_gram28_run : box19929_12_gram26_right.bind (run row19929Orientation.signs 25 0xa16565a4a154a5326532543254a1a261432132a0a260a1302130632042a621a661a460a4a5b3a2b364a032a0a370a260a130) = box19929_12_gram28_run0 :=
  box19929_12_gram28_run0_eq

def box19929_12_gram28 : Tree 12 := .close 25 0xa16565a4a154a5326532543254a1a261432132a0a260a1302130632042a621a661a460a4a5b3a2b364a032a0a370a260a130
private theorem box19929_12_gram28_checked : box19929_12_gram28.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box19929_12_gram28_run (by decide +kernel)

def box19929_12_gram26 : Tree 12 := .split 30 0x64816081618086b9b96161a460b2b062648160816180b18761a460b2408184716480a1308130b7a89174b0a3b083a8738073a25384714371a3707130 0 10 (-81101121230986) box19929_12_gram27 box19929_12_gram28
private theorem box19929_12_gram26_checked : box19929_12_gram26.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box19929_12_gram26_run box19929_12_gram26_left_eq box19929_12_gram26_right_eq box19929_12_gram27_checked box19929_12_gram28_checked

private def box19929_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram25_right.bind (run row19929Orientation.signs 32 0xa640642042a640a660a4a2b360b242314031432164a02130321042a62174a2b3b0a3a073b253a26021303210a38742a62174a873a25372402130642042a6a5b3a25360b2b06232a0a260a38760a4a5b3b0a3a87360b2b06264816081423140316180a38761a4b0a3a87360b2b062648160814371a1304210a38761a4648143818471a1806180a830813061a4b0a3a8738073a37072307130))).map Grid.toRows)
private def box19929_12_gram29_run0 : Option (Grid 12) := box19929_12_gram29_run0Rows.map Grid.ofRows
private theorem box19929_12_gram29_run0_eq : (box19929_12_gram25_right.bind (run row19929Orientation.signs 32 0xa640642042a640a660a4a2b360b242314031432164a02130321042a62174a2b3b0a3a073b253a26021303210a38742a62174a873a25372402130642042a6a5b3a25360b2b06232a0a260a38760a4a5b3b0a3a87360b2b06264816081423140316180a38761a4b0a3a87360b2b062648160814371a1304210a38761a4648143818471a1806180a830813061a4b0a3a8738073a37072307130)) = box19929_12_gram29_run0 := by decide +kernel

private def box19929_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram29_run0.bind (run row19929Orientation.signs 32 0xa640642042a640a660a4a2b360b242314031432164a02130321042a62174a2b3b0a3a073b253a26021303210a38742a62174a873a25372402130642042a6a5b3a25360b2b06232a0a260a38760a4a5b3b0a3a87360b2b062))).map Grid.toRows)
private def box19929_12_gram29_run32 : Option (Grid 12) := box19929_12_gram29_run32Rows.map Grid.ofRows
private theorem box19929_12_gram29_run32_eq : (box19929_12_gram29_run0.bind (run row19929Orientation.signs 32 0xa640642042a640a660a4a2b360b242314031432164a02130321042a62174a2b3b0a3a073b253a26021303210a38742a62174a873a25372402130642042a6a5b3a25360b2b06232a0a260a38760a4a5b3b0a3a87360b2b062)) = box19929_12_gram29_run32 := by decide +kernel

private def box19929_12_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_12_gram29_run32.bind (run row19929Orientation.signs 12 0xa640642042a640a660a4a2b360b242314031432164a02130))).map Grid.toRows)
private def box19929_12_gram29_run64 : Option (Grid 12) := box19929_12_gram29_run64Rows.map Grid.ofRows
private theorem box19929_12_gram29_run64_eq : (box19929_12_gram29_run32.bind (run row19929Orientation.signs 12 0xa640642042a640a660a4a2b360b242314031432164a02130)) = box19929_12_gram29_run64 := by decide +kernel

private theorem box19929_12_gram29_run : box19929_12_gram25_right.bind (run row19929Orientation.signs 76 0xa640642042a640a660a4a2b360b242314031432164a02130321042a62174a2b3b0a3a073b253a26021303210a38742a62174a873a25372402130642042a6a5b3a25360b2b06232a0a260a38760a4a5b3b0a3a87360b2b06264816081423140316180a38761a4b0a3a87360b2b062648160814371a1304210a38761a4648143818471a1806180a830813061a4b0a3a8738073a37072307130) = box19929_12_gram29_run64 :=
  run_from_eq row19929Orientation.signs 32 44 0xa640642042a640a660a4a2b360b242314031432164a02130321042a62174a2b3b0a3a073b253a26021303210a38742a62174a873a25372402130642042a6a5b3a25360b2b06232a0a260a38760a4a5b3b0a3a87360b2b06264816081423140316180a38761a4b0a3a87360b2b062648160814371a1304210a38761a4648143818471a1806180a830813061a4b0a3a8738073a37072307130 box19929_12_gram29_run0_eq (run_from_eq row19929Orientation.signs 32 12 0xa640642042a640a660a4a2b360b242314031432164a02130321042a62174a2b3b0a3a073b253a26021303210a38742a62174a873a25372402130642042a6a5b3a25360b2b06232a0a260a38760a4a5b3b0a3a87360b2b062 box19929_12_gram29_run32_eq (box19929_12_gram29_run64_eq))

def box19929_12_gram29 : Tree 12 := .close 76 0xa640642042a640a660a4a2b360b242314031432164a02130321042a62174a2b3b0a3a073b253a26021303210a38742a62174a873a25372402130642042a6a5b3a25360b2b06232a0a260a38760a4a5b3b0a3a87360b2b06264816081423140316180a38761a4b0a3a87360b2b062648160814371a1304210a38761a4648143818471a1806180a830813061a4b0a3a8738073a37072307130
private theorem box19929_12_gram29_checked : box19929_12_gram29.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box19929_12_gram29_run (by decide +kernel)

def box19929_12_gram25 : Tree 12 := .split 2 0x6480a130 0 7 (189713773075704) box19929_12_gram26 box19929_12_gram29
private theorem box19929_12_gram25_checked : box19929_12_gram25.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box19929_12_gram25_run box19929_12_gram25_left_eq box19929_12_gram25_right_eq box19929_12_gram26_checked box19929_12_gram29_checked

def box19929_12_gram13 : Tree 12 := .split 5 0x84718130807381707230 0 10 (-99282966148598) box19929_12_gram14 box19929_12_gram25
private theorem box19929_12_gram13_checked : box19929_12_gram13.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box19929_12_gram13_run box19929_12_gram13_left_eq box19929_12_gram13_right_eq box19929_12_gram14_checked box19929_12_gram25_checked

def box19929_12_gram7 : Tree 12 := .split 0 0x0 0 7 (170467560315835) box19929_12_gram8 box19929_12_gram13
theorem box19929_12_gram7_checked : box19929_12_gram7.checkToFrom row19929Orientation.signs (fun _ => false) box19929_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box19929_12_gram7_run box19929_12_gram7_left_eq box19929_12_gram7_right_eq box19929_12_gram8_checked box19929_12_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

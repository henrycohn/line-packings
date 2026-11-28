module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box13.Bounds

/-! # Gram checks for row 19929 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19929_13_gram9_run : box19929_13_gram3_right.bind (run row19929Orientation.signs 0 0x0) = box19929_13_gram3_right :=
  run_from_zero row19929Orientation.signs 0 box19929_13_gram3_right

private def box19929_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram3_right 0 0 0 7 (170100563471131) false).map Grid.toRows)
private def box19929_13_gram9_left : Option (Grid 12) := box19929_13_gram9_leftRows.map Grid.ofRows
private theorem box19929_13_gram9_left_eq : splitChild? row19929Orientation.signs box19929_13_gram3_right 0 0 0 7 (170100563471131) false = box19929_13_gram9_left := by decide +kernel

private def box19929_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram3_right 0 0 0 7 (170100563471131) true).map Grid.toRows)
private def box19929_13_gram9_right : Option (Grid 12) := box19929_13_gram9_rightRows.map Grid.ofRows
private theorem box19929_13_gram9_right_eq : splitChild? row19929Orientation.signs box19929_13_gram3_right 0 0 0 7 (170100563471131) true = box19929_13_gram9_right := by decide +kernel

private def box19929_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram9_left.bind (run row19929Orientation.signs 6 0xa8b09087b083807372307130))).map Grid.toRows)
private def box19929_13_gram10_run0 : Option (Grid 12) := box19929_13_gram10_run0Rows.map Grid.ofRows
private theorem box19929_13_gram10_run0_eq : (box19929_13_gram9_left.bind (run row19929Orientation.signs 6 0xa8b09087b083807372307130)) = box19929_13_gram10_run0 := by decide +kernel

private theorem box19929_13_gram10_run : box19929_13_gram9_left.bind (run row19929Orientation.signs 6 0xa8b09087b083807372307130) = box19929_13_gram10_run0 :=
  box19929_13_gram10_run0_eq

private def box19929_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram10_run0 0 0 0 10 (-97350062059401) false).map Grid.toRows)
private def box19929_13_gram10_left : Option (Grid 12) := box19929_13_gram10_leftRows.map Grid.ofRows
private theorem box19929_13_gram10_left_eq : splitChild? row19929Orientation.signs box19929_13_gram10_run0 0 0 0 10 (-97350062059401) false = box19929_13_gram10_left := by decide +kernel

private def box19929_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram10_run0 0 0 0 10 (-97350062059401) true).map Grid.toRows)
private def box19929_13_gram10_right : Option (Grid 12) := box19929_13_gram10_rightRows.map Grid.ofRows
private theorem box19929_13_gram10_right_eq : splitChild? row19929Orientation.signs box19929_13_gram10_run0 0 0 0 10 (-97350062059401) true = box19929_13_gram10_right := by decide +kernel

private def box19929_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram10_left.bind (run row19929Orientation.signs 6 0xa873a38080a7a387a087a8b0))).map Grid.toRows)
private def box19929_13_gram11_run0 : Option (Grid 12) := box19929_13_gram11_run0Rows.map Grid.ofRows
private theorem box19929_13_gram11_run0_eq : (box19929_13_gram10_left.bind (run row19929Orientation.signs 6 0xa873a38080a7a387a087a8b0)) = box19929_13_gram11_run0 := by decide +kernel

private theorem box19929_13_gram11_run : box19929_13_gram10_left.bind (run row19929Orientation.signs 6 0xa873a38080a7a387a087a8b0) = box19929_13_gram11_run0 :=
  box19929_13_gram11_run0_eq

def box19929_13_gram11 : Tree 12 := .close 6 0xa873a38080a7a387a087a8b0
private theorem box19929_13_gram11_checked : box19929_13_gram11.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box19929_13_gram11_run (by decide +kernel)

private theorem box19929_13_gram12_run : box19929_13_gram10_right.bind (run row19929Orientation.signs 0 0x0) = box19929_13_gram10_right :=
  run_from_zero row19929Orientation.signs 0 box19929_13_gram10_right

private def box19929_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram10_right 0 0 0 7 (150486134335444) false).map Grid.toRows)
private def box19929_13_gram12_left : Option (Grid 12) := box19929_13_gram12_leftRows.map Grid.ofRows
private theorem box19929_13_gram12_left_eq : splitChild? row19929Orientation.signs box19929_13_gram10_right 0 0 0 7 (150486134335444) false = box19929_13_gram12_left := by decide +kernel

private def box19929_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram10_right 0 0 0 7 (150486134335444) true).map Grid.toRows)
private def box19929_13_gram12_right : Option (Grid 12) := box19929_13_gram12_rightRows.map Grid.ofRows
private theorem box19929_13_gram12_right_eq : splitChild? row19929Orientation.signs box19929_13_gram10_right 0 0 0 7 (150486134335444) true = box19929_13_gram12_right := by decide +kernel

private def box19929_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram12_left.bind (run row19929Orientation.signs 32 0x80949074906460b2906292716071403121b076a084a064a043a064806180b0a8a387b187a08761a4b25360b2a8b064b0b4a0b480a180a8708170a1308130a3b8b7a8b3a8b0a89174b083807343714071a87071307210))).map Grid.toRows)
private def box19929_13_gram13_run0 : Option (Grid 12) := box19929_13_gram13_run0Rows.map Grid.ofRows
private theorem box19929_13_gram13_run0_eq : (box19929_13_gram12_left.bind (run row19929Orientation.signs 32 0x80949074906460b2906292716071403121b076a084a064a043a064806180b0a8a387b187a08761a4b25360b2a8b064b0b4a0b480a180a8708170a1308130a3b8b7a8b3a8b0a89174b083807343714071a87071307210)) = box19929_13_gram13_run0 := by decide +kernel

private def box19929_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram13_run0.bind (run row19929Orientation.signs 11 0x80949074906460b2906292716071403121b076a084a0))).map Grid.toRows)
private def box19929_13_gram13_run32 : Option (Grid 12) := box19929_13_gram13_run32Rows.map Grid.ofRows
private theorem box19929_13_gram13_run32_eq : (box19929_13_gram13_run0.bind (run row19929Orientation.signs 11 0x80949074906460b2906292716071403121b076a084a0)) = box19929_13_gram13_run32 := by decide +kernel

private theorem box19929_13_gram13_run : box19929_13_gram12_left.bind (run row19929Orientation.signs 43 0x80949074906460b2906292716071403121b076a084a064a043a064806180b0a8a387b187a08761a4b25360b2a8b064b0b4a0b480a180a8708170a1308130a3b8b7a8b3a8b0a89174b083807343714071a87071307210) = box19929_13_gram13_run32 :=
  run_from_eq row19929Orientation.signs 32 11 0x80949074906460b2906292716071403121b076a084a064a043a064806180b0a8a387b187a08761a4b25360b2a8b064b0b4a0b480a180a8708170a1308130a3b8b7a8b3a8b0a89174b083807343714071a87071307210 box19929_13_gram13_run0_eq (box19929_13_gram13_run32_eq)

def box19929_13_gram13 : Tree 12 := .close 43 0x80949074906460b2906292716071403121b076a084a064a043a064806180b0a8a387b187a08761a4b25360b2a8b064b0b4a0b480a180a8708170a1308130a3b8b7a8b3a8b0a89174b083807343714071a87071307210
private theorem box19929_13_gram13_checked : box19929_13_gram13.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box19929_13_gram13_run (by decide +kernel)

private def box19929_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram12_right.bind (run row19929Orientation.signs 32 0xb840b420841042a640a660a4a2b3b06264816081408132a086908490b3806180a26060b2b06290628691608192717240861042a661a4869164a064806180a260a25360b2b0626081618061a4a5b36480a180a130a387908140818471a8b0a8708130721091749074b083807381707130))).map Grid.toRows)
private def box19929_13_gram14_run0 : Option (Grid 12) := box19929_13_gram14_run0Rows.map Grid.ofRows
private theorem box19929_13_gram14_run0_eq : (box19929_13_gram12_right.bind (run row19929Orientation.signs 32 0xb840b420841042a640a660a4a2b3b06264816081408132a086908490b3806180a26060b2b06290628691608192717240861042a661a4869164a064806180a260a25360b2b0626081618061a4a5b36480a180a130a387908140818471a8b0a8708130721091749074b083807381707130)) = box19929_13_gram14_run0 := by decide +kernel

private def box19929_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram14_run0.bind (run row19929Orientation.signs 24 0xb840b420841042a640a660a4a2b3b06264816081408132a086908490b3806180a26060b2b06290628691608192717240))).map Grid.toRows)
private def box19929_13_gram14_run32 : Option (Grid 12) := box19929_13_gram14_run32Rows.map Grid.ofRows
private theorem box19929_13_gram14_run32_eq : (box19929_13_gram14_run0.bind (run row19929Orientation.signs 24 0xb840b420841042a640a660a4a2b3b06264816081408132a086908490b3806180a26060b2b06290628691608192717240)) = box19929_13_gram14_run32 := by decide +kernel

private theorem box19929_13_gram14_run : box19929_13_gram12_right.bind (run row19929Orientation.signs 56 0xb840b420841042a640a660a4a2b3b06264816081408132a086908490b3806180a26060b2b06290628691608192717240861042a661a4869164a064806180a260a25360b2b0626081618061a4a5b36480a180a130a387908140818471a8b0a8708130721091749074b083807381707130) = box19929_13_gram14_run32 :=
  run_from_eq row19929Orientation.signs 32 24 0xb840b420841042a640a660a4a2b3b06264816081408132a086908490b3806180a26060b2b06290628691608192717240861042a661a4869164a064806180a260a25360b2b0626081618061a4a5b36480a180a130a387908140818471a8b0a8708130721091749074b083807381707130 box19929_13_gram14_run0_eq (box19929_13_gram14_run32_eq)

def box19929_13_gram14 : Tree 12 := .close 56 0xb840b420841042a640a660a4a2b3b06264816081408132a086908490b3806180a26060b2b06290628691608192717240861042a661a4869164a064806180a260a25360b2b0626081618061a4a5b36480a180a130a387908140818471a8b0a8708130721091749074b083807381707130
private theorem box19929_13_gram14_checked : box19929_13_gram14.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box19929_13_gram14_run (by decide +kernel)

def box19929_13_gram12 : Tree 12 := .split 0 0x0 0 7 (150486134335444) box19929_13_gram13 box19929_13_gram14
private theorem box19929_13_gram12_checked : box19929_13_gram12.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box19929_13_gram12_run box19929_13_gram12_left_eq box19929_13_gram12_right_eq box19929_13_gram13_checked box19929_13_gram14_checked

def box19929_13_gram10 : Tree 12 := .split 6 0xa8b09087b083807372307130 0 10 (-97350062059401) box19929_13_gram11 box19929_13_gram12
private theorem box19929_13_gram10_checked : box19929_13_gram10.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box19929_13_gram10_run box19929_13_gram10_left_eq box19929_13_gram10_right_eq box19929_13_gram11_checked box19929_13_gram12_checked

private def box19929_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram9_right.bind (run row19929Orientation.signs 2 0x81707230))).map Grid.toRows)
private def box19929_13_gram15_run0 : Option (Grid 12) := box19929_13_gram15_run0Rows.map Grid.ofRows
private theorem box19929_13_gram15_run0_eq : (box19929_13_gram9_right.bind (run row19929Orientation.signs 2 0x81707230)) = box19929_13_gram15_run0 := by decide +kernel

private theorem box19929_13_gram15_run : box19929_13_gram9_right.bind (run row19929Orientation.signs 2 0x81707230) = box19929_13_gram15_run0 :=
  box19929_13_gram15_run0_eq

private def box19929_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram15_run0 0 0 0 10 (-97350062059401) false).map Grid.toRows)
private def box19929_13_gram15_left : Option (Grid 12) := box19929_13_gram15_leftRows.map Grid.ofRows
private theorem box19929_13_gram15_left_eq : splitChild? row19929Orientation.signs box19929_13_gram15_run0 0 0 0 10 (-97350062059401) false = box19929_13_gram15_left := by decide +kernel

private def box19929_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram15_run0 0 0 0 10 (-97350062059401) true).map Grid.toRows)
private def box19929_13_gram15_right : Option (Grid 12) := box19929_13_gram15_rightRows.map Grid.ofRows
private theorem box19929_13_gram15_right_eq : splitChild? row19929Orientation.signs box19929_13_gram15_run0 0 0 0 10 (-97350062059401) true = box19929_13_gram15_right := by decide +kernel

private theorem box19929_13_gram16_run : box19929_13_gram15_left.bind (run row19929Orientation.signs 0 0x0) = box19929_13_gram15_left :=
  run_from_zero row19929Orientation.signs 0 box19929_13_gram15_left

private def box19929_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram15_left 0 0 0 7 (189714992606818) false).map Grid.toRows)
private def box19929_13_gram16_left : Option (Grid 12) := box19929_13_gram16_leftRows.map Grid.ofRows
private theorem box19929_13_gram16_left_eq : splitChild? row19929Orientation.signs box19929_13_gram15_left 0 0 0 7 (189714992606818) false = box19929_13_gram16_left := by decide +kernel

private def box19929_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram15_left 0 0 0 7 (189714992606818) true).map Grid.toRows)
private def box19929_13_gram16_right : Option (Grid 12) := box19929_13_gram16_rightRows.map Grid.ofRows
private theorem box19929_13_gram16_right_eq : splitChild? row19929Orientation.signs box19929_13_gram15_left 0 0 0 7 (189714992606818) true = box19929_13_gram16_right := by decide +kernel

private def box19929_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram16_left.bind (run row19929Orientation.signs 23 0x618086b961a4b980b0a36480a180b940a387a18760b290818471a8b0b4a0a870813090879174b0a3b08380737130))).map Grid.toRows)
private def box19929_13_gram17_run0 : Option (Grid 12) := box19929_13_gram17_run0Rows.map Grid.ofRows
private theorem box19929_13_gram17_run0_eq : (box19929_13_gram16_left.bind (run row19929Orientation.signs 23 0x618086b961a4b980b0a36480a180b940a387a18760b290818471a8b0b4a0a870813090879174b0a3b08380737130)) = box19929_13_gram17_run0 := by decide +kernel

private theorem box19929_13_gram17_run : box19929_13_gram16_left.bind (run row19929Orientation.signs 23 0x618086b961a4b980b0a36480a180b940a387a18760b290818471a8b0b4a0a870813090879174b0a3b08380737130) = box19929_13_gram17_run0 :=
  box19929_13_gram17_run0_eq

private def box19929_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram17_run0 0 0 0 10 (-115677344528505) false).map Grid.toRows)
private def box19929_13_gram17_left : Option (Grid 12) := box19929_13_gram17_leftRows.map Grid.ofRows
private theorem box19929_13_gram17_left_eq : splitChild? row19929Orientation.signs box19929_13_gram17_run0 0 0 0 10 (-115677344528505) false = box19929_13_gram17_left := by decide +kernel

private def box19929_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram17_run0 0 0 0 10 (-115677344528505) true).map Grid.toRows)
private def box19929_13_gram17_right : Option (Grid 12) := box19929_13_gram17_rightRows.map Grid.ofRows
private theorem box19929_13_gram17_right_eq : splitChild? row19929Orientation.signs box19929_13_gram17_run0 0 0 0 10 (-115677344528505) true = box19929_13_gram17_right := by decide +kernel

private def box19929_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram17_left.bind (run row19929Orientation.signs 26 0x312021a6a29661a4a98393b292b032b0b980a830a230b3a8b0a880a7a387a187a08792a690a6a983a971a871a8b0a180a870a230))).map Grid.toRows)
private def box19929_13_gram18_run0 : Option (Grid 12) := box19929_13_gram18_run0Rows.map Grid.ofRows
private theorem box19929_13_gram18_run0_eq : (box19929_13_gram17_left.bind (run row19929Orientation.signs 26 0x312021a6a29661a4a98393b292b032b0b980a830a230b3a8b0a880a7a387a187a08792a690a6a983a971a871a8b0a180a870a230)) = box19929_13_gram18_run0 := by decide +kernel

private theorem box19929_13_gram18_run : box19929_13_gram17_left.bind (run row19929Orientation.signs 26 0x312021a6a29661a4a98393b292b032b0b980a830a230b3a8b0a880a7a387a187a08792a690a6a983a971a871a8b0a180a870a230) = box19929_13_gram18_run0 :=
  box19929_13_gram18_run0_eq

def box19929_13_gram18 : Tree 12 := .close 26 0x312021a6a29661a4a98393b292b032b0b980a830a230b3a8b0a880a7a387a187a08792a690a6a983a971a871a8b0a180a870a230
private theorem box19929_13_gram18_checked : box19929_13_gram18.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box19929_13_gram18_run (by decide +kernel)

private def box19929_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram17_right.bind (run row19929Orientation.signs 32 0x704374a243a2a261726143212130321042a621a6a276617242717261762176a072a0a260a2302130321042a621a6a26360b2617276a072a032a0a23021306320a263b25321536481608132a0a260a230632061a4608186a0a130a38761a46481a8b0a180a870a130))).map Grid.toRows)
private def box19929_13_gram19_run0 : Option (Grid 12) := box19929_13_gram19_run0Rows.map Grid.ofRows
private theorem box19929_13_gram19_run0_eq : (box19929_13_gram17_right.bind (run row19929Orientation.signs 32 0x704374a243a2a261726143212130321042a621a6a276617242717261762176a072a0a260a2302130321042a621a6a26360b2617276a072a032a0a23021306320a263b25321536481608132a0a260a230632061a4608186a0a130a38761a46481a8b0a180a870a130)) = box19929_13_gram19_run0 := by decide +kernel

private def box19929_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram19_run0.bind (run row19929Orientation.signs 20 0x704374a243a2a261726143212130321042a621a6a276617242717261762176a072a0a260a2302130))).map Grid.toRows)
private def box19929_13_gram19_run32 : Option (Grid 12) := box19929_13_gram19_run32Rows.map Grid.ofRows
private theorem box19929_13_gram19_run32_eq : (box19929_13_gram19_run0.bind (run row19929Orientation.signs 20 0x704374a243a2a261726143212130321042a621a6a276617242717261762176a072a0a260a2302130)) = box19929_13_gram19_run32 := by decide +kernel

private theorem box19929_13_gram19_run : box19929_13_gram17_right.bind (run row19929Orientation.signs 52 0x704374a243a2a261726143212130321042a621a6a276617242717261762176a072a0a260a2302130321042a621a6a26360b2617276a072a032a0a23021306320a263b25321536481608132a0a260a230632061a4608186a0a130a38761a46481a8b0a180a870a130) = box19929_13_gram19_run32 :=
  run_from_eq row19929Orientation.signs 32 20 0x704374a243a2a261726143212130321042a621a6a276617242717261762176a072a0a260a2302130321042a621a6a26360b2617276a072a032a0a23021306320a263b25321536481608132a0a260a230632061a4608186a0a130a38761a46481a8b0a180a870a130 box19929_13_gram19_run0_eq (box19929_13_gram19_run32_eq)

def box19929_13_gram19 : Tree 12 := .close 52 0x704374a243a2a261726143212130321042a621a6a276617242717261762176a072a0a260a2302130321042a621a6a26360b2617276a072a032a0a23021306320a263b25321536481608132a0a260a230632061a4608186a0a130a38761a46481a8b0a180a870a130
private theorem box19929_13_gram19_checked : box19929_13_gram19.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box19929_13_gram19_run (by decide +kernel)

def box19929_13_gram17 : Tree 12 := .split 23 0x618086b961a4b980b0a36480a180b940a387a18760b290818471a8b0b4a0a870813090879174b0a3b08380737130 0 10 (-115677344528505) box19929_13_gram18 box19929_13_gram19
private theorem box19929_13_gram17_checked : box19929_13_gram17.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box19929_13_gram17_run box19929_13_gram17_left_eq box19929_13_gram17_right_eq box19929_13_gram18_checked box19929_13_gram19_checked

private def box19929_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram16_right.bind (run row19929Orientation.signs 4 0x8130807372307130))).map Grid.toRows)
private def box19929_13_gram20_run0 : Option (Grid 12) := box19929_13_gram20_run0Rows.map Grid.ofRows
private theorem box19929_13_gram20_run0_eq : (box19929_13_gram16_right.bind (run row19929Orientation.signs 4 0x8130807372307130)) = box19929_13_gram20_run0 := by decide +kernel

private theorem box19929_13_gram20_run : box19929_13_gram16_right.bind (run row19929Orientation.signs 4 0x8130807372307130) = box19929_13_gram20_run0 :=
  box19929_13_gram20_run0_eq

private def box19929_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram20_run0 0 0 0 10 (-115677344528505) false).map Grid.toRows)
private def box19929_13_gram20_left : Option (Grid 12) := box19929_13_gram20_leftRows.map Grid.ofRows
private theorem box19929_13_gram20_left_eq : splitChild? row19929Orientation.signs box19929_13_gram20_run0 0 0 0 10 (-115677344528505) false = box19929_13_gram20_left := by decide +kernel

private def box19929_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram20_run0 0 0 0 10 (-115677344528505) true).map Grid.toRows)
private def box19929_13_gram20_right : Option (Grid 12) := box19929_13_gram20_rightRows.map Grid.ofRows
private theorem box19929_13_gram20_right_eq : splitChild? row19929Orientation.signs box19929_13_gram20_run0 0 0 0 10 (-115677344528505) true = box19929_13_gram20_right := by decide +kernel

private def box19929_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram20_left.bind (run row19929Orientation.signs 32 0xa2b321536032608186a063a032a0a230a38761a4a8b3a2b360326081a87163a06172603276a063a072a032a0a180a230a38761a4a8b3a2b36032a87163a0a180a38760326081a87163a0a18061a461726032a87164b076a063a0b480a180a8b3b0a36032a871b4a063a072a0a180a870a370))).map Grid.toRows)
private def box19929_13_gram21_run0 : Option (Grid 12) := box19929_13_gram21_run0Rows.map Grid.ofRows
private theorem box19929_13_gram21_run0_eq : (box19929_13_gram20_left.bind (run row19929Orientation.signs 32 0xa2b321536032608186a063a032a0a230a38761a4a8b3a2b360326081a87163a06172603276a063a072a032a0a180a230a38761a4a8b3a2b36032a87163a0a180a38760326081a87163a0a18061a461726032a87164b076a063a0b480a180a8b3b0a36032a871b4a063a072a0a180a870a370)) = box19929_13_gram21_run0 := by decide +kernel

private def box19929_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram21_run0.bind (run row19929Orientation.signs 25 0xa2b321536032608186a063a032a0a230a38761a4a8b3a2b360326081a87163a06172603276a063a072a032a0a180a230a387))).map Grid.toRows)
private def box19929_13_gram21_run32 : Option (Grid 12) := box19929_13_gram21_run32Rows.map Grid.ofRows
private theorem box19929_13_gram21_run32_eq : (box19929_13_gram21_run0.bind (run row19929Orientation.signs 25 0xa2b321536032608186a063a032a0a230a38761a4a8b3a2b360326081a87163a06172603276a063a072a032a0a180a230a387)) = box19929_13_gram21_run32 := by decide +kernel

private theorem box19929_13_gram21_run : box19929_13_gram20_left.bind (run row19929Orientation.signs 57 0xa2b321536032608186a063a032a0a230a38761a4a8b3a2b360326081a87163a06172603276a063a072a032a0a180a230a38761a4a8b3a2b36032a87163a0a180a38760326081a87163a0a18061a461726032a87164b076a063a0b480a180a8b3b0a36032a871b4a063a072a0a180a870a370) = box19929_13_gram21_run32 :=
  run_from_eq row19929Orientation.signs 32 25 0xa2b321536032608186a063a032a0a230a38761a4a8b3a2b360326081a87163a06172603276a063a072a032a0a180a230a38761a4a8b3a2b36032a87163a0a180a38760326081a87163a0a18061a461726032a87164b076a063a0b480a180a8b3b0a36032a871b4a063a072a0a180a870a370 box19929_13_gram21_run0_eq (box19929_13_gram21_run32_eq)

private def box19929_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram21_run32 0 0 0 7 (199522207174662) false).map Grid.toRows)
private def box19929_13_gram21_left : Option (Grid 12) := box19929_13_gram21_leftRows.map Grid.ofRows
private theorem box19929_13_gram21_left_eq : splitChild? row19929Orientation.signs box19929_13_gram21_run32 0 0 0 7 (199522207174662) false = box19929_13_gram21_left := by decide +kernel

private def box19929_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram21_run32 0 0 0 7 (199522207174662) true).map Grid.toRows)
private def box19929_13_gram21_right : Option (Grid 12) := box19929_13_gram21_rightRows.map Grid.ofRows
private theorem box19929_13_gram21_right_eq : splitChild? row19929Orientation.signs box19929_13_gram21_run32 0 0 0 7 (199522207174662) true = box19929_13_gram21_right := by decide +kernel

private def box19929_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram21_left.bind (run row19929Orientation.signs 32 0xa0626081862186a021308210321021a661a4a2b382736172603276a16081a87186a063a072a0a180a87081302130321021a661a4a8b3a2b38073617260326481847176a063a072a032a0a180a870a370a27071302130))).map Grid.toRows)
private def box19929_13_gram22_run0 : Option (Grid 12) := box19929_13_gram22_run0Rows.map Grid.ofRows
private theorem box19929_13_gram22_run0_eq : (box19929_13_gram21_left.bind (run row19929Orientation.signs 32 0xa0626081862186a021308210321021a661a4a2b382736172603276a16081a87186a063a072a0a180a87081302130321021a661a4a8b3a2b38073617260326481847176a063a072a032a0a180a870a370a27071302130)) = box19929_13_gram22_run0 := by decide +kernel

private def box19929_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram22_run0.bind (run row19929Orientation.signs 11 0xa0626081862186a021308210321021a661a4a2b38273))).map Grid.toRows)
private def box19929_13_gram22_run32 : Option (Grid 12) := box19929_13_gram22_run32Rows.map Grid.ofRows
private theorem box19929_13_gram22_run32_eq : (box19929_13_gram22_run0.bind (run row19929Orientation.signs 11 0xa0626081862186a021308210321021a661a4a2b38273)) = box19929_13_gram22_run32 := by decide +kernel

private theorem box19929_13_gram22_run : box19929_13_gram21_left.bind (run row19929Orientation.signs 43 0xa0626081862186a021308210321021a661a4a2b382736172603276a16081a87186a063a072a0a180a87081302130321021a661a4a8b3a2b38073617260326481847176a063a072a032a0a180a870a370a27071302130) = box19929_13_gram22_run32 :=
  run_from_eq row19929Orientation.signs 32 11 0xa0626081862186a021308210321021a661a4a2b382736172603276a16081a87186a063a072a0a180a87081302130321021a661a4a8b3a2b38073617260326481847176a063a072a032a0a180a870a370a27071302130 box19929_13_gram22_run0_eq (box19929_13_gram22_run32_eq)

def box19929_13_gram22 : Tree 12 := .close 43 0xa0626081862186a021308210321021a661a4a2b382736172603276a16081a87186a063a072a0a180a87081302130321021a661a4a8b3a2b38073617260326481847176a063a072a032a0a180a870a370a27071302130
private theorem box19929_13_gram22_checked : box19929_13_gram22.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box19929_13_gram22_run (by decide +kernel)

private def box19929_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram21_right.bind (run row19929Orientation.signs 32 0x312021a6a296617292b076a0b980a180a9407240213076203210b0a842a621a690a661a46094a2b3a9839083b253617260326481938190814081a871847176a063a032a0a180a94090879174817380734081a8718471a270723071302130))).map Grid.toRows)
private def box19929_13_gram23_run0 : Option (Grid 12) := box19929_13_gram23_run0Rows.map Grid.ofRows
private theorem box19929_13_gram23_run0_eq : (box19929_13_gram21_right.bind (run row19929Orientation.signs 32 0x312021a6a296617292b076a0b980a180a9407240213076203210b0a842a621a690a661a46094a2b3a9839083b253617260326481938190814081a871847176a063a032a0a180a94090879174817380734081a8718471a270723071302130)) = box19929_13_gram23_run0 := by decide +kernel

private def box19929_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram23_run0.bind (run row19929Orientation.signs 15 0x312021a6a296617292b076a0b980a180a9407240213076203210b0a842a6))).map Grid.toRows)
private def box19929_13_gram23_run32 : Option (Grid 12) := box19929_13_gram23_run32Rows.map Grid.ofRows
private theorem box19929_13_gram23_run32_eq : (box19929_13_gram23_run0.bind (run row19929Orientation.signs 15 0x312021a6a296617292b076a0b980a180a9407240213076203210b0a842a6)) = box19929_13_gram23_run32 := by decide +kernel

private theorem box19929_13_gram23_run : box19929_13_gram21_right.bind (run row19929Orientation.signs 47 0x312021a6a296617292b076a0b980a180a9407240213076203210b0a842a621a690a661a46094a2b3a9839083b253617260326481938190814081a871847176a063a032a0a180a94090879174817380734081a8718471a270723071302130) = box19929_13_gram23_run32 :=
  run_from_eq row19929Orientation.signs 32 15 0x312021a6a296617292b076a0b980a180a9407240213076203210b0a842a621a690a661a46094a2b3a9839083b253617260326481938190814081a871847176a063a032a0a180a94090879174817380734081a8718471a270723071302130 box19929_13_gram23_run0_eq (box19929_13_gram23_run32_eq)

def box19929_13_gram23 : Tree 12 := .close 47 0x312021a6a296617292b076a0b980a180a9407240213076203210b0a842a621a690a661a46094a2b3a9839083b253617260326481938190814081a871847176a063a032a0a180a94090879174817380734081a8718471a270723071302130
private theorem box19929_13_gram23_checked : box19929_13_gram23.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box19929_13_gram23_run (by decide +kernel)

def box19929_13_gram21 : Tree 12 := .split 57 0xa2b321536032608186a063a032a0a230a38761a4a8b3a2b360326081a87163a06172603276a063a072a032a0a180a230a38761a4a8b3a2b36032a87163a0a180a38760326081a87163a0a18061a461726032a87164b076a063a0b480a180a8b3b0a36032a871b4a063a072a0a180a870a370 0 7 (199522207174662) box19929_13_gram22 box19929_13_gram23
private theorem box19929_13_gram21_checked : box19929_13_gram21.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box19929_13_gram21_run box19929_13_gram21_left_eq box19929_13_gram21_right_eq box19929_13_gram22_checked box19929_13_gram23_checked

private def box19929_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram20_right.bind (run row19929Orientation.signs 20 0x61a4603263a0603263a0603263a0603263a0603263a0603263a0603263a06032a130a2b363a0a370))).map Grid.toRows)
private def box19929_13_gram24_run0 : Option (Grid 12) := box19929_13_gram24_run0Rows.map Grid.ofRows
private theorem box19929_13_gram24_run0_eq : (box19929_13_gram20_right.bind (run row19929Orientation.signs 20 0x61a4603263a0603263a0603263a0603263a0603263a0603263a0603263a06032a130a2b363a0a370)) = box19929_13_gram24_run0 := by decide +kernel

private theorem box19929_13_gram24_run : box19929_13_gram20_right.bind (run row19929Orientation.signs 20 0x61a4603263a0603263a0603263a0603263a0603263a0603263a0603263a06032a130a2b363a0a370) = box19929_13_gram24_run0 :=
  box19929_13_gram24_run0_eq

private def box19929_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram24_run0 0 0 0 7 (199522207174662) false).map Grid.toRows)
private def box19929_13_gram24_left : Option (Grid 12) := box19929_13_gram24_leftRows.map Grid.ofRows
private theorem box19929_13_gram24_left_eq : splitChild? row19929Orientation.signs box19929_13_gram24_run0 0 0 0 7 (199522207174662) false = box19929_13_gram24_left := by decide +kernel

private def box19929_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram24_run0 0 0 0 7 (199522207174662) true).map Grid.toRows)
private def box19929_13_gram24_right : Option (Grid 12) := box19929_13_gram24_rightRows.map Grid.ofRows
private theorem box19929_13_gram24_right_eq : splitChild? row19929Orientation.signs box19929_13_gram24_run0 0 0 0 7 (199522207174662) true = box19929_13_gram24_right := by decide +kernel

private def box19929_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram24_left.bind (run row19929Orientation.signs 32 0x724172402130321042a621a6a263617276a064a072a032a0a2602130632061a460a46032648160814081847163a032a0a1806180a870a130813061a4a2b3807360326481847163a032a0a1806180a870a370a2707130))).map Grid.toRows)
private def box19929_13_gram25_run0 : Option (Grid 12) := box19929_13_gram25_run0Rows.map Grid.ofRows
private theorem box19929_13_gram25_run0_eq : (box19929_13_gram24_left.bind (run row19929Orientation.signs 32 0x724172402130321042a621a6a263617276a064a072a032a0a2602130632061a460a46032648160814081847163a032a0a1806180a870a130813061a4a2b3807360326481847163a032a0a1806180a870a370a2707130)) = box19929_13_gram25_run0 := by decide +kernel

private def box19929_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram25_run0.bind (run row19929Orientation.signs 11 0x724172402130321042a621a6a263617276a064a072a0))).map Grid.toRows)
private def box19929_13_gram25_run32 : Option (Grid 12) := box19929_13_gram25_run32Rows.map Grid.ofRows
private theorem box19929_13_gram25_run32_eq : (box19929_13_gram25_run0.bind (run row19929Orientation.signs 11 0x724172402130321042a621a6a263617276a064a072a0)) = box19929_13_gram25_run32 := by decide +kernel

private theorem box19929_13_gram25_run : box19929_13_gram24_left.bind (run row19929Orientation.signs 43 0x724172402130321042a621a6a263617276a064a072a032a0a2602130632061a460a46032648160814081847163a032a0a1806180a870a130813061a4a2b3807360326481847163a032a0a1806180a870a370a2707130) = box19929_13_gram25_run32 :=
  run_from_eq row19929Orientation.signs 32 11 0x724172402130321042a621a6a263617276a064a072a032a0a2602130632061a460a46032648160814081847163a032a0a1806180a870a130813061a4a2b3807360326481847163a032a0a1806180a870a370a2707130 box19929_13_gram25_run0_eq (box19929_13_gram25_run32_eq)

def box19929_13_gram25 : Tree 12 := .close 43 0x724172402130321042a621a6a263617276a064a072a032a0a2602130632061a460a46032648160814081847163a032a0a1806180a870a130813061a4a2b3807360326481847163a032a0a1806180a870a370a2707130
private theorem box19929_13_gram25_checked : box19929_13_gram25.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box19929_13_gram25_run (by decide +kernel)

private def box19929_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram24_right.bind (run row19929Orientation.signs 31 0x84212130321042a621a68273a263617276a064a072a032a0a260632060a46481608140818471618061a4817360326481847163a06180a370a27072307130))).map Grid.toRows)
private def box19929_13_gram26_run0 : Option (Grid 12) := box19929_13_gram26_run0Rows.map Grid.ofRows
private theorem box19929_13_gram26_run0_eq : (box19929_13_gram24_right.bind (run row19929Orientation.signs 31 0x84212130321042a621a68273a263617276a064a072a032a0a260632060a46481608140818471618061a4817360326481847163a06180a370a27072307130)) = box19929_13_gram26_run0 := by decide +kernel

private theorem box19929_13_gram26_run : box19929_13_gram24_right.bind (run row19929Orientation.signs 31 0x84212130321042a621a68273a263617276a064a072a032a0a260632060a46481608140818471618061a4817360326481847163a06180a370a27072307130) = box19929_13_gram26_run0 :=
  box19929_13_gram26_run0_eq

def box19929_13_gram26 : Tree 12 := .close 31 0x84212130321042a621a68273a263617276a064a072a032a0a260632060a46481608140818471618061a4817360326481847163a06180a370a27072307130
private theorem box19929_13_gram26_checked : box19929_13_gram26.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box19929_13_gram26_run (by decide +kernel)

def box19929_13_gram24 : Tree 12 := .split 20 0x61a4603263a0603263a0603263a0603263a0603263a0603263a0603263a06032a130a2b363a0a370 0 7 (199522207174662) box19929_13_gram25 box19929_13_gram26
private theorem box19929_13_gram24_checked : box19929_13_gram24.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box19929_13_gram24_run box19929_13_gram24_left_eq box19929_13_gram24_right_eq box19929_13_gram25_checked box19929_13_gram26_checked

def box19929_13_gram20 : Tree 12 := .split 4 0x8130807372307130 0 10 (-115677344528505) box19929_13_gram21 box19929_13_gram24
private theorem box19929_13_gram20_checked : box19929_13_gram20.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box19929_13_gram20_run box19929_13_gram20_left_eq box19929_13_gram20_right_eq box19929_13_gram21_checked box19929_13_gram24_checked

def box19929_13_gram16 : Tree 12 := .split 0 0x0 0 7 (189714992606818) box19929_13_gram17 box19929_13_gram20
private theorem box19929_13_gram16_checked : box19929_13_gram16.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box19929_13_gram16_run box19929_13_gram16_left_eq box19929_13_gram16_right_eq box19929_13_gram17_checked box19929_13_gram20_checked

private theorem box19929_13_gram27_run : box19929_13_gram15_right.bind (run row19929Orientation.signs 0 0x0) = box19929_13_gram15_right :=
  run_from_zero row19929Orientation.signs 0 box19929_13_gram15_right

private def box19929_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram15_right 0 0 0 7 (189714992606818) false).map Grid.toRows)
private def box19929_13_gram27_left : Option (Grid 12) := box19929_13_gram27_leftRows.map Grid.ofRows
private theorem box19929_13_gram27_left_eq : splitChild? row19929Orientation.signs box19929_13_gram15_right 0 0 0 7 (189714992606818) false = box19929_13_gram27_left := by decide +kernel

private def box19929_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram15_right 0 0 0 7 (189714992606818) true).map Grid.toRows)
private def box19929_13_gram27_right : Option (Grid 12) := box19929_13_gram27_rightRows.map Grid.ofRows
private theorem box19929_13_gram27_right_eq : splitChild? row19929Orientation.signs box19929_13_gram15_right 0 0 0 7 (189714992606818) true = box19929_13_gram27_right := by decide +kernel

private def box19929_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram27_left.bind (run row19929Orientation.signs 15 0x64814231421061a44381408184716180a130813064a891748073a3707130))).map Grid.toRows)
private def box19929_13_gram28_run0 : Option (Grid 12) := box19929_13_gram28_run0Rows.map Grid.ofRows
private theorem box19929_13_gram28_run0_eq : (box19929_13_gram27_left.bind (run row19929Orientation.signs 15 0x64814231421061a44381408184716180a130813064a891748073a3707130)) = box19929_13_gram28_run0 := by decide +kernel

private theorem box19929_13_gram28_run : box19929_13_gram27_left.bind (run row19929Orientation.signs 15 0x64814231421061a44381408184716180a130813064a891748073a3707130) = box19929_13_gram28_run0 :=
  box19929_13_gram28_run0_eq

private def box19929_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram28_run0 0 0 0 10 (-79022779590297) false).map Grid.toRows)
private def box19929_13_gram28_left : Option (Grid 12) := box19929_13_gram28_leftRows.map Grid.ofRows
private theorem box19929_13_gram28_left_eq : splitChild? row19929Orientation.signs box19929_13_gram28_run0 0 0 0 10 (-79022779590297) false = box19929_13_gram28_left := by decide +kernel

private def box19929_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram28_run0 0 0 0 10 (-79022779590297) true).map Grid.toRows)
private def box19929_13_gram28_right : Option (Grid 12) := box19929_13_gram28_rightRows.map Grid.ofRows
private theorem box19929_13_gram28_right_eq : splitChild? row19929Orientation.signs box19929_13_gram28_run0 0 0 0 10 (-79022779590297) true = box19929_13_gram28_right := by decide +kernel

private def box19929_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram28_left.bind (run row19929Orientation.signs 32 0x217442a3a24374a243a2a37274324271a2617261432132a0a2402130321042a6a276217676a5a2b3b253437261727532653242717261762176a072a032a0a2602130632042a62153608132a06180a26086b975b861a460a464816081b96161808510b18761a450a3a25360b2a130b7a8a5b3b0a3a870a370))).map Grid.toRows)
private def box19929_13_gram29_run0 : Option (Grid 12) := box19929_13_gram29_run0Rows.map Grid.ofRows
private theorem box19929_13_gram29_run0_eq : (box19929_13_gram28_left.bind (run row19929Orientation.signs 32 0x217442a3a24374a243a2a37274324271a2617261432132a0a2402130321042a6a276217676a5a2b3b253437261727532653242717261762176a072a032a0a2602130632042a62153608132a06180a26086b975b861a460a464816081b96161808510b18761a450a3a25360b2a130b7a8a5b3b0a3a870a370)) = box19929_13_gram29_run0 := by decide +kernel

private def box19929_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram29_run0.bind (run row19929Orientation.signs 28 0x217442a3a24374a243a2a37274324271a2617261432132a0a2402130321042a6a276217676a5a2b3b2534372617275326532427172617621))).map Grid.toRows)
private def box19929_13_gram29_run32 : Option (Grid 12) := box19929_13_gram29_run32Rows.map Grid.ofRows
private theorem box19929_13_gram29_run32_eq : (box19929_13_gram29_run0.bind (run row19929Orientation.signs 28 0x217442a3a24374a243a2a37274324271a2617261432132a0a2402130321042a6a276217676a5a2b3b2534372617275326532427172617621)) = box19929_13_gram29_run32 := by decide +kernel

private theorem box19929_13_gram29_run : box19929_13_gram28_left.bind (run row19929Orientation.signs 60 0x217442a3a24374a243a2a37274324271a2617261432132a0a2402130321042a6a276217676a5a2b3b253437261727532653242717261762176a072a032a0a2602130632042a62153608132a06180a26086b975b861a460a464816081b96161808510b18761a450a3a25360b2a130b7a8a5b3b0a3a870a370) = box19929_13_gram29_run32 :=
  run_from_eq row19929Orientation.signs 32 28 0x217442a3a24374a243a2a37274324271a2617261432132a0a2402130321042a6a276217676a5a2b3b253437261727532653242717261762176a072a032a0a2602130632042a62153608132a06180a26086b975b861a460a464816081b96161808510b18761a450a3a25360b2a130b7a8a5b3b0a3a870a370 box19929_13_gram29_run0_eq (box19929_13_gram29_run32_eq)

def box19929_13_gram29 : Tree 12 := .close 60 0x217442a3a24374a243a2a37274324271a2617261432132a0a2402130321042a6a276217676a5a2b3b253437261727532653242717261762176a072a032a0a2602130632042a62153608132a06180a26086b975b861a460a464816081b96161808510b18761a450a3a25360b2a130b7a8a5b3b0a3a870a370
private theorem box19929_13_gram29_checked : box19929_13_gram29.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box19929_13_gram29_run (by decide +kernel)

private def box19929_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram28_right.bind (run row19929Orientation.signs 32 0x214021304210321042a621a640a661a560a4a5b3a2b3b25360a2a5326532a26164a042a032a0a2602130632021a640a661a460a4a2b3b25332a064806180a26060a460b2b06264816081a13061a4b0a3a370a130))).map Grid.toRows)
private def box19929_13_gram30_run0 : Option (Grid 12) := box19929_13_gram30_run0Rows.map Grid.ofRows
private theorem box19929_13_gram30_run0_eq : (box19929_13_gram28_right.bind (run row19929Orientation.signs 32 0x214021304210321042a621a640a661a560a4a5b3a2b3b25360a2a5326532a26164a042a032a0a2602130632021a640a661a460a4a2b3b25332a064806180a26060a460b2b06264816081a13061a4b0a3a370a130)) = box19929_13_gram30_run0 := by decide +kernel

private def box19929_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram30_run0.bind (run row19929Orientation.signs 10 0x214021304210321042a621a640a661a560a4a5b3))).map Grid.toRows)
private def box19929_13_gram30_run32 : Option (Grid 12) := box19929_13_gram30_run32Rows.map Grid.ofRows
private theorem box19929_13_gram30_run32_eq : (box19929_13_gram30_run0.bind (run row19929Orientation.signs 10 0x214021304210321042a621a640a661a560a4a5b3)) = box19929_13_gram30_run32 := by decide +kernel

private theorem box19929_13_gram30_run : box19929_13_gram28_right.bind (run row19929Orientation.signs 42 0x214021304210321042a621a640a661a560a4a5b3a2b3b25360a2a5326532a26164a042a032a0a2602130632021a640a661a460a4a2b3b25332a064806180a26060a460b2b06264816081a13061a4b0a3a370a130) = box19929_13_gram30_run32 :=
  run_from_eq row19929Orientation.signs 32 10 0x214021304210321042a621a640a661a560a4a5b3a2b3b25360a2a5326532a26164a042a032a0a2602130632021a640a661a460a4a2b3b25332a064806180a26060a460b2b06264816081a13061a4b0a3a370a130 box19929_13_gram30_run0_eq (box19929_13_gram30_run32_eq)

def box19929_13_gram30 : Tree 12 := .close 42 0x214021304210321042a621a640a661a560a4a5b3a2b3b25360a2a5326532a26164a042a032a0a2602130632021a640a661a460a4a2b3b25332a064806180a26060a460b2b06264816081a13061a4b0a3a370a130
private theorem box19929_13_gram30_checked : box19929_13_gram30.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box19929_13_gram30_run (by decide +kernel)

def box19929_13_gram28 : Tree 12 := .split 15 0x64814231421061a44381408184716180a130813064a891748073a3707130 0 10 (-79022779590297) box19929_13_gram29 box19929_13_gram30
private theorem box19929_13_gram28_checked : box19929_13_gram28.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box19929_13_gram28_run box19929_13_gram28_left_eq box19929_13_gram28_right_eq box19929_13_gram29_checked box19929_13_gram30_checked

private def box19929_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram27_right.bind (run row19929Orientation.signs 32 0xa387a873a073a25360b2a38760a4a5b3b0a3a873a073b25332a0a260a38760a460b2b0a3a873a073648160816180a830a38761a4a873a07360b2a830a13064a8a387b0a3a873a07342314031a830a387a873a07343714380a8304210a38743818471a830a87381738073a3707130))).map Grid.toRows)
private def box19929_13_gram31_run0 : Option (Grid 12) := box19929_13_gram31_run0Rows.map Grid.ofRows
private theorem box19929_13_gram31_run0_eq : (box19929_13_gram27_right.bind (run row19929Orientation.signs 32 0xa387a873a073a25360b2a38760a4a5b3b0a3a873a073b25332a0a260a38760a460b2b0a3a873a073648160816180a830a38761a4a873a07360b2a830a13064a8a387b0a3a873a07342314031a830a387a873a07343714380a8304210a38743818471a830a87381738073a3707130)) = box19929_13_gram31_run0 := by decide +kernel

private def box19929_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram31_run0.bind (run row19929Orientation.signs 23 0xa387a873a073a25360b2a38760a4a5b3b0a3a873a073b25332a0a260a38760a460b2b0a3a873a073648160816180))).map Grid.toRows)
private def box19929_13_gram31_run32 : Option (Grid 12) := box19929_13_gram31_run32Rows.map Grid.ofRows
private theorem box19929_13_gram31_run32_eq : (box19929_13_gram31_run0.bind (run row19929Orientation.signs 23 0xa387a873a073a25360b2a38760a4a5b3b0a3a873a073b25332a0a260a38760a460b2b0a3a873a073648160816180)) = box19929_13_gram31_run32 := by decide +kernel

private theorem box19929_13_gram31_run : box19929_13_gram27_right.bind (run row19929Orientation.signs 55 0xa387a873a073a25360b2a38760a4a5b3b0a3a873a073b25332a0a260a38760a460b2b0a3a873a073648160816180a830a38761a4a873a07360b2a830a13064a8a387b0a3a873a07342314031a830a387a873a07343714380a8304210a38743818471a830a87381738073a3707130) = box19929_13_gram31_run32 :=
  run_from_eq row19929Orientation.signs 32 23 0xa387a873a073a25360b2a38760a4a5b3b0a3a873a073b25332a0a260a38760a460b2b0a3a873a073648160816180a830a38761a4a873a07360b2a830a13064a8a387b0a3a873a07342314031a830a387a873a07343714380a8304210a38743818471a830a87381738073a3707130 box19929_13_gram31_run0_eq (box19929_13_gram31_run32_eq)

private def box19929_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram31_run32 0 0 0 10 (-80745579831329) false).map Grid.toRows)
private def box19929_13_gram31_left : Option (Grid 12) := box19929_13_gram31_leftRows.map Grid.ofRows
private theorem box19929_13_gram31_left_eq : splitChild? row19929Orientation.signs box19929_13_gram31_run32 0 0 0 10 (-80745579831329) false = box19929_13_gram31_left := by decide +kernel

private def box19929_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_13_gram31_run32 0 0 0 10 (-80745579831329) true).map Grid.toRows)
private def box19929_13_gram31_right : Option (Grid 12) := box19929_13_gram31_rightRows.map Grid.ofRows
private theorem box19929_13_gram31_right_eq : splitChild? row19929Orientation.signs box19929_13_gram31_run32 0 0 0 10 (-80745579831329) true = box19929_13_gram31_right := by decide +kernel

private def box19929_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram31_left.bind (run row19929Orientation.signs 26 0x43212130431042a640a660a4a2b3a263b25360b2b0624031432132a0a26021306320a38742a660a4a2b3b25364a032a0a260a830))).map Grid.toRows)
private def box19929_13_gram32_run0 : Option (Grid 12) := box19929_13_gram32_run0Rows.map Grid.ofRows
private theorem box19929_13_gram32_run0_eq : (box19929_13_gram31_left.bind (run row19929Orientation.signs 26 0x43212130431042a640a660a4a2b3a263b25360b2b0624031432132a0a26021306320a38742a660a4a2b3b25364a032a0a260a830)) = box19929_13_gram32_run0 := by decide +kernel

private theorem box19929_13_gram32_run : box19929_13_gram31_left.bind (run row19929Orientation.signs 26 0x43212130431042a640a660a4a2b3a263b25360b2b0624031432132a0a26021306320a38742a660a4a2b3b25364a032a0a260a830) = box19929_13_gram32_run0 :=
  box19929_13_gram32_run0_eq

def box19929_13_gram32 : Tree 12 := .close 26 0x43212130431042a640a660a4a2b3a263b25360b2b0624031432132a0a26021306320a38742a660a4a2b3b25364a032a0a260a830
private theorem box19929_13_gram32_checked : box19929_13_gram32.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box19929_13_gram32_run (by decide +kernel)

private def box19929_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_13_gram31_right.bind (run row19929Orientation.signs 23 0xa052504254a14031432142a032a0a240a1302130a38742a640a660a4a2b350a3a073b25364a042a032a0a260a830))).map Grid.toRows)
private def box19929_13_gram33_run0 : Option (Grid 12) := box19929_13_gram33_run0Rows.map Grid.ofRows
private theorem box19929_13_gram33_run0_eq : (box19929_13_gram31_right.bind (run row19929Orientation.signs 23 0xa052504254a14031432142a032a0a240a1302130a38742a640a660a4a2b350a3a073b25364a042a032a0a260a830)) = box19929_13_gram33_run0 := by decide +kernel

private theorem box19929_13_gram33_run : box19929_13_gram31_right.bind (run row19929Orientation.signs 23 0xa052504254a14031432142a032a0a240a1302130a38742a640a660a4a2b350a3a073b25364a042a032a0a260a830) = box19929_13_gram33_run0 :=
  box19929_13_gram33_run0_eq

def box19929_13_gram33 : Tree 12 := .close 23 0xa052504254a14031432142a032a0a240a1302130a38742a640a660a4a2b350a3a073b25364a042a032a0a260a830
private theorem box19929_13_gram33_checked : box19929_13_gram33.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box19929_13_gram33_run (by decide +kernel)

def box19929_13_gram31 : Tree 12 := .split 55 0xa387a873a073a25360b2a38760a4a5b3b0a3a873a073b25332a0a260a38760a460b2b0a3a873a073648160816180a830a38761a4a873a07360b2a830a13064a8a387b0a3a873a07342314031a830a387a873a07343714380a8304210a38743818471a830a87381738073a3707130 0 10 (-80745579831329) box19929_13_gram32 box19929_13_gram33
private theorem box19929_13_gram31_checked : box19929_13_gram31.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box19929_13_gram31_run box19929_13_gram31_left_eq box19929_13_gram31_right_eq box19929_13_gram32_checked box19929_13_gram33_checked

def box19929_13_gram27 : Tree 12 := .split 0 0x0 0 7 (189714992606818) box19929_13_gram28 box19929_13_gram31
private theorem box19929_13_gram27_checked : box19929_13_gram27.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box19929_13_gram27_run box19929_13_gram27_left_eq box19929_13_gram27_right_eq box19929_13_gram28_checked box19929_13_gram31_checked

def box19929_13_gram15 : Tree 12 := .split 2 0x81707230 0 10 (-97350062059401) box19929_13_gram16 box19929_13_gram27
private theorem box19929_13_gram15_checked : box19929_13_gram15.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box19929_13_gram15_run box19929_13_gram15_left_eq box19929_13_gram15_right_eq box19929_13_gram16_checked box19929_13_gram27_checked

def box19929_13_gram9 : Tree 12 := .split 0 0x0 0 7 (170100563471131) box19929_13_gram10 box19929_13_gram15
theorem box19929_13_gram9_checked : box19929_13_gram9.checkToFrom row19929Orientation.signs (fun _ => false) box19929_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box19929_13_gram9_run box19929_13_gram9_left_eq box19929_13_gram9_right_eq box19929_13_gram10_checked box19929_13_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

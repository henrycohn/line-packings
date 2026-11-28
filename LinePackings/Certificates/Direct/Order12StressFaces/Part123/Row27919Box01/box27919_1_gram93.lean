module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box01.Bounds

/-! # Gram checks for row 27919 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram27_right.bind (run row27919Orientation.signs 5 0x71545471854171545471))).map Grid.toRows)
private def box27919_1_gram93_run0 : Option (Grid 12) := box27919_1_gram93_run0Rows.map Grid.ofRows
private theorem box27919_1_gram93_run0_eq : (box27919_1_gram27_right.bind (run row27919Orientation.signs 5 0x71545471854171545471)) = box27919_1_gram93_run0 := by decide +kernel

private theorem box27919_1_gram93_run : box27919_1_gram27_right.bind (run row27919Orientation.signs 5 0x71545471854171545471) = box27919_1_gram93_run0 :=
  box27919_1_gram93_run0_eq

private def box27919_1_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram93_run0 0 0 3 7 (62142239410324) false).map Grid.toRows)
private def box27919_1_gram93_left : Option (Grid 12) := box27919_1_gram93_leftRows.map Grid.ofRows
private theorem box27919_1_gram93_left_eq : splitChild? row27919Orientation.signs box27919_1_gram93_run0 0 0 3 7 (62142239410324) false = box27919_1_gram93_left := by decide +kernel

private def box27919_1_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram93_run0 0 0 3 7 (62142239410324) true).map Grid.toRows)
private def box27919_1_gram93_right : Option (Grid 12) := box27919_1_gram93_rightRows.map Grid.ofRows
private theorem box27919_1_gram93_right_eq : splitChild? row27919Orientation.signs box27919_1_gram93_run0 0 0 3 7 (62142239410324) true = box27919_1_gram93_right := by decide +kernel

private def box27919_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram93_left.bind (run row27919Orientation.signs 16 0x9450715490535341504140319740547143713270945043757154547150717031))).map Grid.toRows)
private def box27919_1_gram94_run0 : Option (Grid 12) := box27919_1_gram94_run0Rows.map Grid.ofRows
private theorem box27919_1_gram94_run0_eq : (box27919_1_gram93_left.bind (run row27919Orientation.signs 16 0x9450715490535341504140319740547143713270945043757154547150717031)) = box27919_1_gram94_run0 := by decide +kernel

private theorem box27919_1_gram94_run : box27919_1_gram93_left.bind (run row27919Orientation.signs 16 0x9450715490535341504140319740547143713270945043757154547150717031) = box27919_1_gram94_run0 :=
  box27919_1_gram94_run0_eq

private def box27919_1_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram94_run0 0 0 3 7 (38411486819982) false).map Grid.toRows)
private def box27919_1_gram94_left : Option (Grid 12) := box27919_1_gram94_leftRows.map Grid.ofRows
private theorem box27919_1_gram94_left_eq : splitChild? row27919Orientation.signs box27919_1_gram94_run0 0 0 3 7 (38411486819982) false = box27919_1_gram94_left := by decide +kernel

private def box27919_1_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram94_run0 0 0 3 7 (38411486819982) true).map Grid.toRows)
private def box27919_1_gram94_right : Option (Grid 12) := box27919_1_gram94_rightRows.map Grid.ofRows
private theorem box27919_1_gram94_right_eq : splitChild? row27919Orientation.signs box27919_1_gram94_run0 0 0 3 7 (38411486819982) true = box27919_1_gram94_right := by decide +kernel

private def box27919_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram94_left.bind (run row27919Orientation.signs 9 0x32a5a395a574a7913210a194917321739753))).map Grid.toRows)
private def box27919_1_gram95_run0 : Option (Grid 12) := box27919_1_gram95_run0Rows.map Grid.ofRows
private theorem box27919_1_gram95_run0_eq : (box27919_1_gram94_left.bind (run row27919Orientation.signs 9 0x32a5a395a574a7913210a194917321739753)) = box27919_1_gram95_run0 := by decide +kernel

private theorem box27919_1_gram95_run : box27919_1_gram94_left.bind (run row27919Orientation.signs 9 0x32a5a395a574a7913210a194917321739753) = box27919_1_gram95_run0 :=
  box27919_1_gram95_run0_eq

def box27919_1_gram95 : Tree 12 := .close 9 0x32a5a395a574a7913210a194917321739753
private theorem box27919_1_gram95_checked : box27919_1_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram94_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram95_run (by decide +kernel)

private def box27919_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram94_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413250a19452739173975353714371))).map Grid.toRows)
private def box27919_1_gram96_run0 : Option (Grid 12) := box27919_1_gram96_run0Rows.map Grid.ofRows
private theorem box27919_1_gram96_run0_eq : (box27919_1_gram94_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413250a19452739173975353714371)) = box27919_1_gram96_run0 := by decide +kernel

private theorem box27919_1_gram96_run : box27919_1_gram94_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413250a19452739173975353714371) = box27919_1_gram96_run0 :=
  box27919_1_gram96_run0_eq

def box27919_1_gram96 : Tree 12 := .close 13 0x32a5a395a5745273a79153413250a19452739173975353714371
private theorem box27919_1_gram96_checked : box27919_1_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram94_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram96_run (by decide +kernel)

def box27919_1_gram94 : Tree 12 := .split 16 0x9450715490535341504140319740547143713270945043757154547150717031 3 7 (38411486819982) box27919_1_gram95 box27919_1_gram96
private theorem box27919_1_gram94_checked : box27919_1_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram93_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram94_run box27919_1_gram94_left_eq box27919_1_gram94_right_eq box27919_1_gram95_checked box27919_1_gram96_checked

private def box27919_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram93_right.bind (run row27919Orientation.signs 15 0x715497835471715454717154547170317154547171545471437571545471))).map Grid.toRows)
private def box27919_1_gram97_run0 : Option (Grid 12) := box27919_1_gram97_run0Rows.map Grid.ofRows
private theorem box27919_1_gram97_run0_eq : (box27919_1_gram93_right.bind (run row27919Orientation.signs 15 0x715497835471715454717154547170317154547171545471437571545471)) = box27919_1_gram97_run0 := by decide +kernel

private theorem box27919_1_gram97_run : box27919_1_gram93_right.bind (run row27919Orientation.signs 15 0x715497835471715454717154547170317154547171545471437571545471) = box27919_1_gram97_run0 :=
  box27919_1_gram97_run0_eq

private def box27919_1_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram97_run0 0 0 3 7 (85872992000666) false).map Grid.toRows)
private def box27919_1_gram97_left : Option (Grid 12) := box27919_1_gram97_leftRows.map Grid.ofRows
private theorem box27919_1_gram97_left_eq : splitChild? row27919Orientation.signs box27919_1_gram97_run0 0 0 3 7 (85872992000666) false = box27919_1_gram97_left := by decide +kernel

private def box27919_1_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram97_run0 0 0 3 7 (85872992000666) true).map Grid.toRows)
private def box27919_1_gram97_right : Option (Grid 12) := box27919_1_gram97_rightRows.map Grid.ofRows
private theorem box27919_1_gram97_right_eq : splitChild? row27919Orientation.signs box27919_1_gram97_run0 0 0 3 7 (85872992000666) true = box27919_1_gram97_right := by decide +kernel

private def box27919_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram97_left.bind (run row27919Orientation.signs 1 0x5371))).map Grid.toRows)
private def box27919_1_gram98_run0 : Option (Grid 12) := box27919_1_gram98_run0Rows.map Grid.ofRows
private theorem box27919_1_gram98_run0_eq : (box27919_1_gram97_left.bind (run row27919Orientation.signs 1 0x5371)) = box27919_1_gram98_run0 := by decide +kernel

private theorem box27919_1_gram98_run : box27919_1_gram97_left.bind (run row27919Orientation.signs 1 0x5371) = box27919_1_gram98_run0 :=
  box27919_1_gram98_run0_eq

private def box27919_1_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram98_run0 0 0 3 7 (74007615705495) false).map Grid.toRows)
private def box27919_1_gram98_left : Option (Grid 12) := box27919_1_gram98_leftRows.map Grid.ofRows
private theorem box27919_1_gram98_left_eq : splitChild? row27919Orientation.signs box27919_1_gram98_run0 0 0 3 7 (74007615705495) false = box27919_1_gram98_left := by decide +kernel

private def box27919_1_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram98_run0 0 0 3 7 (74007615705495) true).map Grid.toRows)
private def box27919_1_gram98_right : Option (Grid 12) := box27919_1_gram98_rightRows.map Grid.ofRows
private theorem box27919_1_gram98_right_eq : splitChild? row27919Orientation.signs box27919_1_gram98_run0 0 0 3 7 (74007615705495) true = box27919_1_gram98_right := by decide +kernel

private def box27919_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram98_left.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a7913250a194917397539453437150717031))).map Grid.toRows)
private def box27919_1_gram99_run0 : Option (Grid 12) := box27919_1_gram99_run0Rows.map Grid.ofRows
private theorem box27919_1_gram99_run0_eq : (box27919_1_gram98_left.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a7913250a194917397539453437150717031)) = box27919_1_gram99_run0 := by decide +kernel

private theorem box27919_1_gram99_run : box27919_1_gram98_left.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a7913250a194917397539453437150717031) = box27919_1_gram99_run0 :=
  box27919_1_gram99_run0_eq

def box27919_1_gram99 : Tree 12 := .close 13 0x32a5a395a5745273a7913250a194917397539453437150717031
private theorem box27919_1_gram99_checked : box27919_1_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram98_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram99_run (by decide +kernel)

private def box27919_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram98_right.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913270a194917397539453537143717031))).map Grid.toRows)
private def box27919_1_gram100_run0 : Option (Grid 12) := box27919_1_gram100_run0Rows.map Grid.ofRows
private theorem box27919_1_gram100_run0_eq : (box27919_1_gram98_right.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913270a194917397539453537143717031)) = box27919_1_gram100_run0 := by decide +kernel

private theorem box27919_1_gram100_run : box27919_1_gram98_right.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913270a194917397539453537143717031) = box27919_1_gram100_run0 :=
  box27919_1_gram100_run0_eq

def box27919_1_gram100 : Tree 12 := .close 12 0x32a5a395a574a7913270a194917397539453537143717031
private theorem box27919_1_gram100_checked : box27919_1_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram98_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram100_run (by decide +kernel)

def box27919_1_gram98 : Tree 12 := .split 1 0x5371 3 7 (74007615705495) box27919_1_gram99 box27919_1_gram100
private theorem box27919_1_gram98_checked : box27919_1_gram98.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram97_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram98_run box27919_1_gram98_left_eq box27919_1_gram98_right_eq box27919_1_gram99_checked box27919_1_gram100_checked

private def box27919_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram97_right.bind (run row27919Orientation.signs 32 0x20766084768370838073648263826072806270628271427121803270826063408620762063847083648260828062648160816371827142716041218061828271218061b5b1756582827164802180b785857184718271403121808273817321738073425360725371437170313270))).map Grid.toRows)
private def box27919_1_gram101_run0 : Option (Grid 12) := box27919_1_gram101_run0Rows.map Grid.ofRows
private theorem box27919_1_gram101_run0_eq : (box27919_1_gram97_right.bind (run row27919Orientation.signs 32 0x20766084768370838073648263826072806270628271427121803270826063408620762063847083648260828062648160816371827142716041218061828271218061b5b1756582827164802180b785857184718271403121808273817321738073425360725371437170313270)) = box27919_1_gram101_run0 := by decide +kernel

private def box27919_1_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram101_run0.bind (run row27919Orientation.signs 23 0x20766084768370838073648263826072806270628271427121803270826063408620762063847083648260828062))).map Grid.toRows)
private def box27919_1_gram101_run32 : Option (Grid 12) := box27919_1_gram101_run32Rows.map Grid.ofRows
private theorem box27919_1_gram101_run32_eq : (box27919_1_gram101_run0.bind (run row27919Orientation.signs 23 0x20766084768370838073648263826072806270628271427121803270826063408620762063847083648260828062)) = box27919_1_gram101_run32 := by decide +kernel

private theorem box27919_1_gram101_run : box27919_1_gram97_right.bind (run row27919Orientation.signs 55 0x20766084768370838073648263826072806270628271427121803270826063408620762063847083648260828062648160816371827142716041218061828271218061b5b1756582827164802180b785857184718271403121808273817321738073425360725371437170313270) = box27919_1_gram101_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0x20766084768370838073648263826072806270628271427121803270826063408620762063847083648260828062648160816371827142716041218061828271218061b5b1756582827164802180b785857184718271403121808273817321738073425360725371437170313270 box27919_1_gram101_run0_eq (box27919_1_gram101_run32_eq)

def box27919_1_gram101 : Tree 12 := .close 55 0x20766084768370838073648263826072806270628271427121803270826063408620762063847083648260828062648160816371827142716041218061828271218061b5b1756582827164802180b785857184718271403121808273817321738073425360725371437170313270
private theorem box27919_1_gram101_checked : box27919_1_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram97_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram101_run (by decide +kernel)

def box27919_1_gram97 : Tree 12 := .split 15 0x715497835471715454717154547170317154547171545471437571545471 3 7 (85872992000666) box27919_1_gram98 box27919_1_gram101
private theorem box27919_1_gram97_checked : box27919_1_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram93_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram97_run box27919_1_gram97_left_eq box27919_1_gram97_right_eq box27919_1_gram98_checked box27919_1_gram101_checked

def box27919_1_gram93 : Tree 12 := .split 5 0x71545471854171545471 3 7 (62142239410324) box27919_1_gram94 box27919_1_gram97
theorem box27919_1_gram93_checked : box27919_1_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram93_run box27919_1_gram93_left_eq box27919_1_gram93_right_eq box27919_1_gram94_checked box27919_1_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_13_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram272_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram300_run0 : Option (Grid 11) := box36653_13_gram300_run0Rows.map Grid.ofRows
private theorem box36653_13_gram300_run0_eq : (box36653_13_gram272_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram300_run0 := by decide +kernel

private theorem box36653_13_gram300_run : box36653_13_gram272_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram300_run0 :=
  box36653_13_gram300_run0_eq

private def box36653_13_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram300_run0 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram300_left : Option (Grid 11) := box36653_13_gram300_leftRows.map Grid.ofRows
private theorem box36653_13_gram300_left_eq : splitChild? row36653Orientation.signs box36653_13_gram300_run0 0 0 0 8 (76457783358413) false = box36653_13_gram300_left := by decide +kernel

private def box36653_13_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram300_run0 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram300_right : Option (Grid 11) := box36653_13_gram300_rightRows.map Grid.ofRows
private theorem box36653_13_gram300_right_eq : splitChild? row36653Orientation.signs box36653_13_gram300_run0 0 0 0 8 (76457783358413) true = box36653_13_gram300_right := by decide +kernel

private theorem box36653_13_gram301_run : box36653_13_gram300_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram300_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram300_left

private def box36653_13_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram300_left 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram301_left : Option (Grid 11) := box36653_13_gram301_leftRows.map Grid.ofRows
private theorem box36653_13_gram301_left_eq : splitChild? row36653Orientation.signs box36653_13_gram300_left 0 0 5 8 (-125969007956764) false = box36653_13_gram301_left := by decide +kernel

private def box36653_13_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram300_left 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram301_right : Option (Grid 11) := box36653_13_gram301_rightRows.map Grid.ofRows
private theorem box36653_13_gram301_right_eq : splitChild? row36653Orientation.signs box36653_13_gram300_left 0 0 5 8 (-125969007956764) true = box36653_13_gram301_right := by decide +kernel

private def box36653_13_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram301_left.bind (run row36653Orientation.signs 8 0x605240515480652060524051548065a840854051))).map Grid.toRows)
private def box36653_13_gram302_run0 : Option (Grid 11) := box36653_13_gram302_run0Rows.map Grid.ofRows
private theorem box36653_13_gram302_run0_eq : (box36653_13_gram301_left.bind (run row36653Orientation.signs 8 0x605240515480652060524051548065a840854051)) = box36653_13_gram302_run0 := by decide +kernel

private def box36653_13_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram302_run0.bind (run row36653Orientation.signs 2 0x60524051))).map Grid.toRows)
private def box36653_13_gram302_run8 : Option (Grid 11) := box36653_13_gram302_run8Rows.map Grid.ofRows
private theorem box36653_13_gram302_run8_eq : (box36653_13_gram302_run0.bind (run row36653Orientation.signs 2 0x60524051)) = box36653_13_gram302_run8 := by decide +kernel

private theorem box36653_13_gram302_run : box36653_13_gram301_left.bind (run row36653Orientation.signs 10 0x605240515480652060524051548065a840854051) = box36653_13_gram302_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x605240515480652060524051548065a840854051 box36653_13_gram302_run0_eq (box36653_13_gram302_run8_eq)

private def box36653_13_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram302_run8 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram302_left : Option (Grid 11) := box36653_13_gram302_leftRows.map Grid.ofRows
private theorem box36653_13_gram302_left_eq : splitChild? row36653Orientation.signs box36653_13_gram302_run8 0 0 0 5 (187858038704699) false = box36653_13_gram302_left := by decide +kernel

private def box36653_13_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram302_run8 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram302_right : Option (Grid 11) := box36653_13_gram302_rightRows.map Grid.ofRows
private theorem box36653_13_gram302_right_eq : splitChild? row36653Orientation.signs box36653_13_gram302_run8 0 0 0 5 (187858038704699) true = box36653_13_gram302_right := by decide +kernel

private def box36653_13_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram302_left.bind (run row36653Orientation.signs 8 0x40515480a6856520612064a8a685605265206052652061846052815021506520))).map Grid.toRows)
private def box36653_13_gram303_run0 : Option (Grid 11) := box36653_13_gram303_run0Rows.map Grid.ofRows
private theorem box36653_13_gram303_run0_eq : (box36653_13_gram302_left.bind (run row36653Orientation.signs 8 0x40515480a6856520612064a8a685605265206052652061846052815021506520)) = box36653_13_gram303_run0 := by decide +kernel

private def box36653_13_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram303_run0.bind (run row36653Orientation.signs 8 0x40515480a6856520612064a8a6856052))).map Grid.toRows)
private def box36653_13_gram303_run8 : Option (Grid 11) := box36653_13_gram303_run8Rows.map Grid.ofRows
private theorem box36653_13_gram303_run8_eq : (box36653_13_gram303_run0.bind (run row36653Orientation.signs 8 0x40515480a6856520612064a8a6856052)) = box36653_13_gram303_run8 := by decide +kernel

private theorem box36653_13_gram303_run : box36653_13_gram302_left.bind (run row36653Orientation.signs 16 0x40515480a6856520612064a8a685605265206052652061846052815021506520) = box36653_13_gram303_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x40515480a6856520612064a8a685605265206052652061846052815021506520 box36653_13_gram303_run0_eq (box36653_13_gram303_run8_eq)

private def box36653_13_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram303_run8 0 0 0 8 (64079977208826) false).map Grid.toRows)
private def box36653_13_gram303_left : Option (Grid 11) := box36653_13_gram303_leftRows.map Grid.ofRows
private theorem box36653_13_gram303_left_eq : splitChild? row36653Orientation.signs box36653_13_gram303_run8 0 0 0 8 (64079977208826) false = box36653_13_gram303_left := by decide +kernel

private def box36653_13_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram303_run8 0 0 0 8 (64079977208826) true).map Grid.toRows)
private def box36653_13_gram303_right : Option (Grid 11) := box36653_13_gram303_rightRows.map Grid.ofRows
private theorem box36653_13_gram303_right_eq : splitChild? row36653Orientation.signs box36653_13_gram303_run8 0 0 0 8 (64079977208826) true = box36653_13_gram303_right := by decide +kernel

private def box36653_13_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram303_left.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380a054a083a05140515480a36464a2a142405154804380531042104286a285405164315480538043803180825081508210))).map Grid.toRows)
private def box36653_13_gram304_run0 : Option (Grid 11) := box36653_13_gram304_run0Rows.map Grid.ofRows
private theorem box36653_13_gram304_run0_eq : (box36653_13_gram303_left.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380a054a083a05140515480a36464a2a142405154804380531042104286a285405164315480538043803180825081508210)) = box36653_13_gram304_run0 := by decide +kernel

private def box36653_13_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram304_run0.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380a054a083a05140515480a36464a2a142405154804380531042104286a2854051))).map Grid.toRows)
private def box36653_13_gram304_run8 : Option (Grid 11) := box36653_13_gram304_run8Rows.map Grid.ofRows
private theorem box36653_13_gram304_run8_eq : (box36653_13_gram304_run0.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380a054a083a05140515480a36464a2a142405154804380531042104286a2854051)) = box36653_13_gram304_run8 := by decide +kernel

private def box36653_13_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram304_run8.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380a054a083a05140515480a36464a2a142))).map Grid.toRows)
private def box36653_13_gram304_run16 : Option (Grid 11) := box36653_13_gram304_run16Rows.map Grid.ofRows
private theorem box36653_13_gram304_run16_eq : (box36653_13_gram304_run8.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380a054a083a05140515480a36464a2a142)) = box36653_13_gram304_run16 := by decide +kernel

private def box36653_13_gram304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram304_run16.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380))).map Grid.toRows)
private def box36653_13_gram304_run24 : Option (Grid 11) := box36653_13_gram304_run24Rows.map Grid.ofRows
private theorem box36653_13_gram304_run24_eq : (box36653_13_gram304_run16.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380)) = box36653_13_gram304_run24 := by decide +kernel

private def box36653_13_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram304_run24.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a25465436052405143806520541053a8))).map Grid.toRows)
private def box36653_13_gram304_run32 : Option (Grid 11) := box36653_13_gram304_run32Rows.map Grid.ofRows
private theorem box36653_13_gram304_run32_eq : (box36653_13_gram304_run24.bind (run row36653Orientation.signs 8 0x421042a64086a6856084a25465436052405143806520541053a8)) = box36653_13_gram304_run32 := by decide +kernel

private def box36653_13_gram304_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram304_run32.bind (run row36653Orientation.signs 5 0x421042a64086a6856084))).map Grid.toRows)
private def box36653_13_gram304_run40 : Option (Grid 11) := box36653_13_gram304_run40Rows.map Grid.ofRows
private theorem box36653_13_gram304_run40_eq : (box36653_13_gram304_run32.bind (run row36653Orientation.signs 5 0x421042a64086a6856084)) = box36653_13_gram304_run40 := by decide +kernel

private theorem box36653_13_gram304_run : box36653_13_gram303_left.bind (run row36653Orientation.signs 45 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380a054a083a05140515480a36464a2a142405154804380531042104286a285405164315480538043803180825081508210) = box36653_13_gram304_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380a054a083a05140515480a36464a2a142405154804380531042104286a285405164315480538043803180825081508210 box36653_13_gram304_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380a054a083a05140515480a36464a2a142405154804380531042104286a2854051 box36653_13_gram304_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380a054a083a05140515480a36464a2a142 box36653_13_gram304_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380 box36653_13_gram304_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x421042a64086a6856084a25465436052405143806520541053a8 box36653_13_gram304_run32_eq (box36653_13_gram304_run40_eq)))))

def box36653_13_gram304 : Tree 11 := .close 45 0x421042a64086a6856084a25465436052405143806520541053a8428640866084a35464a0a68054804380a054a083a05140515480a36464a2a142405154804380531042104286a285405164315480538043803180825081508210
private theorem box36653_13_gram304_checked : box36653_13_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram303_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram304_run (by decide +kernel)

private def box36653_13_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram303_right.bind (run row36653Orientation.signs 8 0x60846052405164306520541040864385605240516431658054805380438031808150))).map Grid.toRows)
private def box36653_13_gram305_run0 : Option (Grid 11) := box36653_13_gram305_run0Rows.map Grid.ofRows
private theorem box36653_13_gram305_run0_eq : (box36653_13_gram303_right.bind (run row36653Orientation.signs 8 0x60846052405164306520541040864385605240516431658054805380438031808150)) = box36653_13_gram305_run0 := by decide +kernel

private def box36653_13_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram305_run0.bind (run row36653Orientation.signs 8 0x608460524051643065205410408643856052))).map Grid.toRows)
private def box36653_13_gram305_run8 : Option (Grid 11) := box36653_13_gram305_run8Rows.map Grid.ofRows
private theorem box36653_13_gram305_run8_eq : (box36653_13_gram305_run0.bind (run row36653Orientation.signs 8 0x608460524051643065205410408643856052)) = box36653_13_gram305_run8 := by decide +kernel

private def box36653_13_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram305_run8.bind (run row36653Orientation.signs 1 0x6084))).map Grid.toRows)
private def box36653_13_gram305_run16 : Option (Grid 11) := box36653_13_gram305_run16Rows.map Grid.ofRows
private theorem box36653_13_gram305_run16_eq : (box36653_13_gram305_run8.bind (run row36653Orientation.signs 1 0x6084)) = box36653_13_gram305_run16 := by decide +kernel

private theorem box36653_13_gram305_run : box36653_13_gram303_right.bind (run row36653Orientation.signs 17 0x60846052405164306520541040864385605240516431658054805380438031808150) = box36653_13_gram305_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x60846052405164306520541040864385605240516431658054805380438031808150 box36653_13_gram305_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x608460524051643065205410408643856052 box36653_13_gram305_run8_eq (box36653_13_gram305_run16_eq))

def box36653_13_gram305 : Tree 11 := .close 17 0x60846052405164306520541040864385605240516431658054805380438031808150
private theorem box36653_13_gram305_checked : box36653_13_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram303_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram305_run (by decide +kernel)

def box36653_13_gram303 : Tree 11 := .split 16 0x40515480a6856520612064a8a685605265206052652061846052815021506520 0 8 (64079977208826) box36653_13_gram304 box36653_13_gram305
private theorem box36653_13_gram303_checked : box36653_13_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram302_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram303_run box36653_13_gram303_left_eq box36653_13_gram303_right_eq box36653_13_gram304_checked box36653_13_gram305_checked

private def box36653_13_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram302_right.bind (run row36653Orientation.signs 8 0x105454634051438053606520541053a840866084a35464536052405154804380652053203210408560524051658054803180815021506520))).map Grid.toRows)
private def box36653_13_gram306_run0 : Option (Grid 11) := box36653_13_gram306_run0Rows.map Grid.ofRows
private theorem box36653_13_gram306_run0_eq : (box36653_13_gram302_right.bind (run row36653Orientation.signs 8 0x105454634051438053606520541053a840866084a35464536052405154804380652053203210408560524051658054803180815021506520)) = box36653_13_gram306_run0 := by decide +kernel

private def box36653_13_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram306_run0.bind (run row36653Orientation.signs 8 0x105454634051438053606520541053a840866084a354645360524051548043806520532032104085))).map Grid.toRows)
private def box36653_13_gram306_run8 : Option (Grid 11) := box36653_13_gram306_run8Rows.map Grid.ofRows
private theorem box36653_13_gram306_run8_eq : (box36653_13_gram306_run0.bind (run row36653Orientation.signs 8 0x105454634051438053606520541053a840866084a354645360524051548043806520532032104085)) = box36653_13_gram306_run8 := by decide +kernel

private def box36653_13_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram306_run8.bind (run row36653Orientation.signs 8 0x105454634051438053606520541053a840866084a3546453))).map Grid.toRows)
private def box36653_13_gram306_run16 : Option (Grid 11) := box36653_13_gram306_run16Rows.map Grid.ofRows
private theorem box36653_13_gram306_run16_eq : (box36653_13_gram306_run8.bind (run row36653Orientation.signs 8 0x105454634051438053606520541053a840866084a3546453)) = box36653_13_gram306_run16 := by decide +kernel

private def box36653_13_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram306_run16.bind (run row36653Orientation.signs 4 0x1054546340514380))).map Grid.toRows)
private def box36653_13_gram306_run24 : Option (Grid 11) := box36653_13_gram306_run24Rows.map Grid.ofRows
private theorem box36653_13_gram306_run24_eq : (box36653_13_gram306_run16.bind (run row36653Orientation.signs 4 0x1054546340514380)) = box36653_13_gram306_run24 := by decide +kernel

private theorem box36653_13_gram306_run : box36653_13_gram302_right.bind (run row36653Orientation.signs 28 0x105454634051438053606520541053a840866084a35464536052405154804380652053203210408560524051658054803180815021506520) = box36653_13_gram306_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x105454634051438053606520541053a840866084a35464536052405154804380652053203210408560524051658054803180815021506520 box36653_13_gram306_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x105454634051438053606520541053a840866084a354645360524051548043806520532032104085 box36653_13_gram306_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x105454634051438053606520541053a840866084a3546453 box36653_13_gram306_run16_eq (box36653_13_gram306_run24_eq)))

def box36653_13_gram306 : Tree 11 := .close 28 0x105454634051438053606520541053a840866084a35464536052405154804380652053203210408560524051658054803180815021506520
private theorem box36653_13_gram306_checked : box36653_13_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram302_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram306_run (by decide +kernel)

def box36653_13_gram302 : Tree 11 := .split 10 0x605240515480652060524051548065a840854051 0 5 (187858038704699) box36653_13_gram303 box36653_13_gram306
private theorem box36653_13_gram302_checked : box36653_13_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram301_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram302_run box36653_13_gram302_left_eq box36653_13_gram302_right_eq box36653_13_gram303_checked box36653_13_gram306_checked

private theorem box36653_13_gram307_run : box36653_13_gram301_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram301_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram301_right

private def box36653_13_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram301_right 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram307_left : Option (Grid 11) := box36653_13_gram307_leftRows.map Grid.ofRows
private theorem box36653_13_gram307_left_eq : splitChild? row36653Orientation.signs box36653_13_gram301_right 0 0 0 5 (187858038704699) false = box36653_13_gram307_left := by decide +kernel

private def box36653_13_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram301_right 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram307_right : Option (Grid 11) := box36653_13_gram307_rightRows.map Grid.ofRows
private theorem box36653_13_gram307_right_eq : splitChild? row36653Orientation.signs box36653_13_gram301_right 0 0 0 5 (187858038704699) true = box36653_13_gram307_right := by decide +kernel

private def box36653_13_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram307_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_13_gram308_run0 : Option (Grid 11) := box36653_13_gram308_run0Rows.map Grid.ofRows
private theorem box36653_13_gram308_run0_eq : (box36653_13_gram307_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_13_gram308_run0 := by decide +kernel

private theorem box36653_13_gram308_run : box36653_13_gram307_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_13_gram308_run0 :=
  box36653_13_gram308_run0_eq

private def box36653_13_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram308_run0 0 0 5 8 (-113591201807177) false).map Grid.toRows)
private def box36653_13_gram308_left : Option (Grid 11) := box36653_13_gram308_leftRows.map Grid.ofRows
private theorem box36653_13_gram308_left_eq : splitChild? row36653Orientation.signs box36653_13_gram308_run0 0 0 5 8 (-113591201807177) false = box36653_13_gram308_left := by decide +kernel

private def box36653_13_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram308_run0 0 0 5 8 (-113591201807177) true).map Grid.toRows)
private def box36653_13_gram308_right : Option (Grid 11) := box36653_13_gram308_rightRows.map Grid.ofRows
private theorem box36653_13_gram308_right_eq : splitChild? row36653Orientation.signs box36653_13_gram308_run0 0 0 5 8 (-113591201807177) true = box36653_13_gram308_right := by decide +kernel

private def box36653_13_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram308_left.bind (run row36653Orientation.signs 5 0x40515310548031808150))).map Grid.toRows)
private def box36653_13_gram309_run0 : Option (Grid 11) := box36653_13_gram309_run0Rows.map Grid.ofRows
private theorem box36653_13_gram309_run0_eq : (box36653_13_gram308_left.bind (run row36653Orientation.signs 5 0x40515310548031808150)) = box36653_13_gram309_run0 := by decide +kernel

private theorem box36653_13_gram309_run : box36653_13_gram308_left.bind (run row36653Orientation.signs 5 0x40515310548031808150) = box36653_13_gram309_run0 :=
  box36653_13_gram309_run0_eq

private def box36653_13_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram309_run0 0 0 0 8 (64079977208826) false).map Grid.toRows)
private def box36653_13_gram309_left : Option (Grid 11) := box36653_13_gram309_leftRows.map Grid.ofRows
private theorem box36653_13_gram309_left_eq : splitChild? row36653Orientation.signs box36653_13_gram309_run0 0 0 0 8 (64079977208826) false = box36653_13_gram309_left := by decide +kernel

private def box36653_13_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram309_run0 0 0 0 8 (64079977208826) true).map Grid.toRows)
private def box36653_13_gram309_right : Option (Grid 11) := box36653_13_gram309_rightRows.map Grid.ofRows
private theorem box36653_13_gram309_right_eq : splitChild? row36653Orientation.signs box36653_13_gram309_run0 0 0 0 8 (64079977208826) true = box36653_13_gram309_right := by decide +kernel

private def box36653_13_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram309_left.bind (run row36653Orientation.signs 8 0x31626152326165316120321061846453658253804380318082508150))).map Grid.toRows)
private def box36653_13_gram310_run0 : Option (Grid 11) := box36653_13_gram310_run0Rows.map Grid.ofRows
private theorem box36653_13_gram310_run0_eq : (box36653_13_gram309_left.bind (run row36653Orientation.signs 8 0x31626152326165316120321061846453658253804380318082508150)) = box36653_13_gram310_run0 := by decide +kernel

private def box36653_13_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram310_run0.bind (run row36653Orientation.signs 6 0x316261523261653161203210))).map Grid.toRows)
private def box36653_13_gram310_run8 : Option (Grid 11) := box36653_13_gram310_run8Rows.map Grid.ofRows
private theorem box36653_13_gram310_run8_eq : (box36653_13_gram310_run0.bind (run row36653Orientation.signs 6 0x316261523261653161203210)) = box36653_13_gram310_run8 := by decide +kernel

private theorem box36653_13_gram310_run : box36653_13_gram309_left.bind (run row36653Orientation.signs 14 0x31626152326165316120321061846453658253804380318082508150) = box36653_13_gram310_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x31626152326165316120321061846453658253804380318082508150 box36653_13_gram310_run0_eq (box36653_13_gram310_run8_eq)

def box36653_13_gram310 : Tree 11 := .close 14 0x31626152326165316120321061846453658253804380318082508150
private theorem box36653_13_gram310_checked : box36653_13_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram309_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram310_run (by decide +kernel)

private def box36653_13_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram309_right.bind (run row36653Orientation.signs 8 0x1084406381626052405261323261405165315431432143803260612042104286408561846453658260526580548053804380318082508150))).map Grid.toRows)
private def box36653_13_gram311_run0 : Option (Grid 11) := box36653_13_gram311_run0Rows.map Grid.ofRows
private theorem box36653_13_gram311_run0_eq : (box36653_13_gram309_right.bind (run row36653Orientation.signs 8 0x1084406381626052405261323261405165315431432143803260612042104286408561846453658260526580548053804380318082508150)) = box36653_13_gram311_run0 := by decide +kernel

private def box36653_13_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram311_run0.bind (run row36653Orientation.signs 8 0x10844063816260524052613232614051653154314321438032606120421042864085618464536582))).map Grid.toRows)
private def box36653_13_gram311_run8 : Option (Grid 11) := box36653_13_gram311_run8Rows.map Grid.ofRows
private theorem box36653_13_gram311_run8_eq : (box36653_13_gram311_run0.bind (run row36653Orientation.signs 8 0x10844063816260524052613232614051653154314321438032606120421042864085618464536582)) = box36653_13_gram311_run8 := by decide +kernel

private def box36653_13_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram311_run8.bind (run row36653Orientation.signs 8 0x108440638162605240526132326140516531543143214380))).map Grid.toRows)
private def box36653_13_gram311_run16 : Option (Grid 11) := box36653_13_gram311_run16Rows.map Grid.ofRows
private theorem box36653_13_gram311_run16_eq : (box36653_13_gram311_run8.bind (run row36653Orientation.signs 8 0x108440638162605240526132326140516531543143214380)) = box36653_13_gram311_run16 := by decide +kernel

private def box36653_13_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram311_run16.bind (run row36653Orientation.signs 4 0x1084406381626052))).map Grid.toRows)
private def box36653_13_gram311_run24 : Option (Grid 11) := box36653_13_gram311_run24Rows.map Grid.ofRows
private theorem box36653_13_gram311_run24_eq : (box36653_13_gram311_run16.bind (run row36653Orientation.signs 4 0x1084406381626052)) = box36653_13_gram311_run24 := by decide +kernel

private theorem box36653_13_gram311_run : box36653_13_gram309_right.bind (run row36653Orientation.signs 28 0x1084406381626052405261323261405165315431432143803260612042104286408561846453658260526580548053804380318082508150) = box36653_13_gram311_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x1084406381626052405261323261405165315431432143803260612042104286408561846453658260526580548053804380318082508150 box36653_13_gram311_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x10844063816260524052613232614051653154314321438032606120421042864085618464536582 box36653_13_gram311_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x108440638162605240526132326140516531543143214380 box36653_13_gram311_run16_eq (box36653_13_gram311_run24_eq)))

def box36653_13_gram311 : Tree 11 := .close 28 0x1084406381626052405261323261405165315431432143803260612042104286408561846453658260526580548053804380318082508150
private theorem box36653_13_gram311_checked : box36653_13_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram309_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram311_run (by decide +kernel)

def box36653_13_gram309 : Tree 11 := .split 5 0x40515310548031808150 0 8 (64079977208826) box36653_13_gram310 box36653_13_gram311
private theorem box36653_13_gram309_checked : box36653_13_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram308_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram309_run box36653_13_gram309_left_eq box36653_13_gram309_right_eq box36653_13_gram310_checked box36653_13_gram311_checked

private def box36653_13_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram308_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_13_gram312_run0 : Option (Grid 11) := box36653_13_gram312_run0Rows.map Grid.ofRows
private theorem box36653_13_gram312_run0_eq : (box36653_13_gram308_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_13_gram312_run0 := by decide +kernel

private theorem box36653_13_gram312_run : box36653_13_gram308_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_13_gram312_run0 :=
  box36653_13_gram312_run0_eq

private def box36653_13_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram312_run0 0 0 0 8 (64079977208826) false).map Grid.toRows)
private def box36653_13_gram312_left : Option (Grid 11) := box36653_13_gram312_leftRows.map Grid.ofRows
private theorem box36653_13_gram312_left_eq : splitChild? row36653Orientation.signs box36653_13_gram312_run0 0 0 0 8 (64079977208826) false = box36653_13_gram312_left := by decide +kernel

private def box36653_13_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram312_run0 0 0 0 8 (64079977208826) true).map Grid.toRows)
private def box36653_13_gram312_right : Option (Grid 11) := box36653_13_gram312_rightRows.map Grid.ofRows
private theorem box36653_13_gram312_right_eq : splitChild? row36653Orientation.signs box36653_13_gram312_run0 0 0 0 8 (64079977208826) true = box36653_13_gram312_right := by decide +kernel

private def box36653_13_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram312_left.bind (run row36653Orientation.signs 8 0x3162613232616120321061846453658253804380318082508150))).map Grid.toRows)
private def box36653_13_gram313_run0 : Option (Grid 11) := box36653_13_gram313_run0Rows.map Grid.ofRows
private theorem box36653_13_gram313_run0_eq : (box36653_13_gram312_left.bind (run row36653Orientation.signs 8 0x3162613232616120321061846453658253804380318082508150)) = box36653_13_gram313_run0 := by decide +kernel

private def box36653_13_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram313_run0.bind (run row36653Orientation.signs 5 0x31626132326161203210))).map Grid.toRows)
private def box36653_13_gram313_run8 : Option (Grid 11) := box36653_13_gram313_run8Rows.map Grid.ofRows
private theorem box36653_13_gram313_run8_eq : (box36653_13_gram313_run0.bind (run row36653Orientation.signs 5 0x31626132326161203210)) = box36653_13_gram313_run8 := by decide +kernel

private theorem box36653_13_gram313_run : box36653_13_gram312_left.bind (run row36653Orientation.signs 13 0x3162613232616120321061846453658253804380318082508150) = box36653_13_gram313_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x3162613232616120321061846453658253804380318082508150 box36653_13_gram313_run0_eq (box36653_13_gram313_run8_eq)

def box36653_13_gram313 : Tree 11 := .close 13 0x3162613232616120321061846453658253804380318082508150
private theorem box36653_13_gram313_checked : box36653_13_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram312_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram313_run (by decide +kernel)

private def box36653_13_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram312_right.bind (run row36653Orientation.signs 8 0x316261523261653161203210618464536582548053804380318082508150))).map Grid.toRows)
private def box36653_13_gram314_run0 : Option (Grid 11) := box36653_13_gram314_run0Rows.map Grid.ofRows
private theorem box36653_13_gram314_run0_eq : (box36653_13_gram312_right.bind (run row36653Orientation.signs 8 0x316261523261653161203210618464536582548053804380318082508150)) = box36653_13_gram314_run0 := by decide +kernel

private def box36653_13_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram314_run0.bind (run row36653Orientation.signs 7 0x3162615232616531612032106184))).map Grid.toRows)
private def box36653_13_gram314_run8 : Option (Grid 11) := box36653_13_gram314_run8Rows.map Grid.ofRows
private theorem box36653_13_gram314_run8_eq : (box36653_13_gram314_run0.bind (run row36653Orientation.signs 7 0x3162615232616531612032106184)) = box36653_13_gram314_run8 := by decide +kernel

private theorem box36653_13_gram314_run : box36653_13_gram312_right.bind (run row36653Orientation.signs 15 0x316261523261653161203210618464536582548053804380318082508150) = box36653_13_gram314_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x316261523261653161203210618464536582548053804380318082508150 box36653_13_gram314_run0_eq (box36653_13_gram314_run8_eq)

def box36653_13_gram314 : Tree 11 := .close 15 0x316261523261653161203210618464536582548053804380318082508150
private theorem box36653_13_gram314_checked : box36653_13_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram312_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram314_run (by decide +kernel)

def box36653_13_gram312 : Tree 11 := .split 3 0x531031808150 0 8 (64079977208826) box36653_13_gram313 box36653_13_gram314
private theorem box36653_13_gram312_checked : box36653_13_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram308_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram312_run box36653_13_gram312_left_eq box36653_13_gram312_right_eq box36653_13_gram313_checked box36653_13_gram314_checked

def box36653_13_gram308 : Tree 11 := .split 2 0x40512150 5 8 (-113591201807177) box36653_13_gram309 box36653_13_gram312
private theorem box36653_13_gram308_checked : box36653_13_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram307_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram308_run box36653_13_gram308_left_eq box36653_13_gram308_right_eq box36653_13_gram309_checked box36653_13_gram312_checked

private def box36653_13_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram307_right.bind (run row36653Orientation.signs 8 0x612060324051548032104051318081502150))).map Grid.toRows)
private def box36653_13_gram315_run0 : Option (Grid 11) := box36653_13_gram315_run0Rows.map Grid.ofRows
private theorem box36653_13_gram315_run0_eq : (box36653_13_gram307_right.bind (run row36653Orientation.signs 8 0x612060324051548032104051318081502150)) = box36653_13_gram315_run0 := by decide +kernel

private def box36653_13_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram315_run0.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_13_gram315_run8 : Option (Grid 11) := box36653_13_gram315_run8Rows.map Grid.ofRows
private theorem box36653_13_gram315_run8_eq : (box36653_13_gram315_run0.bind (run row36653Orientation.signs 1 0x6120)) = box36653_13_gram315_run8 := by decide +kernel

private theorem box36653_13_gram315_run : box36653_13_gram307_right.bind (run row36653Orientation.signs 9 0x612060324051548032104051318081502150) = box36653_13_gram315_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x612060324051548032104051318081502150 box36653_13_gram315_run0_eq (box36653_13_gram315_run8_eq)

private def box36653_13_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram315_run8 0 0 5 8 (-113591201807177) false).map Grid.toRows)
private def box36653_13_gram315_left : Option (Grid 11) := box36653_13_gram315_leftRows.map Grid.ofRows
private theorem box36653_13_gram315_left_eq : splitChild? row36653Orientation.signs box36653_13_gram315_run8 0 0 5 8 (-113591201807177) false = box36653_13_gram315_left := by decide +kernel

private def box36653_13_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram315_run8 0 0 5 8 (-113591201807177) true).map Grid.toRows)
private def box36653_13_gram315_right : Option (Grid 11) := box36653_13_gram315_rightRows.map Grid.ofRows
private theorem box36653_13_gram315_right_eq : splitChild? row36653Orientation.signs box36653_13_gram315_run8 0 0 5 8 (-113591201807177) true = box36653_13_gram315_right := by decide +kernel

private def box36653_13_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram315_left.bind (run row36653Orientation.signs 8 0x605240515480652053106052405154806520312060524051548032606520605240516580548031808150))).map Grid.toRows)
private def box36653_13_gram316_run0 : Option (Grid 11) := box36653_13_gram316_run0Rows.map Grid.ofRows
private theorem box36653_13_gram316_run0_eq : (box36653_13_gram315_left.bind (run row36653Orientation.signs 8 0x605240515480652053106052405154806520312060524051548032606520605240516580548031808150)) = box36653_13_gram316_run0 := by decide +kernel

private def box36653_13_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram316_run0.bind (run row36653Orientation.signs 8 0x6052405154806520531060524051548065203120605240515480))).map Grid.toRows)
private def box36653_13_gram316_run8 : Option (Grid 11) := box36653_13_gram316_run8Rows.map Grid.ofRows
private theorem box36653_13_gram316_run8_eq : (box36653_13_gram316_run0.bind (run row36653Orientation.signs 8 0x6052405154806520531060524051548065203120605240515480)) = box36653_13_gram316_run8 := by decide +kernel

private def box36653_13_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram316_run8.bind (run row36653Orientation.signs 5 0x60524051548065205310))).map Grid.toRows)
private def box36653_13_gram316_run16 : Option (Grid 11) := box36653_13_gram316_run16Rows.map Grid.ofRows
private theorem box36653_13_gram316_run16_eq : (box36653_13_gram316_run8.bind (run row36653Orientation.signs 5 0x60524051548065205310)) = box36653_13_gram316_run16 := by decide +kernel

private theorem box36653_13_gram316_run : box36653_13_gram315_left.bind (run row36653Orientation.signs 21 0x605240515480652053106052405154806520312060524051548032606520605240516580548031808150) = box36653_13_gram316_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x605240515480652053106052405154806520312060524051548032606520605240516580548031808150 box36653_13_gram316_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x6052405154806520531060524051548065203120605240515480 box36653_13_gram316_run8_eq (box36653_13_gram316_run16_eq))

private def box36653_13_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram316_run16 0 0 0 8 (64079977208826) false).map Grid.toRows)
private def box36653_13_gram316_left : Option (Grid 11) := box36653_13_gram316_leftRows.map Grid.ofRows
private theorem box36653_13_gram316_left_eq : splitChild? row36653Orientation.signs box36653_13_gram316_run16 0 0 0 8 (64079977208826) false = box36653_13_gram316_left := by decide +kernel

private def box36653_13_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram316_run16 0 0 0 8 (64079977208826) true).map Grid.toRows)
private def box36653_13_gram316_right : Option (Grid 11) := box36653_13_gram316_rightRows.map Grid.ofRows
private theorem box36653_13_gram316_right_eq : splitChild? row36653Orientation.signs box36653_13_gram316_run16 0 0 0 8 (64079977208826) true = box36653_13_gram316_right := by decide +kernel

private def box36653_13_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram316_left.bind (run row36653Orientation.signs 8 0x8261618061206184816260526531643143856184645354805380438031808250815065206120))).map Grid.toRows)
private def box36653_13_gram317_run0 : Option (Grid 11) := box36653_13_gram317_run0Rows.map Grid.ofRows
private theorem box36653_13_gram317_run0_eq : (box36653_13_gram316_left.bind (run row36653Orientation.signs 8 0x8261618061206184816260526531643143856184645354805380438031808250815065206120)) = box36653_13_gram317_run0 := by decide +kernel

private def box36653_13_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram317_run0.bind (run row36653Orientation.signs 8 0x82616180612061848162605265316431438561846453))).map Grid.toRows)
private def box36653_13_gram317_run8 : Option (Grid 11) := box36653_13_gram317_run8Rows.map Grid.ofRows
private theorem box36653_13_gram317_run8_eq : (box36653_13_gram317_run0.bind (run row36653Orientation.signs 8 0x82616180612061848162605265316431438561846453)) = box36653_13_gram317_run8 := by decide +kernel

private def box36653_13_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram317_run8.bind (run row36653Orientation.signs 3 0x826161806120))).map Grid.toRows)
private def box36653_13_gram317_run16 : Option (Grid 11) := box36653_13_gram317_run16Rows.map Grid.ofRows
private theorem box36653_13_gram317_run16_eq : (box36653_13_gram317_run8.bind (run row36653Orientation.signs 3 0x826161806120)) = box36653_13_gram317_run16 := by decide +kernel

private theorem box36653_13_gram317_run : box36653_13_gram316_left.bind (run row36653Orientation.signs 19 0x8261618061206184816260526531643143856184645354805380438031808250815065206120) = box36653_13_gram317_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x8261618061206184816260526531643143856184645354805380438031808250815065206120 box36653_13_gram317_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x82616180612061848162605265316431438561846453 box36653_13_gram317_run8_eq (box36653_13_gram317_run16_eq))

def box36653_13_gram317 : Tree 11 := .close 19 0x8261618061206184816260526531643143856184645354805380438031808250815065206120
private theorem box36653_13_gram317_checked : box36653_13_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram316_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram317_run (by decide +kernel)

private def box36653_13_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram316_right.bind (run row36653Orientation.signs 8 0x5420541042104286408660524051643154804380652061204085618460526580318082508150))).map Grid.toRows)
private def box36653_13_gram318_run0 : Option (Grid 11) := box36653_13_gram318_run0Rows.map Grid.ofRows
private theorem box36653_13_gram318_run0_eq : (box36653_13_gram316_right.bind (run row36653Orientation.signs 8 0x5420541042104286408660524051643154804380652061204085618460526580318082508150)) = box36653_13_gram318_run0 := by decide +kernel

private def box36653_13_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram318_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086605240516431548043806520))).map Grid.toRows)
private def box36653_13_gram318_run8 : Option (Grid 11) := box36653_13_gram318_run8Rows.map Grid.ofRows
private theorem box36653_13_gram318_run8_eq : (box36653_13_gram318_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086605240516431548043806520)) = box36653_13_gram318_run8 := by decide +kernel

private def box36653_13_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram318_run8.bind (run row36653Orientation.signs 3 0x542054104210))).map Grid.toRows)
private def box36653_13_gram318_run16 : Option (Grid 11) := box36653_13_gram318_run16Rows.map Grid.ofRows
private theorem box36653_13_gram318_run16_eq : (box36653_13_gram318_run8.bind (run row36653Orientation.signs 3 0x542054104210)) = box36653_13_gram318_run16 := by decide +kernel

private theorem box36653_13_gram318_run : box36653_13_gram316_right.bind (run row36653Orientation.signs 19 0x5420541042104286408660524051643154804380652061204085618460526580318082508150) = box36653_13_gram318_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x5420541042104286408660524051643154804380652061204085618460526580318082508150 box36653_13_gram318_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x54205410421042864086605240516431548043806520 box36653_13_gram318_run8_eq (box36653_13_gram318_run16_eq))

def box36653_13_gram318 : Tree 11 := .close 19 0x5420541042104286408660524051643154804380652061204085618460526580318082508150
private theorem box36653_13_gram318_checked : box36653_13_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram316_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram318_run (by decide +kernel)

def box36653_13_gram316 : Tree 11 := .split 21 0x605240515480652053106052405154806520312060524051548032606520605240516580548031808150 0 8 (64079977208826) box36653_13_gram317 box36653_13_gram318
private theorem box36653_13_gram316_checked : box36653_13_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram315_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram316_run box36653_13_gram316_left_eq box36653_13_gram316_right_eq box36653_13_gram317_checked box36653_13_gram318_checked

private def box36653_13_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram315_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_13_gram319_run0 : Option (Grid 11) := box36653_13_gram319_run0Rows.map Grid.ofRows
private theorem box36653_13_gram319_run0_eq : (box36653_13_gram315_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_13_gram319_run0 := by decide +kernel

private theorem box36653_13_gram319_run : box36653_13_gram315_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_13_gram319_run0 :=
  box36653_13_gram319_run0_eq

private def box36653_13_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram319_run0 0 0 0 8 (64079977208826) false).map Grid.toRows)
private def box36653_13_gram319_left : Option (Grid 11) := box36653_13_gram319_leftRows.map Grid.ofRows
private theorem box36653_13_gram319_left_eq : splitChild? row36653Orientation.signs box36653_13_gram319_run0 0 0 0 8 (64079977208826) false = box36653_13_gram319_left := by decide +kernel

private def box36653_13_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram319_run0 0 0 0 8 (64079977208826) true).map Grid.toRows)
private def box36653_13_gram319_right : Option (Grid 11) := box36653_13_gram319_rightRows.map Grid.ofRows
private theorem box36653_13_gram319_right_eq : splitChild? row36653Orientation.signs box36653_13_gram319_run0 0 0 0 8 (64079977208826) true = box36653_13_gram319_right := by decide +kernel

private def box36653_13_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram319_left.bind (run row36653Orientation.signs 8 0x10633162615260523261653161846453615365825480538043803280318082508150))).map Grid.toRows)
private def box36653_13_gram320_run0 : Option (Grid 11) := box36653_13_gram320_run0Rows.map Grid.ofRows
private theorem box36653_13_gram320_run0_eq : (box36653_13_gram319_left.bind (run row36653Orientation.signs 8 0x10633162615260523261653161846453615365825480538043803280318082508150)) = box36653_13_gram320_run0 := by decide +kernel

private def box36653_13_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram320_run0.bind (run row36653Orientation.signs 8 0x106331626152605232616531618464536153))).map Grid.toRows)
private def box36653_13_gram320_run8 : Option (Grid 11) := box36653_13_gram320_run8Rows.map Grid.ofRows
private theorem box36653_13_gram320_run8_eq : (box36653_13_gram320_run0.bind (run row36653Orientation.signs 8 0x106331626152605232616531618464536153)) = box36653_13_gram320_run8 := by decide +kernel

private def box36653_13_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram320_run8.bind (run row36653Orientation.signs 1 0x1063))).map Grid.toRows)
private def box36653_13_gram320_run16 : Option (Grid 11) := box36653_13_gram320_run16Rows.map Grid.ofRows
private theorem box36653_13_gram320_run16_eq : (box36653_13_gram320_run8.bind (run row36653Orientation.signs 1 0x1063)) = box36653_13_gram320_run16 := by decide +kernel

private theorem box36653_13_gram320_run : box36653_13_gram319_left.bind (run row36653Orientation.signs 17 0x10633162615260523261653161846453615365825480538043803280318082508150) = box36653_13_gram320_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x10633162615260523261653161846453615365825480538043803280318082508150 box36653_13_gram320_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x106331626152605232616531618464536153 box36653_13_gram320_run8_eq (box36653_13_gram320_run16_eq))

def box36653_13_gram320 : Tree 11 := .close 17 0x10633162615260523261653161846453615365825480538043803280318082508150
private theorem box36653_13_gram320_checked : box36653_13_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram319_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram320_run (by decide +kernel)

private def box36653_13_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram319_right.bind (run row36653Orientation.signs 8 0x50626081612065106184605265316431618464536582548053804380318082508150))).map Grid.toRows)
private def box36653_13_gram321_run0 : Option (Grid 11) := box36653_13_gram321_run0Rows.map Grid.ofRows
private theorem box36653_13_gram321_run0_eq : (box36653_13_gram319_right.bind (run row36653Orientation.signs 8 0x50626081612065106184605265316431618464536582548053804380318082508150)) = box36653_13_gram321_run0 := by decide +kernel

private def box36653_13_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram321_run0.bind (run row36653Orientation.signs 8 0x506260816120651061846052653164316184))).map Grid.toRows)
private def box36653_13_gram321_run8 : Option (Grid 11) := box36653_13_gram321_run8Rows.map Grid.ofRows
private theorem box36653_13_gram321_run8_eq : (box36653_13_gram321_run0.bind (run row36653Orientation.signs 8 0x506260816120651061846052653164316184)) = box36653_13_gram321_run8 := by decide +kernel

private def box36653_13_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram321_run8.bind (run row36653Orientation.signs 1 0x5062))).map Grid.toRows)
private def box36653_13_gram321_run16 : Option (Grid 11) := box36653_13_gram321_run16Rows.map Grid.ofRows
private theorem box36653_13_gram321_run16_eq : (box36653_13_gram321_run8.bind (run row36653Orientation.signs 1 0x5062)) = box36653_13_gram321_run16 := by decide +kernel

private theorem box36653_13_gram321_run : box36653_13_gram319_right.bind (run row36653Orientation.signs 17 0x50626081612065106184605265316431618464536582548053804380318082508150) = box36653_13_gram321_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x50626081612065106184605265316431618464536582548053804380318082508150 box36653_13_gram321_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x506260816120651061846052653164316184 box36653_13_gram321_run8_eq (box36653_13_gram321_run16_eq))

def box36653_13_gram321 : Tree 11 := .close 17 0x50626081612065106184605265316431618464536582548053804380318082508150
private theorem box36653_13_gram321_checked : box36653_13_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram319_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram321_run (by decide +kernel)

def box36653_13_gram319 : Tree 11 := .split 3 0x531031808150 0 8 (64079977208826) box36653_13_gram320 box36653_13_gram321
private theorem box36653_13_gram319_checked : box36653_13_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram315_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram319_run box36653_13_gram319_left_eq box36653_13_gram319_right_eq box36653_13_gram320_checked box36653_13_gram321_checked

def box36653_13_gram315 : Tree 11 := .split 9 0x612060324051548032104051318081502150 5 8 (-113591201807177) box36653_13_gram316 box36653_13_gram319
private theorem box36653_13_gram315_checked : box36653_13_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram307_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram315_run box36653_13_gram315_left_eq box36653_13_gram315_right_eq box36653_13_gram316_checked box36653_13_gram319_checked

def box36653_13_gram307 : Tree 11 := .split 0 0x0 0 5 (187858038704699) box36653_13_gram308 box36653_13_gram315
private theorem box36653_13_gram307_checked : box36653_13_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram301_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram307_run box36653_13_gram307_left_eq box36653_13_gram307_right_eq box36653_13_gram308_checked box36653_13_gram315_checked

def box36653_13_gram301 : Tree 11 := .split 0 0x0 5 8 (-125969007956764) box36653_13_gram302 box36653_13_gram307
private theorem box36653_13_gram301_checked : box36653_13_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram300_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram301_run box36653_13_gram301_left_eq box36653_13_gram301_right_eq box36653_13_gram302_checked box36653_13_gram307_checked

private def box36653_13_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram300_right.bind (run row36653Orientation.signs 4 0x4085605240516580))).map Grid.toRows)
private def box36653_13_gram322_run0 : Option (Grid 11) := box36653_13_gram322_run0Rows.map Grid.ofRows
private theorem box36653_13_gram322_run0_eq : (box36653_13_gram300_right.bind (run row36653Orientation.signs 4 0x4085605240516580)) = box36653_13_gram322_run0 := by decide +kernel

private theorem box36653_13_gram322_run : box36653_13_gram300_right.bind (run row36653Orientation.signs 4 0x4085605240516580) = box36653_13_gram322_run0 :=
  box36653_13_gram322_run0_eq

private def box36653_13_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram322_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram322_left : Option (Grid 11) := box36653_13_gram322_leftRows.map Grid.ofRows
private theorem box36653_13_gram322_left_eq : splitChild? row36653Orientation.signs box36653_13_gram322_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram322_left := by decide +kernel

private def box36653_13_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram322_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram322_right : Option (Grid 11) := box36653_13_gram322_rightRows.map Grid.ofRows
private theorem box36653_13_gram322_right_eq : splitChild? row36653Orientation.signs box36653_13_gram322_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram322_right := by decide +kernel

private def box36653_13_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram322_left.bind (run row36653Orientation.signs 8 0x504140866052643143806520612064a8a685408561846052405165805480318081506520))).map Grid.toRows)
private def box36653_13_gram323_run0 : Option (Grid 11) := box36653_13_gram323_run0Rows.map Grid.ofRows
private theorem box36653_13_gram323_run0_eq : (box36653_13_gram322_left.bind (run row36653Orientation.signs 8 0x504140866052643143806520612064a8a685408561846052405165805480318081506520)) = box36653_13_gram323_run0 := by decide +kernel

private def box36653_13_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram323_run0.bind (run row36653Orientation.signs 8 0x504140866052643143806520612064a8a6854085))).map Grid.toRows)
private def box36653_13_gram323_run8 : Option (Grid 11) := box36653_13_gram323_run8Rows.map Grid.ofRows
private theorem box36653_13_gram323_run8_eq : (box36653_13_gram323_run0.bind (run row36653Orientation.signs 8 0x504140866052643143806520612064a8a6854085)) = box36653_13_gram323_run8 := by decide +kernel

private def box36653_13_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram323_run8.bind (run row36653Orientation.signs 2 0x50414086))).map Grid.toRows)
private def box36653_13_gram323_run16 : Option (Grid 11) := box36653_13_gram323_run16Rows.map Grid.ofRows
private theorem box36653_13_gram323_run16_eq : (box36653_13_gram323_run8.bind (run row36653Orientation.signs 2 0x50414086)) = box36653_13_gram323_run16 := by decide +kernel

private theorem box36653_13_gram323_run : box36653_13_gram322_left.bind (run row36653Orientation.signs 18 0x504140866052643143806520612064a8a685408561846052405165805480318081506520) = box36653_13_gram323_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x504140866052643143806520612064a8a685408561846052405165805480318081506520 box36653_13_gram323_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x504140866052643143806520612064a8a6854085 box36653_13_gram323_run8_eq (box36653_13_gram323_run16_eq))

def box36653_13_gram323 : Tree 11 := .close 18 0x504140866052643143806520612064a8a685408561846052405165805480318081506520
private theorem box36653_13_gram323_checked : box36653_13_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram322_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram323_run (by decide +kernel)

private theorem box36653_13_gram324_run : box36653_13_gram322_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram322_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram322_right

private def box36653_13_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram322_right 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram324_left : Option (Grid 11) := box36653_13_gram324_leftRows.map Grid.ofRows
private theorem box36653_13_gram324_left_eq : splitChild? row36653Orientation.signs box36653_13_gram322_right 0 0 0 5 (187858038704699) false = box36653_13_gram324_left := by decide +kernel

private def box36653_13_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram322_right 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram324_right : Option (Grid 11) := box36653_13_gram324_rightRows.map Grid.ofRows
private theorem box36653_13_gram324_right_eq : splitChild? row36653Orientation.signs box36653_13_gram322_right 0 0 0 5 (187858038704699) true = box36653_13_gram324_right := by decide +kernel

private def box36653_13_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram324_left.bind (run row36653Orientation.signs 8 0x6120605240515480652053206052405154803260652032106052425140515480318081502150))).map Grid.toRows)
private def box36653_13_gram325_run0 : Option (Grid 11) := box36653_13_gram325_run0Rows.map Grid.ofRows
private theorem box36653_13_gram325_run0_eq : (box36653_13_gram324_left.bind (run row36653Orientation.signs 8 0x6120605240515480652053206052405154803260652032106052425140515480318081502150)) = box36653_13_gram325_run0 := by decide +kernel

private def box36653_13_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram325_run0.bind (run row36653Orientation.signs 8 0x61206052405154806520532060524051548032606520))).map Grid.toRows)
private def box36653_13_gram325_run8 : Option (Grid 11) := box36653_13_gram325_run8Rows.map Grid.ofRows
private theorem box36653_13_gram325_run8_eq : (box36653_13_gram325_run0.bind (run row36653Orientation.signs 8 0x61206052405154806520532060524051548032606520)) = box36653_13_gram325_run8 := by decide +kernel

private def box36653_13_gram325_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram325_run8.bind (run row36653Orientation.signs 3 0x612060524051))).map Grid.toRows)
private def box36653_13_gram325_run16 : Option (Grid 11) := box36653_13_gram325_run16Rows.map Grid.ofRows
private theorem box36653_13_gram325_run16_eq : (box36653_13_gram325_run8.bind (run row36653Orientation.signs 3 0x612060524051)) = box36653_13_gram325_run16 := by decide +kernel

private theorem box36653_13_gram325_run : box36653_13_gram324_left.bind (run row36653Orientation.signs 19 0x6120605240515480652053206052405154803260652032106052425140515480318081502150) = box36653_13_gram325_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6120605240515480652053206052405154803260652032106052425140515480318081502150 box36653_13_gram325_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x61206052405154806520532060524051548032606520 box36653_13_gram325_run8_eq (box36653_13_gram325_run16_eq))

private def box36653_13_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram325_run16 0 0 0 8 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram325_left : Option (Grid 11) := box36653_13_gram325_leftRows.map Grid.ofRows
private theorem box36653_13_gram325_left_eq : splitChild? row36653Orientation.signs box36653_13_gram325_run16 0 0 0 8 (88835589508000) false = box36653_13_gram325_left := by decide +kernel

private def box36653_13_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram325_run16 0 0 0 8 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram325_right : Option (Grid 11) := box36653_13_gram325_rightRows.map Grid.ofRows
private theorem box36653_13_gram325_right_eq : splitChild? row36653Orientation.signs box36653_13_gram325_run16 0 0 0 8 (88835589508000) true = box36653_13_gram325_right := by decide +kernel

private def box36653_13_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram325_left.bind (run row36653Orientation.signs 8 0x60846052405242514051653154314321648065206120312053a84286a3546052326165316431543143215380438053204286a3846184613232614051643154804380618464534051548053804380318082508150))).map Grid.toRows)
private def box36653_13_gram326_run0 : Option (Grid 11) := box36653_13_gram326_run0Rows.map Grid.ofRows
private theorem box36653_13_gram326_run0_eq : (box36653_13_gram325_left.bind (run row36653Orientation.signs 8 0x60846052405242514051653154314321648065206120312053a84286a3546052326165316431543143215380438053204286a3846184613232614051643154804380618464534051548053804380318082508150)) = box36653_13_gram326_run0 := by decide +kernel

private def box36653_13_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram326_run0.bind (run row36653Orientation.signs 8 0x60846052405242514051653154314321648065206120312053a84286a3546052326165316431543143215380438053204286a38461846132326140516431548043806184))).map Grid.toRows)
private def box36653_13_gram326_run8 : Option (Grid 11) := box36653_13_gram326_run8Rows.map Grid.ofRows
private theorem box36653_13_gram326_run8_eq : (box36653_13_gram326_run0.bind (run row36653Orientation.signs 8 0x60846052405242514051653154314321648065206120312053a84286a3546052326165316431543143215380438053204286a38461846132326140516431548043806184)) = box36653_13_gram326_run8 := by decide +kernel

private def box36653_13_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram326_run8.bind (run row36653Orientation.signs 8 0x60846052405242514051653154314321648065206120312053a84286a3546052326165316431543143215380438053204286a384))).map Grid.toRows)
private def box36653_13_gram326_run16 : Option (Grid 11) := box36653_13_gram326_run16Rows.map Grid.ofRows
private theorem box36653_13_gram326_run16_eq : (box36653_13_gram326_run8.bind (run row36653Orientation.signs 8 0x60846052405242514051653154314321648065206120312053a84286a3546052326165316431543143215380438053204286a384)) = box36653_13_gram326_run16 := by decide +kernel

private def box36653_13_gram326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram326_run16.bind (run row36653Orientation.signs 8 0x60846052405242514051653154314321648065206120312053a84286a354605232616531))).map Grid.toRows)
private def box36653_13_gram326_run24 : Option (Grid 11) := box36653_13_gram326_run24Rows.map Grid.ofRows
private theorem box36653_13_gram326_run24_eq : (box36653_13_gram326_run16.bind (run row36653Orientation.signs 8 0x60846052405242514051653154314321648065206120312053a84286a354605232616531)) = box36653_13_gram326_run24 := by decide +kernel

private def box36653_13_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram326_run24.bind (run row36653Orientation.signs 8 0x6084605240524251405165315431432164806520))).map Grid.toRows)
private def box36653_13_gram326_run32 : Option (Grid 11) := box36653_13_gram326_run32Rows.map Grid.ofRows
private theorem box36653_13_gram326_run32_eq : (box36653_13_gram326_run24.bind (run row36653Orientation.signs 8 0x6084605240524251405165315431432164806520)) = box36653_13_gram326_run32 := by decide +kernel

private def box36653_13_gram326_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram326_run32.bind (run row36653Orientation.signs 2 0x60846052))).map Grid.toRows)
private def box36653_13_gram326_run40 : Option (Grid 11) := box36653_13_gram326_run40Rows.map Grid.ofRows
private theorem box36653_13_gram326_run40_eq : (box36653_13_gram326_run32.bind (run row36653Orientation.signs 2 0x60846052)) = box36653_13_gram326_run40 := by decide +kernel

private theorem box36653_13_gram326_run : box36653_13_gram325_left.bind (run row36653Orientation.signs 42 0x60846052405242514051653154314321648065206120312053a84286a3546052326165316431543143215380438053204286a3846184613232614051643154804380618464534051548053804380318082508150) = box36653_13_gram326_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x60846052405242514051653154314321648065206120312053a84286a3546052326165316431543143215380438053204286a3846184613232614051643154804380618464534051548053804380318082508150 box36653_13_gram326_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x60846052405242514051653154314321648065206120312053a84286a3546052326165316431543143215380438053204286a38461846132326140516431548043806184 box36653_13_gram326_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x60846052405242514051653154314321648065206120312053a84286a3546052326165316431543143215380438053204286a384 box36653_13_gram326_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x60846052405242514051653154314321648065206120312053a84286a354605232616531 box36653_13_gram326_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x6084605240524251405165315431432164806520 box36653_13_gram326_run32_eq (box36653_13_gram326_run40_eq)))))

def box36653_13_gram326 : Tree 11 := .close 42 0x60846052405242514051653154314321648065206120312053a84286a3546052326165316431543143215380438053204286a3846184613232614051643154804380618464534051548053804380318082508150
private theorem box36653_13_gram326_checked : box36653_13_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram325_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram326_run (by decide +kernel)

private def box36653_13_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram325_right.bind (run row36653Orientation.signs 8 0x504140864063645360525480438065205320321065a8a6436052405165805480538043803180))).map Grid.toRows)
private def box36653_13_gram327_run0 : Option (Grid 11) := box36653_13_gram327_run0Rows.map Grid.ofRows
private theorem box36653_13_gram327_run0_eq : (box36653_13_gram325_right.bind (run row36653Orientation.signs 8 0x504140864063645360525480438065205320321065a8a6436052405165805480538043803180)) = box36653_13_gram327_run0 := by decide +kernel

private def box36653_13_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram327_run0.bind (run row36653Orientation.signs 8 0x504140864063645360525480438065205320321065a8))).map Grid.toRows)
private def box36653_13_gram327_run8 : Option (Grid 11) := box36653_13_gram327_run8Rows.map Grid.ofRows
private theorem box36653_13_gram327_run8_eq : (box36653_13_gram327_run0.bind (run row36653Orientation.signs 8 0x504140864063645360525480438065205320321065a8)) = box36653_13_gram327_run8 := by decide +kernel

private def box36653_13_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram327_run8.bind (run row36653Orientation.signs 3 0x504140864063))).map Grid.toRows)
private def box36653_13_gram327_run16 : Option (Grid 11) := box36653_13_gram327_run16Rows.map Grid.ofRows
private theorem box36653_13_gram327_run16_eq : (box36653_13_gram327_run8.bind (run row36653Orientation.signs 3 0x504140864063)) = box36653_13_gram327_run16 := by decide +kernel

private theorem box36653_13_gram327_run : box36653_13_gram325_right.bind (run row36653Orientation.signs 19 0x504140864063645360525480438065205320321065a8a6436052405165805480538043803180) = box36653_13_gram327_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x504140864063645360525480438065205320321065a8a6436052405165805480538043803180 box36653_13_gram327_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x504140864063645360525480438065205320321065a8 box36653_13_gram327_run8_eq (box36653_13_gram327_run16_eq))

def box36653_13_gram327 : Tree 11 := .close 19 0x504140864063645360525480438065205320321065a8a6436052405165805480538043803180
private theorem box36653_13_gram327_checked : box36653_13_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram325_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram327_run (by decide +kernel)

def box36653_13_gram325 : Tree 11 := .split 19 0x6120605240515480652053206052405154803260652032106052425140515480318081502150 0 8 (88835589508000) box36653_13_gram326 box36653_13_gram327
private theorem box36653_13_gram325_checked : box36653_13_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram324_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram325_run box36653_13_gram325_left_eq box36653_13_gram325_right_eq box36653_13_gram326_checked box36653_13_gram327_checked

private def box36653_13_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram324_right.bind (run row36653Orientation.signs 8 0xa68564536052548043806520312053a8a3546052405154804051548043806520532032104085618460524051658054803180815021506520))).map Grid.toRows)
private def box36653_13_gram328_run0 : Option (Grid 11) := box36653_13_gram328_run0Rows.map Grid.ofRows
private theorem box36653_13_gram328_run0_eq : (box36653_13_gram324_right.bind (run row36653Orientation.signs 8 0xa68564536052548043806520312053a8a3546052405154804051548043806520532032104085618460524051658054803180815021506520)) = box36653_13_gram328_run0 := by decide +kernel

private def box36653_13_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram328_run0.bind (run row36653Orientation.signs 8 0xa68564536052548043806520312053a8a35460524051548040515480438065205320321040856184))).map Grid.toRows)
private def box36653_13_gram328_run8 : Option (Grid 11) := box36653_13_gram328_run8Rows.map Grid.ofRows
private theorem box36653_13_gram328_run8_eq : (box36653_13_gram328_run0.bind (run row36653Orientation.signs 8 0xa68564536052548043806520312053a8a35460524051548040515480438065205320321040856184)) = box36653_13_gram328_run8 := by decide +kernel

private def box36653_13_gram328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram328_run8.bind (run row36653Orientation.signs 8 0xa68564536052548043806520312053a8a354605240515480))).map Grid.toRows)
private def box36653_13_gram328_run16 : Option (Grid 11) := box36653_13_gram328_run16Rows.map Grid.ofRows
private theorem box36653_13_gram328_run16_eq : (box36653_13_gram328_run8.bind (run row36653Orientation.signs 8 0xa68564536052548043806520312053a8a354605240515480)) = box36653_13_gram328_run16 := by decide +kernel

private def box36653_13_gram328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram328_run16.bind (run row36653Orientation.signs 4 0xa685645360525480))).map Grid.toRows)
private def box36653_13_gram328_run24 : Option (Grid 11) := box36653_13_gram328_run24Rows.map Grid.ofRows
private theorem box36653_13_gram328_run24_eq : (box36653_13_gram328_run16.bind (run row36653Orientation.signs 4 0xa685645360525480)) = box36653_13_gram328_run24 := by decide +kernel

private theorem box36653_13_gram328_run : box36653_13_gram324_right.bind (run row36653Orientation.signs 28 0xa68564536052548043806520312053a8a3546052405154804051548043806520532032104085618460524051658054803180815021506520) = box36653_13_gram328_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0xa68564536052548043806520312053a8a3546052405154804051548043806520532032104085618460524051658054803180815021506520 box36653_13_gram328_run0_eq (run_from_eq row36653Orientation.signs 8 12 0xa68564536052548043806520312053a8a35460524051548040515480438065205320321040856184 box36653_13_gram328_run8_eq (run_from_eq row36653Orientation.signs 8 4 0xa68564536052548043806520312053a8a354605240515480 box36653_13_gram328_run16_eq (box36653_13_gram328_run24_eq)))

private def box36653_13_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram328_run24 0 0 0 8 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram328_left : Option (Grid 11) := box36653_13_gram328_leftRows.map Grid.ofRows
private theorem box36653_13_gram328_left_eq : splitChild? row36653Orientation.signs box36653_13_gram328_run24 0 0 0 8 (88835589508000) false = box36653_13_gram328_left := by decide +kernel

private def box36653_13_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram328_run24 0 0 0 8 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram328_right : Option (Grid 11) := box36653_13_gram328_rightRows.map Grid.ofRows
private theorem box36653_13_gram328_right_eq : splitChild? row36653Orientation.signs box36653_13_gram328_run24 0 0 0 8 (88835589508000) true = box36653_13_gram328_right := by decide +kernel

private def box36653_13_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram328_left.bind (run row36653Orientation.signs 8 0x65316321318053603260615081406520651040866084614360524051648054804380318081506520))).map Grid.toRows)
private def box36653_13_gram329_run0 : Option (Grid 11) := box36653_13_gram329_run0Rows.map Grid.ofRows
private theorem box36653_13_gram329_run0_eq : (box36653_13_gram328_left.bind (run row36653Orientation.signs 8 0x65316321318053603260615081406520651040866084614360524051648054804380318081506520)) = box36653_13_gram329_run0 := by decide +kernel

private def box36653_13_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram329_run0.bind (run row36653Orientation.signs 8 0x653163213180536032606150814065206510408660846143))).map Grid.toRows)
private def box36653_13_gram329_run8 : Option (Grid 11) := box36653_13_gram329_run8Rows.map Grid.ofRows
private theorem box36653_13_gram329_run8_eq : (box36653_13_gram329_run0.bind (run row36653Orientation.signs 8 0x653163213180536032606150814065206510408660846143)) = box36653_13_gram329_run8 := by decide +kernel

private def box36653_13_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram329_run8.bind (run row36653Orientation.signs 4 0x6531632131805360))).map Grid.toRows)
private def box36653_13_gram329_run16 : Option (Grid 11) := box36653_13_gram329_run16Rows.map Grid.ofRows
private theorem box36653_13_gram329_run16_eq : (box36653_13_gram329_run8.bind (run row36653Orientation.signs 4 0x6531632131805360)) = box36653_13_gram329_run16 := by decide +kernel

private theorem box36653_13_gram329_run : box36653_13_gram328_left.bind (run row36653Orientation.signs 20 0x65316321318053603260615081406520651040866084614360524051648054804380318081506520) = box36653_13_gram329_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x65316321318053603260615081406520651040866084614360524051648054804380318081506520 box36653_13_gram329_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x653163213180536032606150814065206510408660846143 box36653_13_gram329_run8_eq (box36653_13_gram329_run16_eq))

def box36653_13_gram329 : Tree 11 := .close 20 0x65316321318053603260615081406520651040866084614360524051648054804380318081506520
private theorem box36653_13_gram329_checked : box36653_13_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram328_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram329_run (by decide +kernel)

private def box36653_13_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram328_right.bind (run row36653Orientation.signs 8 0x408660a4a054a08360524051543165804380318081506520))).map Grid.toRows)
private def box36653_13_gram330_run0 : Option (Grid 11) := box36653_13_gram330_run0Rows.map Grid.ofRows
private theorem box36653_13_gram330_run0_eq : (box36653_13_gram328_right.bind (run row36653Orientation.signs 8 0x408660a4a054a08360524051543165804380318081506520)) = box36653_13_gram330_run0 := by decide +kernel

private def box36653_13_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram330_run0.bind (run row36653Orientation.signs 4 0x408660a4a054a083))).map Grid.toRows)
private def box36653_13_gram330_run8 : Option (Grid 11) := box36653_13_gram330_run8Rows.map Grid.ofRows
private theorem box36653_13_gram330_run8_eq : (box36653_13_gram330_run0.bind (run row36653Orientation.signs 4 0x408660a4a054a083)) = box36653_13_gram330_run8 := by decide +kernel

private theorem box36653_13_gram330_run : box36653_13_gram328_right.bind (run row36653Orientation.signs 12 0x408660a4a054a08360524051543165804380318081506520) = box36653_13_gram330_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x408660a4a054a08360524051543165804380318081506520 box36653_13_gram330_run0_eq (box36653_13_gram330_run8_eq)

def box36653_13_gram330 : Tree 11 := .close 12 0x408660a4a054a08360524051543165804380318081506520
private theorem box36653_13_gram330_checked : box36653_13_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram328_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram330_run (by decide +kernel)

def box36653_13_gram328 : Tree 11 := .split 28 0xa68564536052548043806520312053a8a3546052405154804051548043806520532032104085618460524051658054803180815021506520 0 8 (88835589508000) box36653_13_gram329 box36653_13_gram330
private theorem box36653_13_gram328_checked : box36653_13_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram324_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram328_run box36653_13_gram328_left_eq box36653_13_gram328_right_eq box36653_13_gram329_checked box36653_13_gram330_checked

def box36653_13_gram324 : Tree 11 := .split 0 0x0 0 5 (187858038704699) box36653_13_gram325 box36653_13_gram328
private theorem box36653_13_gram324_checked : box36653_13_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram322_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram324_run box36653_13_gram324_left_eq box36653_13_gram324_right_eq box36653_13_gram325_checked box36653_13_gram328_checked

def box36653_13_gram322 : Tree 11 := .split 4 0x4085605240516580 5 8 (-125969007956764) box36653_13_gram323 box36653_13_gram324
private theorem box36653_13_gram322_checked : box36653_13_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram300_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram322_run box36653_13_gram322_left_eq box36653_13_gram322_right_eq box36653_13_gram323_checked box36653_13_gram324_checked

def box36653_13_gram300 : Tree 11 := .split 1 0x2150 0 8 (76457783358413) box36653_13_gram301 box36653_13_gram322
theorem box36653_13_gram300_checked : box36653_13_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram272_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram300_run box36653_13_gram300_left_eq box36653_13_gram300_right_eq box36653_13_gram301_checked box36653_13_gram322_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box10.Bounds

/-! # Gram checks for row 21980 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21980_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram1_left.bind (run row21980Orientation.signs 20 0x63723210b1a573852153b352a1527032b251543153214321321021535321b1a52153a152a1423251))).map Grid.toRows)
private def box21980_10_gram2_run0 : Option (Grid 12) := box21980_10_gram2_run0Rows.map Grid.ofRows
private theorem box21980_10_gram2_run0_eq : (box21980_10_gram1_left.bind (run row21980Orientation.signs 20 0x63723210b1a573852153b352a1527032b251543153214321321021535321b1a52153a152a1423251)) = box21980_10_gram2_run0 := by decide +kernel

private theorem box21980_10_gram2_run : box21980_10_gram1_left.bind (run row21980Orientation.signs 20 0x63723210b1a573852153b352a1527032b251543153214321321021535321b1a52153a152a1423251) = box21980_10_gram2_run0 :=
  box21980_10_gram2_run0_eq

private def box21980_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram2_run0 0 0 1 6 (-129190480984985) false).map Grid.toRows)
private def box21980_10_gram2_left : Option (Grid 12) := box21980_10_gram2_leftRows.map Grid.ofRows
private theorem box21980_10_gram2_left_eq : splitChild? row21980Orientation.signs box21980_10_gram2_run0 0 0 1 6 (-129190480984985) false = box21980_10_gram2_left := by decide +kernel

private def box21980_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram2_run0 0 0 1 6 (-129190480984985) true).map Grid.toRows)
private def box21980_10_gram2_right : Option (Grid 12) := box21980_10_gram2_rightRows.map Grid.ofRows
private theorem box21980_10_gram2_right_eq : splitChild? row21980Orientation.signs box21980_10_gram2_run0 0 0 1 6 (-129190480984985) true = box21980_10_gram2_right := by decide +kernel

private def box21980_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram2_left.bind (run row21980Orientation.signs 32 0x65b3b69353626351653165b963b9b396b365b6939563b352b251b641653163b9b396b1a5a165b693b352b251b641653163b9b396b1a5a165b69365816351b641))).map Grid.toRows)
private def box21980_10_gram3_run0 : Option (Grid 12) := box21980_10_gram3_run0Rows.map Grid.ofRows
private theorem box21980_10_gram3_run0_eq : (box21980_10_gram2_left.bind (run row21980Orientation.signs 32 0x65b3b69353626351653165b963b9b396b365b6939563b352b251b641653163b9b396b1a5a165b693b352b251b641653163b9b396b1a5a165b69365816351b641)) = box21980_10_gram3_run0 := by decide +kernel

private theorem box21980_10_gram3_run : box21980_10_gram2_left.bind (run row21980Orientation.signs 32 0x65b3b69353626351653165b963b9b396b365b6939563b352b251b641653163b9b396b1a5a165b693b352b251b641653163b9b396b1a5a165b69365816351b641) = box21980_10_gram3_run0 :=
  box21980_10_gram3_run0_eq

def box21980_10_gram3 : Tree 12 := .close 32 0x65b3b69353626351653165b963b9b396b365b6939563b352b251b641653163b9b396b1a5a165b693b352b251b641653163b9b396b1a5a165b69365816351b641
private theorem box21980_10_gram3_checked : box21980_10_gram3.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram3_run (by decide +kernel)

private theorem box21980_10_gram4_run : box21980_10_gram2_right.bind (run row21980Orientation.signs 0 0x0) = box21980_10_gram2_right :=
  run_from_zero row21980Orientation.signs 0 box21980_10_gram2_right

private def box21980_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram2_right 0 0 1 6 (-112272449504542) false).map Grid.toRows)
private def box21980_10_gram4_left : Option (Grid 12) := box21980_10_gram4_leftRows.map Grid.ofRows
private theorem box21980_10_gram4_left_eq : splitChild? row21980Orientation.signs box21980_10_gram2_right 0 0 1 6 (-112272449504542) false = box21980_10_gram4_left := by decide +kernel

private def box21980_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram2_right 0 0 1 6 (-112272449504542) true).map Grid.toRows)
private def box21980_10_gram4_right : Option (Grid 12) := box21980_10_gram4_rightRows.map Grid.ofRows
private theorem box21980_10_gram4_right_eq : splitChild? row21980Orientation.signs box21980_10_gram2_right 0 0 1 6 (-112272449504542) true = box21980_10_gram4_right := by decide +kernel

private def box21980_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram4_left.bind (run row21980Orientation.signs 1 0x6351))).map Grid.toRows)
private def box21980_10_gram5_run0 : Option (Grid 12) := box21980_10_gram5_run0Rows.map Grid.ofRows
private theorem box21980_10_gram5_run0_eq : (box21980_10_gram4_left.bind (run row21980Orientation.signs 1 0x6351)) = box21980_10_gram5_run0 := by decide +kernel

private theorem box21980_10_gram5_run : box21980_10_gram4_left.bind (run row21980Orientation.signs 1 0x6351) = box21980_10_gram5_run0 :=
  box21980_10_gram5_run0_eq

private def box21980_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram5_run0 0 0 1 2 (71632725078809) false).map Grid.toRows)
private def box21980_10_gram5_left : Option (Grid 12) := box21980_10_gram5_leftRows.map Grid.ofRows
private theorem box21980_10_gram5_left_eq : splitChild? row21980Orientation.signs box21980_10_gram5_run0 0 0 1 2 (71632725078809) false = box21980_10_gram5_left := by decide +kernel

private def box21980_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram5_run0 0 0 1 2 (71632725078809) true).map Grid.toRows)
private def box21980_10_gram5_right : Option (Grid 12) := box21980_10_gram5_rightRows.map Grid.ofRows
private theorem box21980_10_gram5_right_eq : splitChild? row21980Orientation.signs box21980_10_gram5_run0 0 0 1 2 (71632725078809) true = box21980_10_gram5_right := by decide +kernel

private def box21980_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram5_left.bind (run row21980Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21980_10_gram6_run0 : Option (Grid 12) := box21980_10_gram6_run0Rows.map Grid.ofRows
private theorem box21980_10_gram6_run0_eq : (box21980_10_gram5_left.bind (run row21980Orientation.signs 2 0x10323251)) = box21980_10_gram6_run0 := by decide +kernel

private theorem box21980_10_gram6_run : box21980_10_gram5_left.bind (run row21980Orientation.signs 2 0x10323251) = box21980_10_gram6_run0 :=
  box21980_10_gram6_run0_eq

def box21980_10_gram6 : Tree 12 := .close 2 0x10323251
private theorem box21980_10_gram6_checked : box21980_10_gram6.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram6_run (by decide +kernel)

private def box21980_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram5_right.bind (run row21980Orientation.signs 11 0x63b9b762b352b052b251b641b1a5a152532150213210))).map Grid.toRows)
private def box21980_10_gram7_run0 : Option (Grid 12) := box21980_10_gram7_run0Rows.map Grid.ofRows
private theorem box21980_10_gram7_run0_eq : (box21980_10_gram5_right.bind (run row21980Orientation.signs 11 0x63b9b762b352b052b251b641b1a5a152532150213210)) = box21980_10_gram7_run0 := by decide +kernel

private theorem box21980_10_gram7_run : box21980_10_gram5_right.bind (run row21980Orientation.signs 11 0x63b9b762b352b052b251b641b1a5a152532150213210) = box21980_10_gram7_run0 :=
  box21980_10_gram7_run0_eq

private def box21980_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram7_run0 0 0 1 6 (-120731465244764) false).map Grid.toRows)
private def box21980_10_gram7_left : Option (Grid 12) := box21980_10_gram7_leftRows.map Grid.ofRows
private theorem box21980_10_gram7_left_eq : splitChild? row21980Orientation.signs box21980_10_gram7_run0 0 0 1 6 (-120731465244764) false = box21980_10_gram7_left := by decide +kernel

private def box21980_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram7_run0 0 0 1 6 (-120731465244764) true).map Grid.toRows)
private def box21980_10_gram7_right : Option (Grid 12) := box21980_10_gram7_rightRows.map Grid.ofRows
private theorem box21980_10_gram7_right_eq : splitChild? row21980Orientation.signs box21980_10_gram7_run0 0 0 1 6 (-120731465244764) true = box21980_10_gram7_right := by decide +kernel

private def box21980_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram7_left.bind (run row21980Orientation.signs 32 0x653165b963b9b365b6939563b3525361b641653163b9b396b296b4a5b1a5a165b69392639243b64165315431946063b9b396b4a54361b641543163b9b4a5b1a5a1655432546143616351b6416531))).map Grid.toRows)
private def box21980_10_gram8_run0 : Option (Grid 12) := box21980_10_gram8_run0Rows.map Grid.ofRows
private theorem box21980_10_gram8_run0_eq : (box21980_10_gram7_left.bind (run row21980Orientation.signs 32 0x653165b963b9b365b6939563b3525361b641653163b9b396b296b4a5b1a5a165b69392639243b64165315431946063b9b396b4a54361b641543163b9b4a5b1a5a1655432546143616351b6416531)) = box21980_10_gram8_run0 := by decide +kernel

private def box21980_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram8_run0.bind (run row21980Orientation.signs 7 0x653165b963b9b365b6939563b352))).map Grid.toRows)
private def box21980_10_gram8_run32 : Option (Grid 12) := box21980_10_gram8_run32Rows.map Grid.ofRows
private theorem box21980_10_gram8_run32_eq : (box21980_10_gram8_run0.bind (run row21980Orientation.signs 7 0x653165b963b9b365b6939563b352)) = box21980_10_gram8_run32 := by decide +kernel

private theorem box21980_10_gram8_run : box21980_10_gram7_left.bind (run row21980Orientation.signs 39 0x653165b963b9b365b6939563b3525361b641653163b9b396b296b4a5b1a5a165b69392639243b64165315431946063b9b396b4a54361b641543163b9b4a5b1a5a1655432546143616351b6416531) = box21980_10_gram8_run32 :=
  run_from_eq row21980Orientation.signs 32 7 0x653165b963b9b365b6939563b3525361b641653163b9b396b296b4a5b1a5a165b69392639243b64165315431946063b9b396b4a54361b641543163b9b4a5b1a5a1655432546143616351b6416531 box21980_10_gram8_run0_eq (box21980_10_gram8_run32_eq)

def box21980_10_gram8 : Tree 12 := .close 39 0x653165b963b9b365b6939563b3525361b641653163b9b396b296b4a5b1a5a165b69392639243b64165315431946063b9b396b4a54361b641543163b9b4a5b1a5a1655432546143616351b6416531
private theorem box21980_10_gram8_checked : box21980_10_gram8.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram8_run (by decide +kernel)

private def box21980_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram7_right.bind (run row21980Orientation.signs 32 0x63b99043b64160319460b4a590437062405154314361946063b99043b6419460b4a59043405154316031946043614051543163b9904343614051b64163b9b4a5b64154314361946063b9b4a5b6415431b4a5436143514051543163b954614361b641))).map Grid.toRows)
private def box21980_10_gram9_run0 : Option (Grid 12) := box21980_10_gram9_run0Rows.map Grid.ofRows
private theorem box21980_10_gram9_run0_eq : (box21980_10_gram7_right.bind (run row21980Orientation.signs 32 0x63b99043b64160319460b4a590437062405154314361946063b99043b6419460b4a59043405154316031946043614051543163b9904343614051b64163b9b4a5b64154314361946063b9b4a5b6415431b4a5436143514051543163b954614361b641)) = box21980_10_gram9_run0 := by decide +kernel

private def box21980_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram9_run0.bind (run row21980Orientation.signs 17 0x63b99043b64160319460b4a590437062405154314361946063b99043b6419460b4a5))).map Grid.toRows)
private def box21980_10_gram9_run32 : Option (Grid 12) := box21980_10_gram9_run32Rows.map Grid.ofRows
private theorem box21980_10_gram9_run32_eq : (box21980_10_gram9_run0.bind (run row21980Orientation.signs 17 0x63b99043b64160319460b4a590437062405154314361946063b99043b6419460b4a5)) = box21980_10_gram9_run32 := by decide +kernel

private theorem box21980_10_gram9_run : box21980_10_gram7_right.bind (run row21980Orientation.signs 49 0x63b99043b64160319460b4a590437062405154314361946063b99043b6419460b4a59043405154316031946043614051543163b9904343614051b64163b9b4a5b64154314361946063b9b4a5b6415431b4a5436143514051543163b954614361b641) = box21980_10_gram9_run32 :=
  run_from_eq row21980Orientation.signs 32 17 0x63b99043b64160319460b4a590437062405154314361946063b99043b6419460b4a59043405154316031946043614051543163b9904343614051b64163b9b4a5b64154314361946063b9b4a5b6415431b4a5436143514051543163b954614361b641 box21980_10_gram9_run0_eq (box21980_10_gram9_run32_eq)

private def box21980_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram9_run32 0 0 1 2 (79130168027844) false).map Grid.toRows)
private def box21980_10_gram9_left : Option (Grid 12) := box21980_10_gram9_leftRows.map Grid.ofRows
private theorem box21980_10_gram9_left_eq : splitChild? row21980Orientation.signs box21980_10_gram9_run32 0 0 1 2 (79130168027844) false = box21980_10_gram9_left := by decide +kernel

private def box21980_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram9_run32 0 0 1 2 (79130168027844) true).map Grid.toRows)
private def box21980_10_gram9_right : Option (Grid 12) := box21980_10_gram9_rightRows.map Grid.ofRows
private theorem box21980_10_gram9_right_eq : splitChild? row21980Orientation.signs box21980_10_gram9_run32 0 0 1 2 (79130168027844) true = box21980_10_gram9_right := by decide +kernel

private def box21980_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram9_left.bind (run row21980Orientation.signs 32 0x21a5a164a63263b9b6a5b3a5a382a342653282714361a251a64063b94276b6a5a065a1644263a152a6326532813274b18271a64063b9a065a382b352653281328271b7614361b251a051b6416031b721a64063b9b4a5b1a5a2537162b352a352a152a142813282714351b251a051405154215321502171203210))).map Grid.toRows)
private def box21980_10_gram10_run0 : Option (Grid 12) := box21980_10_gram10_run0Rows.map Grid.ofRows
private theorem box21980_10_gram10_run0_eq : (box21980_10_gram9_left.bind (run row21980Orientation.signs 32 0x21a5a164a63263b9b6a5b3a5a382a342653282714361a251a64063b94276b6a5a065a1644263a152a6326532813274b18271a64063b9a065a382b352653281328271b7614361b251a051b6416031b721a64063b9b4a5b1a5a2537162b352a352a152a142813282714351b251a051405154215321502171203210)) = box21980_10_gram10_run0 := by decide +kernel

private def box21980_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram10_run0.bind (run row21980Orientation.signs 29 0x21a5a164a63263b9b6a5b3a5a382a342653282714361a251a64063b94276b6a5a065a1644263a152a6326532813274b18271a64063b9a065a382))).map Grid.toRows)
private def box21980_10_gram10_run32 : Option (Grid 12) := box21980_10_gram10_run32Rows.map Grid.ofRows
private theorem box21980_10_gram10_run32_eq : (box21980_10_gram10_run0.bind (run row21980Orientation.signs 29 0x21a5a164a63263b9b6a5b3a5a382a342653282714361a251a64063b94276b6a5a065a1644263a152a6326532813274b18271a64063b9a065a382)) = box21980_10_gram10_run32 := by decide +kernel

private theorem box21980_10_gram10_run : box21980_10_gram9_left.bind (run row21980Orientation.signs 61 0x21a5a164a63263b9b6a5b3a5a382a342653282714361a251a64063b94276b6a5a065a1644263a152a6326532813274b18271a64063b9a065a382b352653281328271b7614361b251a051b6416031b721a64063b9b4a5b1a5a2537162b352a352a152a142813282714351b251a051405154215321502171203210) = box21980_10_gram10_run32 :=
  run_from_eq row21980Orientation.signs 32 29 0x21a5a164a63263b9b6a5b3a5a382a342653282714361a251a64063b94276b6a5a065a1644263a152a6326532813274b18271a64063b9a065a382b352653281328271b7614361b251a051b6416031b721a64063b9b4a5b1a5a2537162b352a352a152a142813282714351b251a051405154215321502171203210 box21980_10_gram10_run0_eq (box21980_10_gram10_run32_eq)

def box21980_10_gram10 : Tree 12 := .close 61 0x21a5a164a63263b9b6a5b3a5a382a342653282714361a251a64063b94276b6a5a065a1644263a152a6326532813274b18271a64063b9a065a382b352653281328271b7614361b251a051b6416031b721a64063b9b4a5b1a5a2537162b352a352a152a142813282714351b251a051405154215321502171203210
private theorem box21980_10_gram10_checked : box21980_10_gram10.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram10_run (by decide +kernel)

private def box21980_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram9_right.bind (run row21980Orientation.signs 32 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5a165b065b094a16490436532436140515431432194b0b690b490946063b94276a6b5b4a5b065b0949043b352653274b143614051b641543194b0b690b490946063b9b296b096b4a5b1a5b765b06592439043b352a15275326532713243614051b6415431603194b0b6909460926063b9b296b096a2b5b4a5b065924390437362b352653243614051b64154316031b6909460926063b9b296b4a5b1a592439043b352a1524361b251405160315421632153214321b02150219460926071203210))).map Grid.toRows)
private def box21980_10_gram11_run0 : Option (Grid 12) := box21980_10_gram11_run0Rows.map Grid.ofRows
private theorem box21980_10_gram11_run0_eq : (box21980_10_gram9_right.bind (run row21980Orientation.signs 32 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5a165b065b094a16490436532436140515431432194b0b690b490946063b94276a6b5b4a5b065b0949043b352653274b143614051b641543194b0b690b490946063b9b296b096b4a5b1a5b765b06592439043b352a15275326532713243614051b6415431603194b0b6909460926063b9b296b096a2b5b4a5b065924390437362b352653243614051b64154316031b6909460926063b9b296b4a5b1a592439043b352a1524361b251405160315421632153214321b02150219460926071203210)) = box21980_10_gram11_run0 := by decide +kernel

private def box21980_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram11_run0.bind (run row21980Orientation.signs 32 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5a165b065b094a16490436532436140515431432194b0b690b490946063b94276a6b5b4a5b065b0949043b352653274b143614051b641543194b0b690b490946063b9b296b096b4a5b1a5b765b06592439043b352a15275326532713243614051b6415431603194b0b6909460926063b9b296b096a2b5b4a5b065924390437362))).map Grid.toRows)
private def box21980_10_gram11_run32 : Option (Grid 12) := box21980_10_gram11_run32Rows.map Grid.ofRows
private theorem box21980_10_gram11_run32_eq : (box21980_10_gram11_run0.bind (run row21980Orientation.signs 32 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5a165b065b094a16490436532436140515431432194b0b690b490946063b94276a6b5b4a5b065b0949043b352653274b143614051b641543194b0b690b490946063b9b296b096b4a5b1a5b765b06592439043b352a15275326532713243614051b6415431603194b0b6909460926063b9b296b096a2b5b4a5b065924390437362)) = box21980_10_gram11_run32 := by decide +kernel

private def box21980_10_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram11_run32.bind (run row21980Orientation.signs 32 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5a165b065b094a16490436532436140515431432194b0b690b490946063b94276a6b5b4a5b065b0949043b352653274b143614051b641543194b0b690b4909460))).map Grid.toRows)
private def box21980_10_gram11_run64 : Option (Grid 12) := box21980_10_gram11_run64Rows.map Grid.ofRows
private theorem box21980_10_gram11_run64_eq : (box21980_10_gram11_run32.bind (run row21980Orientation.signs 32 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5a165b065b094a16490436532436140515431432194b0b690b490946063b94276a6b5b4a5b065b0949043b352653274b143614051b641543194b0b690b4909460)) = box21980_10_gram11_run64 := by decide +kernel

private def box21980_10_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram11_run64.bind (run row21980Orientation.signs 14 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5))).map Grid.toRows)
private def box21980_10_gram11_run96 : Option (Grid 12) := box21980_10_gram11_run96Rows.map Grid.ofRows
private theorem box21980_10_gram11_run96_eq : (box21980_10_gram11_run64.bind (run row21980Orientation.signs 14 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5)) = box21980_10_gram11_run96 := by decide +kernel

private theorem box21980_10_gram11_run : box21980_10_gram9_right.bind (run row21980Orientation.signs 110 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5a165b065b094a16490436532436140515431432194b0b690b490946063b94276a6b5b4a5b065b0949043b352653274b143614051b641543194b0b690b490946063b9b296b096b4a5b1a5b765b06592439043b352a15275326532713243614051b6415431603194b0b6909460926063b9b296b096a2b5b4a5b065924390437362b352653243614051b64154316031b6909460926063b9b296b4a5b1a592439043b352a1524361b251405160315421632153214321b02150219460926071203210) = box21980_10_gram11_run96 :=
  run_from_eq row21980Orientation.signs 32 78 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5a165b065b094a16490436532436140515431432194b0b690b490946063b94276a6b5b4a5b065b0949043b352653274b143614051b641543194b0b690b490946063b9b296b096b4a5b1a5b765b06592439043b352a15275326532713243614051b6415431603194b0b6909460926063b9b296b096a2b5b4a5b065924390437362b352653243614051b64154316031b6909460926063b9b296b4a5b1a592439043b352a1524361b251405160315421632153214321b02150219460926071203210 box21980_10_gram11_run0_eq (run_from_eq row21980Orientation.signs 32 46 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5a165b065b094a16490436532436140515431432194b0b690b490946063b94276a6b5b4a5b065b0949043b352653274b143614051b641543194b0b690b490946063b9b296b096b4a5b1a5b765b06592439043b352a15275326532713243614051b6415431603194b0b6909460926063b9b296b096a2b5b4a5b065924390437362 box21980_10_gram11_run32_eq (run_from_eq row21980Orientation.signs 32 14 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5a165b065b094a16490436532436140515431432194b0b690b490946063b94276a6b5b4a5b065b0949043b352653274b143614051b641543194b0b690b4909460 box21980_10_gram11_run64_eq (box21980_10_gram11_run96_eq)))

def box21980_10_gram11 : Tree 12 := .close 110 0xa165a6b4a1b4b1a4b164b6416541b690b490946054baa6b5b4a5b1a5a165b065b094a16490436532436140515431432194b0b690b490946063b94276a6b5b4a5b065b0949043b352653274b143614051b641543194b0b690b490946063b9b296b096b4a5b1a5b765b06592439043b352a15275326532713243614051b6415431603194b0b6909460926063b9b296b096a2b5b4a5b065924390437362b352653243614051b64154316031b6909460926063b9b296b4a5b1a592439043b352a1524361b251405160315421632153214321b02150219460926071203210
private theorem box21980_10_gram11_checked : box21980_10_gram11.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box21980_10_gram11_run (by decide +kernel)

def box21980_10_gram9 : Tree 12 := .split 49 0x63b99043b64160319460b4a590437062405154314361946063b99043b6419460b4a59043405154316031946043614051543163b9904343614051b64163b9b4a5b64154314361946063b9b4a5b6415431b4a5436143514051543163b954614361b641 1 2 (79130168027844) box21980_10_gram10 box21980_10_gram11
private theorem box21980_10_gram9_checked : box21980_10_gram9.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram9_run box21980_10_gram9_left_eq box21980_10_gram9_right_eq box21980_10_gram10_checked box21980_10_gram11_checked

def box21980_10_gram7 : Tree 12 := .split 11 0x63b9b762b352b052b251b641b1a5a152532150213210 1 6 (-120731465244764) box21980_10_gram8 box21980_10_gram9
private theorem box21980_10_gram7_checked : box21980_10_gram7.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram7_run box21980_10_gram7_left_eq box21980_10_gram7_right_eq box21980_10_gram8_checked box21980_10_gram9_checked

def box21980_10_gram5 : Tree 12 := .split 1 0x6351 1 2 (71632725078809) box21980_10_gram6 box21980_10_gram7
private theorem box21980_10_gram5_checked : box21980_10_gram5.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box21980_10_gram5_run box21980_10_gram5_left_eq box21980_10_gram5_right_eq box21980_10_gram6_checked box21980_10_gram7_checked

private def box21980_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram4_right.bind (run row21980Orientation.signs 1 0x6310))).map Grid.toRows)
private def box21980_10_gram12_run0 : Option (Grid 12) := box21980_10_gram12_run0Rows.map Grid.ofRows
private theorem box21980_10_gram12_run0_eq : (box21980_10_gram4_right.bind (run row21980Orientation.signs 1 0x6310)) = box21980_10_gram12_run0 := by decide +kernel

private theorem box21980_10_gram12_run : box21980_10_gram4_right.bind (run row21980Orientation.signs 1 0x6310) = box21980_10_gram12_run0 :=
  box21980_10_gram12_run0_eq

private def box21980_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram12_run0 0 0 1 2 (71632725078809) false).map Grid.toRows)
private def box21980_10_gram12_left : Option (Grid 12) := box21980_10_gram12_leftRows.map Grid.ofRows
private theorem box21980_10_gram12_left_eq : splitChild? row21980Orientation.signs box21980_10_gram12_run0 0 0 1 2 (71632725078809) false = box21980_10_gram12_left := by decide +kernel

private def box21980_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram12_run0 0 0 1 2 (71632725078809) true).map Grid.toRows)
private def box21980_10_gram12_right : Option (Grid 12) := box21980_10_gram12_rightRows.map Grid.ofRows
private theorem box21980_10_gram12_right_eq : splitChild? row21980Orientation.signs box21980_10_gram12_run0 0 0 1 2 (71632725078809) true = box21980_10_gram12_right := by decide +kernel

private def box21980_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram12_left.bind (run row21980Orientation.signs 4 0x6431632143213210))).map Grid.toRows)
private def box21980_10_gram13_run0 : Option (Grid 12) := box21980_10_gram13_run0Rows.map Grid.ofRows
private theorem box21980_10_gram13_run0_eq : (box21980_10_gram12_left.bind (run row21980Orientation.signs 4 0x6431632143213210)) = box21980_10_gram13_run0 := by decide +kernel

private theorem box21980_10_gram13_run : box21980_10_gram12_left.bind (run row21980Orientation.signs 4 0x6431632143213210) = box21980_10_gram13_run0 :=
  box21980_10_gram13_run0_eq

def box21980_10_gram13 : Tree 12 := .close 4 0x6431632143213210
private theorem box21980_10_gram13_checked : box21980_10_gram13.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram13_run (by decide +kernel)

private def box21980_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram12_right.bind (run row21980Orientation.signs 5 0xb3525421432150213210))).map Grid.toRows)
private def box21980_10_gram14_run0 : Option (Grid 12) := box21980_10_gram14_run0Rows.map Grid.ofRows
private theorem box21980_10_gram14_run0_eq : (box21980_10_gram12_right.bind (run row21980Orientation.signs 5 0xb3525421432150213210)) = box21980_10_gram14_run0 := by decide +kernel

private theorem box21980_10_gram14_run : box21980_10_gram12_right.bind (run row21980Orientation.signs 5 0xb3525421432150213210) = box21980_10_gram14_run0 :=
  box21980_10_gram14_run0_eq

private def box21980_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram14_run0 0 0 1 6 (-103813433764321) false).map Grid.toRows)
private def box21980_10_gram14_left : Option (Grid 12) := box21980_10_gram14_leftRows.map Grid.ofRows
private theorem box21980_10_gram14_left_eq : splitChild? row21980Orientation.signs box21980_10_gram14_run0 0 0 1 6 (-103813433764321) false = box21980_10_gram14_left := by decide +kernel

private def box21980_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram14_run0 0 0 1 6 (-103813433764321) true).map Grid.toRows)
private def box21980_10_gram14_right : Option (Grid 12) := box21980_10_gram14_rightRows.map Grid.ofRows
private theorem box21980_10_gram14_right_eq : splitChild? row21980Orientation.signs box21980_10_gram14_run0 0 0 1 6 (-103813433764321) true = box21980_10_gram14_right := by decide +kernel

private def box21980_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram14_left.bind (run row21980Orientation.signs 9 0x90434361946063104051603163b95461b641))).map Grid.toRows)
private def box21980_10_gram15_run0 : Option (Grid 12) := box21980_10_gram15_run0Rows.map Grid.ofRows
private theorem box21980_10_gram15_run0_eq : (box21980_10_gram14_left.bind (run row21980Orientation.signs 9 0x90434361946063104051603163b95461b641)) = box21980_10_gram15_run0 := by decide +kernel

private theorem box21980_10_gram15_run : box21980_10_gram14_left.bind (run row21980Orientation.signs 9 0x90434361946063104051603163b95461b641) = box21980_10_gram15_run0 :=
  box21980_10_gram15_run0_eq

private def box21980_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram15_run0 0 0 1 2 (79130168027844) false).map Grid.toRows)
private def box21980_10_gram15_left : Option (Grid 12) := box21980_10_gram15_leftRows.map Grid.ofRows
private theorem box21980_10_gram15_left_eq : splitChild? row21980Orientation.signs box21980_10_gram15_run0 0 0 1 2 (79130168027844) false = box21980_10_gram15_left := by decide +kernel

private def box21980_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram15_run0 0 0 1 2 (79130168027844) true).map Grid.toRows)
private def box21980_10_gram15_right : Option (Grid 12) := box21980_10_gram15_rightRows.map Grid.ofRows
private theorem box21980_10_gram15_right_eq : splitChild? row21980Orientation.signs box21980_10_gram15_run0 0 0 1 2 (79130168027844) true = box21980_10_gram15_right := by decide +kernel

private def box21980_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram15_left.bind (run row21980Orientation.signs 3 0x206160316321))).map Grid.toRows)
private def box21980_10_gram16_run0 : Option (Grid 12) := box21980_10_gram16_run0Rows.map Grid.ofRows
private theorem box21980_10_gram16_run0_eq : (box21980_10_gram15_left.bind (run row21980Orientation.signs 3 0x206160316321)) = box21980_10_gram16_run0 := by decide +kernel

private theorem box21980_10_gram16_run : box21980_10_gram15_left.bind (run row21980Orientation.signs 3 0x206160316321) = box21980_10_gram16_run0 :=
  box21980_10_gram16_run0_eq

def box21980_10_gram16 : Tree 12 := .close 3 0x206160316321
private theorem box21980_10_gram16_checked : box21980_10_gram16.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box21980_10_gram16_run (by decide +kernel)

private def box21980_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram15_right.bind (run row21980Orientation.signs 32 0x63b5b394b693b36194b0b690b490946063b9b396b096b4a5b0659043b6914051b6415421b321b6909460b4a5b1a591639043a1425461436142616521b02194606310b1a5b065b69342639043a15265324361406160316321502194603210))).map Grid.toRows)
private def box21980_10_gram17_run0 : Option (Grid 12) := box21980_10_gram17_run0Rows.map Grid.ofRows
private theorem box21980_10_gram17_run0_eq : (box21980_10_gram15_right.bind (run row21980Orientation.signs 32 0x63b5b394b693b36194b0b690b490946063b9b396b096b4a5b0659043b6914051b6415421b321b6909460b4a5b1a591639043a1425461436142616521b02194606310b1a5b065b69342639043a15265324361406160316321502194603210)) = box21980_10_gram17_run0 := by decide +kernel

private def box21980_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram17_run0.bind (run row21980Orientation.signs 15 0x63b5b394b693b36194b0b690b490946063b9b396b096b4a5b0659043b691))).map Grid.toRows)
private def box21980_10_gram17_run32 : Option (Grid 12) := box21980_10_gram17_run32Rows.map Grid.ofRows
private theorem box21980_10_gram17_run32_eq : (box21980_10_gram17_run0.bind (run row21980Orientation.signs 15 0x63b5b394b693b36194b0b690b490946063b9b396b096b4a5b0659043b691)) = box21980_10_gram17_run32 := by decide +kernel

private theorem box21980_10_gram17_run : box21980_10_gram15_right.bind (run row21980Orientation.signs 47 0x63b5b394b693b36194b0b690b490946063b9b396b096b4a5b0659043b6914051b6415421b321b6909460b4a5b1a591639043a1425461436142616521b02194606310b1a5b065b69342639043a15265324361406160316321502194603210) = box21980_10_gram17_run32 :=
  run_from_eq row21980Orientation.signs 32 15 0x63b5b394b693b36194b0b690b490946063b9b396b096b4a5b0659043b6914051b6415421b321b6909460b4a5b1a591639043a1425461436142616521b02194606310b1a5b065b69342639043a15265324361406160316321502194603210 box21980_10_gram17_run0_eq (box21980_10_gram17_run32_eq)

def box21980_10_gram17 : Tree 12 := .close 47 0x63b5b394b693b36194b0b690b490946063b9b396b096b4a5b0659043b6914051b6415421b321b6909460b4a5b1a591639043a1425461436142616521b02194606310b1a5b065b69342639043a15265324361406160316321502194603210
private theorem box21980_10_gram17_checked : box21980_10_gram17.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box21980_10_gram17_run (by decide +kernel)

def box21980_10_gram15 : Tree 12 := .split 9 0x90434361946063104051603163b95461b641 1 2 (79130168027844) box21980_10_gram16 box21980_10_gram17
private theorem box21980_10_gram15_checked : box21980_10_gram15.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box21980_10_gram15_run box21980_10_gram15_left_eq box21980_10_gram15_right_eq box21980_10_gram16_checked box21980_10_gram17_checked

private def box21980_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram14_right.bind (run row21980Orientation.signs 3 0x326163416310))).map Grid.toRows)
private def box21980_10_gram18_run0 : Option (Grid 12) := box21980_10_gram18_run0Rows.map Grid.ofRows
private theorem box21980_10_gram18_run0_eq : (box21980_10_gram14_right.bind (run row21980Orientation.signs 3 0x326163416310)) = box21980_10_gram18_run0 := by decide +kernel

private theorem box21980_10_gram18_run : box21980_10_gram14_right.bind (run row21980Orientation.signs 3 0x326163416310) = box21980_10_gram18_run0 :=
  box21980_10_gram18_run0_eq

def box21980_10_gram18 : Tree 12 := .close 3 0x326163416310
private theorem box21980_10_gram18_checked : box21980_10_gram18.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box21980_10_gram18_run (by decide +kernel)

def box21980_10_gram14 : Tree 12 := .split 5 0xb3525421432150213210 1 6 (-103813433764321) box21980_10_gram15 box21980_10_gram18
private theorem box21980_10_gram14_checked : box21980_10_gram14.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram14_run box21980_10_gram14_left_eq box21980_10_gram14_right_eq box21980_10_gram15_checked box21980_10_gram18_checked

def box21980_10_gram12 : Tree 12 := .split 1 0x6310 1 2 (71632725078809) box21980_10_gram13 box21980_10_gram14
private theorem box21980_10_gram12_checked : box21980_10_gram12.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram12_run box21980_10_gram12_left_eq box21980_10_gram12_right_eq box21980_10_gram13_checked box21980_10_gram14_checked

def box21980_10_gram4 : Tree 12 := .split 0 0x0 1 6 (-112272449504542) box21980_10_gram5 box21980_10_gram12
private theorem box21980_10_gram4_checked : box21980_10_gram4.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box21980_10_gram4_run box21980_10_gram4_left_eq box21980_10_gram4_right_eq box21980_10_gram5_checked box21980_10_gram12_checked

def box21980_10_gram2 : Tree 12 := .split 20 0x63723210b1a573852153b352a1527032b251543153214321321021535321b1a52153a152a1423251 1 6 (-129190480984985) box21980_10_gram3 box21980_10_gram4
theorem box21980_10_gram2_checked : box21980_10_gram2.checkToFrom row21980Orientation.signs (fun _ => false) box21980_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box21980_10_gram2_run box21980_10_gram2_left_eq box21980_10_gram2_right_eq box21980_10_gram3_checked box21980_10_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

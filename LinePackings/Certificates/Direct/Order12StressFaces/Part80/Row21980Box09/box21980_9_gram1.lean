module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box09.Bounds

/-! # Gram checks for row 21980 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21980_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram0_left.bind (run row21980Orientation.signs 7 0x2130321021532130321021533210))).map Grid.toRows)
private def box21980_9_gram1_run0 : Option (Grid 12) := box21980_9_gram1_run0Rows.map Grid.ofRows
private theorem box21980_9_gram1_run0_eq : (box21980_9_gram0_left.bind (run row21980Orientation.signs 7 0x2130321021532130321021533210)) = box21980_9_gram1_run0 := by decide +kernel

private theorem box21980_9_gram1_run : box21980_9_gram0_left.bind (run row21980Orientation.signs 7 0x2130321021532130321021533210) = box21980_9_gram1_run0 :=
  box21980_9_gram1_run0_eq

private def box21980_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram1_run0 0 0 1 2 (85844007677182) false).map Grid.toRows)
private def box21980_9_gram1_left : Option (Grid 12) := box21980_9_gram1_leftRows.map Grid.ofRows
private theorem box21980_9_gram1_left_eq : splitChild? row21980Orientation.signs box21980_9_gram1_run0 0 0 1 2 (85844007677182) false = box21980_9_gram1_left := by decide +kernel

private def box21980_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram1_run0 0 0 1 2 (85844007677182) true).map Grid.toRows)
private def box21980_9_gram1_right : Option (Grid 12) := box21980_9_gram1_rightRows.map Grid.ofRows
private theorem box21980_9_gram1_right_eq : splitChild? row21980Orientation.signs box21980_9_gram1_run0 0 0 1 2 (85844007677182) true = box21980_9_gram1_right := by decide +kernel

private def box21980_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram1_left.bind (run row21980Orientation.signs 19 0x63b9b1a52153b352a1527032b251b64153213210b1a52153a152532132102153a14232515321))).map Grid.toRows)
private def box21980_9_gram2_run0 : Option (Grid 12) := box21980_9_gram2_run0Rows.map Grid.ofRows
private theorem box21980_9_gram2_run0_eq : (box21980_9_gram1_left.bind (run row21980Orientation.signs 19 0x63b9b1a52153b352a1527032b251b64153213210b1a52153a152532132102153a14232515321)) = box21980_9_gram2_run0 := by decide +kernel

private theorem box21980_9_gram2_run : box21980_9_gram1_left.bind (run row21980Orientation.signs 19 0x63b9b1a52153b352a1527032b251b64153213210b1a52153a152532132102153a14232515321) = box21980_9_gram2_run0 :=
  box21980_9_gram2_run0_eq

private def box21980_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram2_run0 0 0 1 6 (-130563955551688) false).map Grid.toRows)
private def box21980_9_gram2_left : Option (Grid 12) := box21980_9_gram2_leftRows.map Grid.ofRows
private theorem box21980_9_gram2_left_eq : splitChild? row21980Orientation.signs box21980_9_gram2_run0 0 0 1 6 (-130563955551688) false = box21980_9_gram2_left := by decide +kernel

private def box21980_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram2_run0 0 0 1 6 (-130563955551688) true).map Grid.toRows)
private def box21980_9_gram2_right : Option (Grid 12) := box21980_9_gram2_rightRows.map Grid.ofRows
private theorem box21980_9_gram2_right_eq : splitChild? row21980Orientation.signs box21980_9_gram2_run0 0 0 1 6 (-130563955551688) true = box21980_9_gram2_right := by decide +kernel

private def box21980_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram2_left.bind (run row21980Orientation.signs 15 0x63b9b365b693b352b251b641653163b9b396b1a5a165b69365816351b641))).map Grid.toRows)
private def box21980_9_gram3_run0 : Option (Grid 12) := box21980_9_gram3_run0Rows.map Grid.ofRows
private theorem box21980_9_gram3_run0_eq : (box21980_9_gram2_left.bind (run row21980Orientation.signs 15 0x63b9b365b693b352b251b641653163b9b396b1a5a165b69365816351b641)) = box21980_9_gram3_run0 := by decide +kernel

private theorem box21980_9_gram3_run : box21980_9_gram2_left.bind (run row21980Orientation.signs 15 0x63b9b365b693b352b251b641653163b9b396b1a5a165b69365816351b641) = box21980_9_gram3_run0 :=
  box21980_9_gram3_run0_eq

def box21980_9_gram3 : Tree 12 := .close 15 0x63b9b365b693b352b251b641653163b9b396b1a5a165b69365816351b641
private theorem box21980_9_gram3_checked : box21980_9_gram3.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box21980_9_gram3_run (by decide +kernel)

private theorem box21980_9_gram4_run : box21980_9_gram2_right.bind (run row21980Orientation.signs 0 0x0) = box21980_9_gram2_right :=
  run_from_zero row21980Orientation.signs 0 box21980_9_gram2_right

private def box21980_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram2_right 0 0 1 6 (-113234656540483) false).map Grid.toRows)
private def box21980_9_gram4_left : Option (Grid 12) := box21980_9_gram4_leftRows.map Grid.ofRows
private theorem box21980_9_gram4_left_eq : splitChild? row21980Orientation.signs box21980_9_gram2_right 0 0 1 6 (-113234656540483) false = box21980_9_gram4_left := by decide +kernel

private def box21980_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram2_right 0 0 1 6 (-113234656540483) true).map Grid.toRows)
private def box21980_9_gram4_right : Option (Grid 12) := box21980_9_gram4_rightRows.map Grid.ofRows
private theorem box21980_9_gram4_right_eq : splitChild? row21980Orientation.signs box21980_9_gram2_right 0 0 1 6 (-113234656540483) true = box21980_9_gram4_right := by decide +kernel

private def box21980_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram4_left.bind (run row21980Orientation.signs 4 0x5431436154616351))).map Grid.toRows)
private def box21980_9_gram5_run0 : Option (Grid 12) := box21980_9_gram5_run0Rows.map Grid.ofRows
private theorem box21980_9_gram5_run0_eq : (box21980_9_gram4_left.bind (run row21980Orientation.signs 4 0x5431436154616351)) = box21980_9_gram5_run0 := by decide +kernel

private theorem box21980_9_gram5_run : box21980_9_gram4_left.bind (run row21980Orientation.signs 4 0x5431436154616351) = box21980_9_gram5_run0 :=
  box21980_9_gram5_run0_eq

private def box21980_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram5_run0 0 0 1 2 (70784755448608) false).map Grid.toRows)
private def box21980_9_gram5_left : Option (Grid 12) := box21980_9_gram5_leftRows.map Grid.ofRows
private theorem box21980_9_gram5_left_eq : splitChild? row21980Orientation.signs box21980_9_gram5_run0 0 0 1 2 (70784755448608) false = box21980_9_gram5_left := by decide +kernel

private def box21980_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram5_run0 0 0 1 2 (70784755448608) true).map Grid.toRows)
private def box21980_9_gram5_right : Option (Grid 12) := box21980_9_gram5_rightRows.map Grid.ofRows
private theorem box21980_9_gram5_right_eq : splitChild? row21980Orientation.signs box21980_9_gram5_run0 0 0 1 2 (70784755448608) true = box21980_9_gram5_right := by decide +kernel

private def box21980_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram5_left.bind (run row21980Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21980_9_gram6_run0 : Option (Grid 12) := box21980_9_gram6_run0Rows.map Grid.ofRows
private theorem box21980_9_gram6_run0_eq : (box21980_9_gram5_left.bind (run row21980Orientation.signs 2 0x10323251)) = box21980_9_gram6_run0 := by decide +kernel

private theorem box21980_9_gram6_run : box21980_9_gram5_left.bind (run row21980Orientation.signs 2 0x10323251) = box21980_9_gram6_run0 :=
  box21980_9_gram6_run0_eq

def box21980_9_gram6 : Tree 12 := .close 2 0x10323251
private theorem box21980_9_gram6_checked : box21980_9_gram6.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box21980_9_gram6_run (by decide +kernel)

private def box21980_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram5_right.bind (run row21980Orientation.signs 11 0x63b9b352b251b641b1a5a15240515421532150213210))).map Grid.toRows)
private def box21980_9_gram7_run0 : Option (Grid 12) := box21980_9_gram7_run0Rows.map Grid.ofRows
private theorem box21980_9_gram7_run0_eq : (box21980_9_gram5_right.bind (run row21980Orientation.signs 11 0x63b9b352b251b641b1a5a15240515421532150213210)) = box21980_9_gram7_run0 := by decide +kernel

private theorem box21980_9_gram7_run : box21980_9_gram5_right.bind (run row21980Orientation.signs 11 0x63b9b352b251b641b1a5a15240515421532150213210) = box21980_9_gram7_run0 :=
  box21980_9_gram7_run0_eq

private def box21980_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram7_run0 0 0 1 6 (-121899306046086) false).map Grid.toRows)
private def box21980_9_gram7_left : Option (Grid 12) := box21980_9_gram7_leftRows.map Grid.ofRows
private theorem box21980_9_gram7_left_eq : splitChild? row21980Orientation.signs box21980_9_gram7_run0 0 0 1 6 (-121899306046086) false = box21980_9_gram7_left := by decide +kernel

private def box21980_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram7_run0 0 0 1 6 (-121899306046086) true).map Grid.toRows)
private def box21980_9_gram7_right : Option (Grid 12) := box21980_9_gram7_rightRows.map Grid.ofRows
private theorem box21980_9_gram7_right_eq : splitChild? row21980Orientation.signs box21980_9_gram7_run0 0 0 1 6 (-121899306046086) true = box21980_9_gram7_right := by decide +kernel

private def box21980_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram7_left.bind (run row21980Orientation.signs 20 0xb164b693b35263b9b396b296b4a5b69392639243b6415431946063b9b4a5546143616351b6416531))).map Grid.toRows)
private def box21980_9_gram8_run0 : Option (Grid 12) := box21980_9_gram8_run0Rows.map Grid.ofRows
private theorem box21980_9_gram8_run0_eq : (box21980_9_gram7_left.bind (run row21980Orientation.signs 20 0xb164b693b35263b9b396b296b4a5b69392639243b6415431946063b9b4a5546143616351b6416531)) = box21980_9_gram8_run0 := by decide +kernel

private theorem box21980_9_gram8_run : box21980_9_gram7_left.bind (run row21980Orientation.signs 20 0xb164b693b35263b9b396b296b4a5b69392639243b6415431946063b9b4a5546143616351b6416531) = box21980_9_gram8_run0 :=
  box21980_9_gram8_run0_eq

def box21980_9_gram8 : Tree 12 := .close 20 0xb164b693b35263b9b396b296b4a5b69392639243b6415431946063b9b4a5546143616351b6416531
private theorem box21980_9_gram8_checked : box21980_9_gram8.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box21980_9_gram8_run (by decide +kernel)

private def box21980_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram7_right.bind (run row21980Orientation.signs 32 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351405165315431b690946063b9a6b5b0659043b3525361436143514051b64165315431b690b490946063b9b296b096b4a5b1a5b06592439043b352a152536143614051b64165315431b6909460926063b9b296a2b5b4a5b1a592439043b352a152b05243614051b641543160319460926063b9b296a2b5b4a592439043b35243614051b64154316031946063b9b296b4a59243904343614051b641543160319460926063b9b4a59043436143514051b6415431946063b9b4a554614361b6416031))).map Grid.toRows)
private def box21980_9_gram9_run0 : Option (Grid 12) := box21980_9_gram9_run0Rows.map Grid.ofRows
private theorem box21980_9_gram9_run0_eq : (box21980_9_gram7_right.bind (run row21980Orientation.signs 32 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351405165315431b690946063b9a6b5b0659043b3525361436143514051b64165315431b690b490946063b9b296b096b4a5b1a5b06592439043b352a152536143614051b64165315431b6909460926063b9b296a2b5b4a5b1a592439043b352a152b05243614051b641543160319460926063b9b296a2b5b4a592439043b35243614051b64154316031946063b9b296b4a59243904343614051b641543160319460926063b9b4a59043436143514051b6415431946063b9b4a554614361b6416031)) = box21980_9_gram9_run0 := by decide +kernel

private def box21980_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram9_run0.bind (run row21980Orientation.signs 32 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351405165315431b690946063b9a6b5b0659043b3525361436143514051b64165315431b690b490946063b9b296b096b4a5b1a5b06592439043b352a152536143614051b64165315431b6909460926063b9b296a2b5b4a5b1a592439043b352a152b05243614051b641543160319460926063b9b296a2b5b4a592439043b3524361))).map Grid.toRows)
private def box21980_9_gram9_run32 : Option (Grid 12) := box21980_9_gram9_run32Rows.map Grid.ofRows
private theorem box21980_9_gram9_run32_eq : (box21980_9_gram9_run0.bind (run row21980Orientation.signs 32 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351405165315431b690946063b9a6b5b0659043b3525361436143514051b64165315431b690b490946063b9b296b096b4a5b1a5b06592439043b352a152536143614051b64165315431b6909460926063b9b296a2b5b4a5b1a592439043b352a152b05243614051b641543160319460926063b9b296a2b5b4a592439043b3524361)) = box21980_9_gram9_run32 := by decide +kernel

private def box21980_9_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram9_run32.bind (run row21980Orientation.signs 32 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351405165315431b690946063b9a6b5b0659043b3525361436143514051b64165315431b690b490946063b9b296b096b4a5b1a5b06592439043b352a15253614361))).map Grid.toRows)
private def box21980_9_gram9_run64 : Option (Grid 12) := box21980_9_gram9_run64Rows.map Grid.ofRows
private theorem box21980_9_gram9_run64_eq : (box21980_9_gram9_run32.bind (run row21980Orientation.signs 32 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351405165315431b690946063b9a6b5b0659043b3525361436143514051b64165315431b690b490946063b9b296b096b4a5b1a5b06592439043b352a15253614361)) = box21980_9_gram9_run64 := by decide +kernel

private def box21980_9_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram9_run64.bind (run row21980Orientation.signs 15 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351))).map Grid.toRows)
private def box21980_9_gram9_run96 : Option (Grid 12) := box21980_9_gram9_run96Rows.map Grid.ofRows
private theorem box21980_9_gram9_run96_eq : (box21980_9_gram9_run64.bind (run row21980Orientation.signs 15 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351)) = box21980_9_gram9_run96 := by decide +kernel

private theorem box21980_9_gram9_run : box21980_9_gram7_right.bind (run row21980Orientation.signs 111 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351405165315431b690946063b9a6b5b0659043b3525361436143514051b64165315431b690b490946063b9b296b096b4a5b1a5b06592439043b352a152536143614051b64165315431b6909460926063b9b296a2b5b4a5b1a592439043b352a152b05243614051b641543160319460926063b9b296a2b5b4a592439043b35243614051b64154316031946063b9b296b4a59243904343614051b641543160319460926063b9b4a59043436143514051b6415431946063b9b4a554614361b6416031) = box21980_9_gram9_run96 :=
  run_from_eq row21980Orientation.signs 32 79 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351405165315431b690946063b9a6b5b0659043b3525361436143514051b64165315431b690b490946063b9b296b096b4a5b1a5b06592439043b352a152536143614051b64165315431b6909460926063b9b296a2b5b4a5b1a592439043b352a152b05243614051b641543160319460926063b9b296a2b5b4a592439043b35243614051b64154316031946063b9b296b4a59243904343614051b641543160319460926063b9b4a59043436143514051b6415431946063b9b4a554614361b6416031 box21980_9_gram9_run0_eq (run_from_eq row21980Orientation.signs 32 47 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351405165315431b690946063b9a6b5b0659043b3525361436143514051b64165315431b690b490946063b9b296b096b4a5b1a5b06592439043b352a152536143614051b64165315431b6909460926063b9b296a2b5b4a5b1a592439043b352a152b05243614051b641543160319460926063b9b296a2b5b4a592439043b3524361 box21980_9_gram9_run32_eq (run_from_eq row21980Orientation.signs 32 15 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351405165315431b690946063b9a6b5b0659043b3525361436143514051b64165315431b690b490946063b9b296b096b4a5b1a5b06592439043b352a15253614361 box21980_9_gram9_run64_eq (box21980_9_gram9_run96_eq)))

def box21980_9_gram9 : Tree 12 := .close 111 0x96b4b64194b0b690b4909460b4a5b1a5a165b065b094a164904343614351405165315431b690946063b9a6b5b0659043b3525361436143514051b64165315431b690b490946063b9b296b096b4a5b1a5b06592439043b352a152536143614051b64165315431b6909460926063b9b296a2b5b4a5b1a592439043b352a152b05243614051b641543160319460926063b9b296a2b5b4a592439043b35243614051b64154316031946063b9b296b4a59243904343614051b641543160319460926063b9b4a59043436143514051b6415431946063b9b4a554614361b6416031
private theorem box21980_9_gram9_checked : box21980_9_gram9.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box21980_9_gram9_run (by decide +kernel)

def box21980_9_gram7 : Tree 12 := .split 11 0x63b9b352b251b641b1a5a15240515421532150213210 1 6 (-121899306046086) box21980_9_gram8 box21980_9_gram9
private theorem box21980_9_gram7_checked : box21980_9_gram7.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box21980_9_gram7_run box21980_9_gram7_left_eq box21980_9_gram7_right_eq box21980_9_gram8_checked box21980_9_gram9_checked

def box21980_9_gram5 : Tree 12 := .split 4 0x5431436154616351 1 2 (70784755448608) box21980_9_gram6 box21980_9_gram7
private theorem box21980_9_gram5_checked : box21980_9_gram5.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box21980_9_gram5_run box21980_9_gram5_left_eq box21980_9_gram5_right_eq box21980_9_gram6_checked box21980_9_gram7_checked

private def box21980_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram4_right.bind (run row21980Orientation.signs 1 0x6310))).map Grid.toRows)
private def box21980_9_gram10_run0 : Option (Grid 12) := box21980_9_gram10_run0Rows.map Grid.ofRows
private theorem box21980_9_gram10_run0_eq : (box21980_9_gram4_right.bind (run row21980Orientation.signs 1 0x6310)) = box21980_9_gram10_run0 := by decide +kernel

private theorem box21980_9_gram10_run : box21980_9_gram4_right.bind (run row21980Orientation.signs 1 0x6310) = box21980_9_gram10_run0 :=
  box21980_9_gram10_run0_eq

private def box21980_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram10_run0 0 0 1 2 (70784755448608) false).map Grid.toRows)
private def box21980_9_gram10_left : Option (Grid 12) := box21980_9_gram10_leftRows.map Grid.ofRows
private theorem box21980_9_gram10_left_eq : splitChild? row21980Orientation.signs box21980_9_gram10_run0 0 0 1 2 (70784755448608) false = box21980_9_gram10_left := by decide +kernel

private def box21980_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram10_run0 0 0 1 2 (70784755448608) true).map Grid.toRows)
private def box21980_9_gram10_right : Option (Grid 12) := box21980_9_gram10_rightRows.map Grid.ofRows
private theorem box21980_9_gram10_right_eq : splitChild? row21980Orientation.signs box21980_9_gram10_run0 0 0 1 2 (70784755448608) true = box21980_9_gram10_right := by decide +kernel

private def box21980_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram10_left.bind (run row21980Orientation.signs 3 0x643163214321))).map Grid.toRows)
private def box21980_9_gram11_run0 : Option (Grid 12) := box21980_9_gram11_run0Rows.map Grid.ofRows
private theorem box21980_9_gram11_run0_eq : (box21980_9_gram10_left.bind (run row21980Orientation.signs 3 0x643163214321)) = box21980_9_gram11_run0 := by decide +kernel

private theorem box21980_9_gram11_run : box21980_9_gram10_left.bind (run row21980Orientation.signs 3 0x643163214321) = box21980_9_gram11_run0 :=
  box21980_9_gram11_run0_eq

def box21980_9_gram11 : Tree 12 := .close 3 0x643163214321
private theorem box21980_9_gram11_checked : box21980_9_gram11.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box21980_9_gram11_run (by decide +kernel)

private def box21980_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram10_right.bind (run row21980Orientation.signs 8 0x63b9b352b251b641b1a5a15253213210))).map Grid.toRows)
private def box21980_9_gram12_run0 : Option (Grid 12) := box21980_9_gram12_run0Rows.map Grid.ofRows
private theorem box21980_9_gram12_run0_eq : (box21980_9_gram10_right.bind (run row21980Orientation.signs 8 0x63b9b352b251b641b1a5a15253213210)) = box21980_9_gram12_run0 := by decide +kernel

private theorem box21980_9_gram12_run : box21980_9_gram10_right.bind (run row21980Orientation.signs 8 0x63b9b352b251b641b1a5a15253213210) = box21980_9_gram12_run0 :=
  box21980_9_gram12_run0_eq

private def box21980_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram12_run0 0 0 1 6 (-104570007034881) false).map Grid.toRows)
private def box21980_9_gram12_left : Option (Grid 12) := box21980_9_gram12_leftRows.map Grid.ofRows
private theorem box21980_9_gram12_left_eq : splitChild? row21980Orientation.signs box21980_9_gram12_run0 0 0 1 6 (-104570007034881) false = box21980_9_gram12_left := by decide +kernel

private def box21980_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram12_run0 0 0 1 6 (-104570007034881) true).map Grid.toRows)
private def box21980_9_gram12_right : Option (Grid 12) := box21980_9_gram12_rightRows.map Grid.ofRows
private theorem box21980_9_gram12_right_eq : splitChild? row21980Orientation.signs box21980_9_gram12_run0 0 0 1 6 (-104570007034881) true = box21980_9_gram12_right := by decide +kernel

private def box21980_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram12_left.bind (run row21980Orientation.signs 32 0x61b9b1a5a152b641b4909460b096b4a5b1a5b065b6939163a2539043a382b352a152a342a14265328271546143614261532150219460426021606310b396b296b6939263924390437162653254324361406160316321946092607120631063b970624061b6416031))).map Grid.toRows)
private def box21980_9_gram13_run0 : Option (Grid 12) := box21980_9_gram13_run0Rows.map Grid.ofRows
private theorem box21980_9_gram13_run0_eq : (box21980_9_gram12_left.bind (run row21980Orientation.signs 32 0x61b9b1a5a152b641b4909460b096b4a5b1a5b065b6939163a2539043a382b352a152a342a14265328271546143614261532150219460426021606310b396b296b6939263924390437162653254324361406160316321946092607120631063b970624061b6416031)) = box21980_9_gram13_run0 := by decide +kernel

private def box21980_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram13_run0.bind (run row21980Orientation.signs 20 0x61b9b1a5a152b641b4909460b096b4a5b1a5b065b6939163a2539043a382b352a152a342a1426532))).map Grid.toRows)
private def box21980_9_gram13_run32 : Option (Grid 12) := box21980_9_gram13_run32Rows.map Grid.ofRows
private theorem box21980_9_gram13_run32_eq : (box21980_9_gram13_run0.bind (run row21980Orientation.signs 20 0x61b9b1a5a152b641b4909460b096b4a5b1a5b065b6939163a2539043a382b352a152a342a1426532)) = box21980_9_gram13_run32 := by decide +kernel

private theorem box21980_9_gram13_run : box21980_9_gram12_left.bind (run row21980Orientation.signs 52 0x61b9b1a5a152b641b4909460b096b4a5b1a5b065b6939163a2539043a382b352a152a342a14265328271546143614261532150219460426021606310b396b296b6939263924390437162653254324361406160316321946092607120631063b970624061b6416031) = box21980_9_gram13_run32 :=
  run_from_eq row21980Orientation.signs 32 20 0x61b9b1a5a152b641b4909460b096b4a5b1a5b065b6939163a2539043a382b352a152a342a14265328271546143614261532150219460426021606310b396b296b6939263924390437162653254324361406160316321946092607120631063b970624061b6416031 box21980_9_gram13_run0_eq (box21980_9_gram13_run32_eq)

def box21980_9_gram13 : Tree 12 := .close 52 0x61b9b1a5a152b641b4909460b096b4a5b1a5b065b6939163a2539043a382b352a152a342a14265328271546143614261532150219460426021606310b396b296b6939263924390437162653254324361406160316321946092607120631063b970624061b6416031
private theorem box21980_9_gram13_checked : box21980_9_gram13.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box21980_9_gram13_run (by decide +kernel)

private def box21980_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram12_right.bind (run row21980Orientation.signs 2 0x63216310))).map Grid.toRows)
private def box21980_9_gram14_run0 : Option (Grid 12) := box21980_9_gram14_run0Rows.map Grid.ofRows
private theorem box21980_9_gram14_run0_eq : (box21980_9_gram12_right.bind (run row21980Orientation.signs 2 0x63216310)) = box21980_9_gram14_run0 := by decide +kernel

private theorem box21980_9_gram14_run : box21980_9_gram12_right.bind (run row21980Orientation.signs 2 0x63216310) = box21980_9_gram14_run0 :=
  box21980_9_gram14_run0_eq

def box21980_9_gram14 : Tree 12 := .close 2 0x63216310
private theorem box21980_9_gram14_checked : box21980_9_gram14.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box21980_9_gram14_run (by decide +kernel)

def box21980_9_gram12 : Tree 12 := .split 8 0x63b9b352b251b641b1a5a15253213210 1 6 (-104570007034881) box21980_9_gram13 box21980_9_gram14
private theorem box21980_9_gram12_checked : box21980_9_gram12.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box21980_9_gram12_run box21980_9_gram12_left_eq box21980_9_gram12_right_eq box21980_9_gram13_checked box21980_9_gram14_checked

def box21980_9_gram10 : Tree 12 := .split 1 0x6310 1 2 (70784755448608) box21980_9_gram11 box21980_9_gram12
private theorem box21980_9_gram10_checked : box21980_9_gram10.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box21980_9_gram10_run box21980_9_gram10_left_eq box21980_9_gram10_right_eq box21980_9_gram11_checked box21980_9_gram12_checked

def box21980_9_gram4 : Tree 12 := .split 0 0x0 1 6 (-113234656540483) box21980_9_gram5 box21980_9_gram10
private theorem box21980_9_gram4_checked : box21980_9_gram4.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box21980_9_gram4_run box21980_9_gram4_left_eq box21980_9_gram4_right_eq box21980_9_gram5_checked box21980_9_gram10_checked

def box21980_9_gram2 : Tree 12 := .split 19 0x63b9b1a52153b352a1527032b251b64153213210b1a52153a152532132102153a14232515321 1 6 (-130563955551688) box21980_9_gram3 box21980_9_gram4
private theorem box21980_9_gram2_checked : box21980_9_gram2.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box21980_9_gram2_run box21980_9_gram2_left_eq box21980_9_gram2_right_eq box21980_9_gram3_checked box21980_9_gram4_checked

private def box21980_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram1_right.bind (run row21980Orientation.signs 7 0x7032321054324321502121303210))).map Grid.toRows)
private def box21980_9_gram15_run0 : Option (Grid 12) := box21980_9_gram15_run0Rows.map Grid.ofRows
private theorem box21980_9_gram15_run0_eq : (box21980_9_gram1_right.bind (run row21980Orientation.signs 7 0x7032321054324321502121303210)) = box21980_9_gram15_run0 := by decide +kernel

private theorem box21980_9_gram15_run : box21980_9_gram1_right.bind (run row21980Orientation.signs 7 0x7032321054324321502121303210) = box21980_9_gram15_run0 :=
  box21980_9_gram15_run0_eq

private def box21980_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram15_run0 0 0 1 6 (-124854558769514) false).map Grid.toRows)
private def box21980_9_gram15_left : Option (Grid 12) := box21980_9_gram15_leftRows.map Grid.ofRows
private theorem box21980_9_gram15_left_eq : splitChild? row21980Orientation.signs box21980_9_gram15_run0 0 0 1 6 (-124854558769514) false = box21980_9_gram15_left := by decide +kernel

private def box21980_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram15_run0 0 0 1 6 (-124854558769514) true).map Grid.toRows)
private def box21980_9_gram15_right : Option (Grid 12) := box21980_9_gram15_rightRows.map Grid.ofRows
private theorem box21980_9_gram15_right_eq : splitChild? row21980Orientation.signs box21980_9_gram15_run0 0 0 1 6 (-124854558769514) true = box21980_9_gram15_right := by decide +kernel

private def box21980_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram15_left.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_9_gram16_run0 : Option (Grid 12) := box21980_9_gram16_run0Rows.map Grid.ofRows
private theorem box21980_9_gram16_run0_eq : (box21980_9_gram15_left.bind (run row21980Orientation.signs 1 0x6021)) = box21980_9_gram16_run0 := by decide +kernel

private theorem box21980_9_gram16_run : box21980_9_gram15_left.bind (run row21980Orientation.signs 1 0x6021) = box21980_9_gram16_run0 :=
  box21980_9_gram16_run0_eq

def box21980_9_gram16 : Tree 12 := .close 1 0x6021
private theorem box21980_9_gram16_checked : box21980_9_gram16.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box21980_9_gram16_run (by decide +kernel)

private theorem box21980_9_gram17_run : box21980_9_gram15_right.bind (run row21980Orientation.signs 0 0x0) = box21980_9_gram15_right :=
  run_from_zero row21980Orientation.signs 0 box21980_9_gram15_right

private def box21980_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram15_right 0 0 1 6 (-110379958149396) false).map Grid.toRows)
private def box21980_9_gram17_left : Option (Grid 12) := box21980_9_gram17_leftRows.map Grid.ofRows
private theorem box21980_9_gram17_left_eq : splitChild? row21980Orientation.signs box21980_9_gram15_right 0 0 1 6 (-110379958149396) false = box21980_9_gram17_left := by decide +kernel

private def box21980_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram15_right 0 0 1 6 (-110379958149396) true).map Grid.toRows)
private def box21980_9_gram17_right : Option (Grid 12) := box21980_9_gram17_rightRows.map Grid.ofRows
private theorem box21980_9_gram17_right_eq : splitChild? row21980Orientation.signs box21980_9_gram15_right 0 0 1 6 (-110379958149396) true = box21980_9_gram17_right := by decide +kernel

private def box21980_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram17_left.bind (run row21980Orientation.signs 5 0x7164742040515461b641))).map Grid.toRows)
private def box21980_9_gram18_run0 : Option (Grid 12) := box21980_9_gram18_run0Rows.map Grid.ofRows
private theorem box21980_9_gram18_run0_eq : (box21980_9_gram17_left.bind (run row21980Orientation.signs 5 0x7164742040515461b641)) = box21980_9_gram18_run0 := by decide +kernel

private theorem box21980_9_gram18_run : box21980_9_gram17_left.bind (run row21980Orientation.signs 5 0x7164742040515461b641) = box21980_9_gram18_run0 :=
  box21980_9_gram18_run0_eq

private def box21980_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram18_run0 0 0 1 2 (95883614725095) false).map Grid.toRows)
private def box21980_9_gram18_left : Option (Grid 12) := box21980_9_gram18_leftRows.map Grid.ofRows
private theorem box21980_9_gram18_left_eq : splitChild? row21980Orientation.signs box21980_9_gram18_run0 0 0 1 2 (95883614725095) false = box21980_9_gram18_left := by decide +kernel

private def box21980_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram18_run0 0 0 1 2 (95883614725095) true).map Grid.toRows)
private def box21980_9_gram18_right : Option (Grid 12) := box21980_9_gram18_rightRows.map Grid.ofRows
private theorem box21980_9_gram18_right_eq : splitChild? row21980Orientation.signs box21980_9_gram18_run0 0 0 1 2 (95883614725095) true = box21980_9_gram18_right := by decide +kernel

private def box21980_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram18_left.bind (run row21980Orientation.signs 32 0xb5a4b490946054bab065b0949043653243614051543194b0b690b490946063b9b065b0949043b3526532436194b0b6909460b21063b9b065b0949043b35265324361b641b690946063b9b296b096b1a5a165926392439043b35265324361b251b6416031b0219460923063b9b1a5a1659043b35265324361b251b6416031946063b9b1a56072b352a152b052a14240516541b24154216321532143217021502171203210))).map Grid.toRows)
private def box21980_9_gram19_run0 : Option (Grid 12) := box21980_9_gram19_run0Rows.map Grid.ofRows
private theorem box21980_9_gram19_run0_eq : (box21980_9_gram18_left.bind (run row21980Orientation.signs 32 0xb5a4b490946054bab065b0949043653243614051543194b0b690b490946063b9b065b0949043b3526532436194b0b6909460b21063b9b065b0949043b35265324361b641b690946063b9b296b096b1a5a165926392439043b35265324361b251b6416031b0219460923063b9b1a5a1659043b35265324361b251b6416031946063b9b1a56072b352a152b052a14240516541b24154216321532143217021502171203210)) = box21980_9_gram19_run0 := by decide +kernel

private def box21980_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram19_run0.bind (run row21980Orientation.signs 32 0xb5a4b490946054bab065b0949043653243614051543194b0b690b490946063b9b065b0949043b3526532436194b0b6909460b21063b9b065b0949043b35265324361b641b690946063b9b296b096b1a5a165926392439043b35265324361b251b6416031))).map Grid.toRows)
private def box21980_9_gram19_run32 : Option (Grid 12) := box21980_9_gram19_run32Rows.map Grid.ofRows
private theorem box21980_9_gram19_run32_eq : (box21980_9_gram19_run0.bind (run row21980Orientation.signs 32 0xb5a4b490946054bab065b0949043653243614051543194b0b690b490946063b9b065b0949043b3526532436194b0b6909460b21063b9b065b0949043b35265324361b641b690946063b9b296b096b1a5a165926392439043b35265324361b251b6416031)) = box21980_9_gram19_run32 := by decide +kernel

private def box21980_9_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram19_run32.bind (run row21980Orientation.signs 18 0xb5a4b490946054bab065b0949043653243614051543194b0b690b490946063b9b065b094))).map Grid.toRows)
private def box21980_9_gram19_run64 : Option (Grid 12) := box21980_9_gram19_run64Rows.map Grid.ofRows
private theorem box21980_9_gram19_run64_eq : (box21980_9_gram19_run32.bind (run row21980Orientation.signs 18 0xb5a4b490946054bab065b0949043653243614051543194b0b690b490946063b9b065b094)) = box21980_9_gram19_run64 := by decide +kernel

private theorem box21980_9_gram19_run : box21980_9_gram18_left.bind (run row21980Orientation.signs 82 0xb5a4b490946054bab065b0949043653243614051543194b0b690b490946063b9b065b0949043b3526532436194b0b6909460b21063b9b065b0949043b35265324361b641b690946063b9b296b096b1a5a165926392439043b35265324361b251b6416031b0219460923063b9b1a5a1659043b35265324361b251b6416031946063b9b1a56072b352a152b052a14240516541b24154216321532143217021502171203210) = box21980_9_gram19_run64 :=
  run_from_eq row21980Orientation.signs 32 50 0xb5a4b490946054bab065b0949043653243614051543194b0b690b490946063b9b065b0949043b3526532436194b0b6909460b21063b9b065b0949043b35265324361b641b690946063b9b296b096b1a5a165926392439043b35265324361b251b6416031b0219460923063b9b1a5a1659043b35265324361b251b6416031946063b9b1a56072b352a152b052a14240516541b24154216321532143217021502171203210 box21980_9_gram19_run0_eq (run_from_eq row21980Orientation.signs 32 18 0xb5a4b490946054bab065b0949043653243614051543194b0b690b490946063b9b065b0949043b3526532436194b0b6909460b21063b9b065b0949043b35265324361b641b690946063b9b296b096b1a5a165926392439043b35265324361b251b6416031 box21980_9_gram19_run32_eq (box21980_9_gram19_run64_eq))

def box21980_9_gram19 : Tree 12 := .close 82 0xb5a4b490946054bab065b0949043653243614051543194b0b690b490946063b9b065b0949043b3526532436194b0b6909460b21063b9b065b0949043b35265324361b641b690946063b9b296b096b1a5a165926392439043b35265324361b251b6416031b0219460923063b9b1a5a1659043b35265324361b251b6416031946063b9b1a56072b352a152b052a14240516541b24154216321532143217021502171203210
private theorem box21980_9_gram19_checked : box21980_9_gram19.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box21980_9_gram19_run (by decide +kernel)

private def box21980_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram18_right.bind (run row21980Orientation.signs 1 0x6021))).map Grid.toRows)
private def box21980_9_gram20_run0 : Option (Grid 12) := box21980_9_gram20_run0Rows.map Grid.ofRows
private theorem box21980_9_gram20_run0_eq : (box21980_9_gram18_right.bind (run row21980Orientation.signs 1 0x6021)) = box21980_9_gram20_run0 := by decide +kernel

private theorem box21980_9_gram20_run : box21980_9_gram18_right.bind (run row21980Orientation.signs 1 0x6021) = box21980_9_gram20_run0 :=
  box21980_9_gram20_run0_eq

def box21980_9_gram20 : Tree 12 := .close 1 0x6021
private theorem box21980_9_gram20_checked : box21980_9_gram20.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box21980_9_gram20_run (by decide +kernel)

def box21980_9_gram18 : Tree 12 := .split 5 0x7164742040515461b641 1 2 (95883614725095) box21980_9_gram19 box21980_9_gram20
private theorem box21980_9_gram18_checked : box21980_9_gram18.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box21980_9_gram18_run box21980_9_gram18_left_eq box21980_9_gram18_right_eq box21980_9_gram19_checked box21980_9_gram20_checked

private def box21980_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram17_right.bind (run row21980Orientation.signs 3 0x742040515461))).map Grid.toRows)
private def box21980_9_gram21_run0 : Option (Grid 12) := box21980_9_gram21_run0Rows.map Grid.ofRows
private theorem box21980_9_gram21_run0_eq : (box21980_9_gram17_right.bind (run row21980Orientation.signs 3 0x742040515461)) = box21980_9_gram21_run0 := by decide +kernel

private theorem box21980_9_gram21_run : box21980_9_gram17_right.bind (run row21980Orientation.signs 3 0x742040515461) = box21980_9_gram21_run0 :=
  box21980_9_gram21_run0_eq

private def box21980_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram21_run0 0 0 1 2 (95883614725095) false).map Grid.toRows)
private def box21980_9_gram21_left : Option (Grid 12) := box21980_9_gram21_leftRows.map Grid.ofRows
private theorem box21980_9_gram21_left_eq : splitChild? row21980Orientation.signs box21980_9_gram21_run0 0 0 1 2 (95883614725095) false = box21980_9_gram21_left := by decide +kernel

private def box21980_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram21_run0 0 0 1 2 (95883614725095) true).map Grid.toRows)
private def box21980_9_gram21_right : Option (Grid 12) := box21980_9_gram21_rightRows.map Grid.ofRows
private theorem box21980_9_gram21_right_eq : splitChild? row21980Orientation.signs box21980_9_gram21_run0 0 0 1 2 (95883614725095) true = box21980_9_gram21_right := by decide +kernel

private def box21980_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram21_left.bind (run row21980Orientation.signs 20 0x90439460603163b9b352b251b6414321b021b1a5a152b052a14240516541b2415421532150213210))).map Grid.toRows)
private def box21980_9_gram22_run0 : Option (Grid 12) := box21980_9_gram22_run0Rows.map Grid.ofRows
private theorem box21980_9_gram22_run0_eq : (box21980_9_gram21_left.bind (run row21980Orientation.signs 20 0x90439460603163b9b352b251b6414321b021b1a5a152b052a14240516541b2415421532150213210)) = box21980_9_gram22_run0 := by decide +kernel

private theorem box21980_9_gram22_run : box21980_9_gram21_left.bind (run row21980Orientation.signs 20 0x90439460603163b9b352b251b6414321b021b1a5a152b052a14240516541b2415421532150213210) = box21980_9_gram22_run0 :=
  box21980_9_gram22_run0_eq

private def box21980_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram22_run0 0 0 1 6 (-103142657839337) false).map Grid.toRows)
private def box21980_9_gram22_left : Option (Grid 12) := box21980_9_gram22_leftRows.map Grid.ofRows
private theorem box21980_9_gram22_left_eq : splitChild? row21980Orientation.signs box21980_9_gram22_run0 0 0 1 6 (-103142657839337) false = box21980_9_gram22_left := by decide +kernel

private def box21980_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram22_run0 0 0 1 6 (-103142657839337) true).map Grid.toRows)
private def box21980_9_gram22_right : Option (Grid 12) := box21980_9_gram22_rightRows.map Grid.ofRows
private theorem box21980_9_gram22_right_eq : splitChild? row21980Orientation.signs box21980_9_gram22_run0 0 0 1 6 (-103142657839337) true = box21980_9_gram22_right := by decide +kernel

private def box21980_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram22_left.bind (run row21980Orientation.signs 32 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b35265324361603194b0b6909460b6406310b21063b9b065b0949043b352653243616031b6909460b240631063b9b096904343614051b64160319460631063b9b4a5904354614361b641603194606310))).map Grid.toRows)
private def box21980_9_gram23_run0 : Option (Grid 12) := box21980_9_gram23_run0Rows.map Grid.ofRows
private theorem box21980_9_gram23_run0_eq : (box21980_9_gram22_left.bind (run row21980Orientation.signs 32 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b35265324361603194b0b6909460b6406310b21063b9b065b0949043b352653243616031b6909460b240631063b9b096904343614051b64160319460631063b9b4a5904354614361b641603194606310)) = box21980_9_gram23_run0 := by decide +kernel

private def box21980_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram23_run0.bind (run row21980Orientation.signs 23 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b35265324361603194b0b6909460b640))).map Grid.toRows)
private def box21980_9_gram23_run32 : Option (Grid 12) := box21980_9_gram23_run32Rows.map Grid.ofRows
private theorem box21980_9_gram23_run32_eq : (box21980_9_gram23_run0.bind (run row21980Orientation.signs 23 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b35265324361603194b0b6909460b640)) = box21980_9_gram23_run32 := by decide +kernel

private theorem box21980_9_gram23_run : box21980_9_gram22_left.bind (run row21980Orientation.signs 55 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b35265324361603194b0b6909460b6406310b21063b9b065b0949043b352653243616031b6909460b240631063b9b096904343614051b64160319460631063b9b4a5904354614361b641603194606310) = box21980_9_gram23_run32 :=
  run_from_eq row21980Orientation.signs 32 23 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b35265324361603194b0b6909460b6406310b21063b9b065b0949043b352653243616031b6909460b240631063b9b096904343614051b64160319460631063b9b4a5904354614361b641603194606310 box21980_9_gram23_run0_eq (box21980_9_gram23_run32_eq)

def box21980_9_gram23 : Tree 12 := .close 55 0x63b5b365b3946532436194b0b690b4909460b640631063b9b065b0949043b35265324361603194b0b6909460b6406310b21063b9b065b0949043b352653243616031b6909460b240631063b9b096904343614051b64160319460631063b9b4a5904354614361b641603194606310
private theorem box21980_9_gram23_checked : box21980_9_gram23.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box21980_9_gram23_run (by decide +kernel)

private def box21980_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram22_right.bind (run row21980Orientation.signs 17 0x20616031632163b9b352b640b240b0949460b0969043436140519460631054616031))).map Grid.toRows)
private def box21980_9_gram24_run0 : Option (Grid 12) := box21980_9_gram24_run0Rows.map Grid.ofRows
private theorem box21980_9_gram24_run0_eq : (box21980_9_gram22_right.bind (run row21980Orientation.signs 17 0x20616031632163b9b352b640b240b0949460b0969043436140519460631054616031)) = box21980_9_gram24_run0 := by decide +kernel

private theorem box21980_9_gram24_run : box21980_9_gram22_right.bind (run row21980Orientation.signs 17 0x20616031632163b9b352b640b240b0949460b0969043436140519460631054616031) = box21980_9_gram24_run0 :=
  box21980_9_gram24_run0_eq

def box21980_9_gram24 : Tree 12 := .close 17 0x20616031632163b9b352b640b240b0949460b0969043436140519460631054616031
private theorem box21980_9_gram24_checked : box21980_9_gram24.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box21980_9_gram24_run (by decide +kernel)

def box21980_9_gram22 : Tree 12 := .split 20 0x90439460603163b9b352b251b6414321b021b1a5a152b052a14240516541b2415421532150213210 1 6 (-103142657839337) box21980_9_gram23 box21980_9_gram24
private theorem box21980_9_gram22_checked : box21980_9_gram22.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box21980_9_gram22_run box21980_9_gram22_left_eq box21980_9_gram22_right_eq box21980_9_gram23_checked box21980_9_gram24_checked

private def box21980_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram21_right.bind (run row21980Orientation.signs 30 0xa13271325321502194607120321063726072b352b2514051542121303210738575327032532150219230213032107385213032106541532121303210))).map Grid.toRows)
private def box21980_9_gram25_run0 : Option (Grid 12) := box21980_9_gram25_run0Rows.map Grid.ofRows
private theorem box21980_9_gram25_run0_eq : (box21980_9_gram21_right.bind (run row21980Orientation.signs 30 0xa13271325321502194607120321063726072b352b2514051542121303210738575327032532150219230213032107385213032106541532121303210)) = box21980_9_gram25_run0 := by decide +kernel

private theorem box21980_9_gram25_run : box21980_9_gram21_right.bind (run row21980Orientation.signs 30 0xa13271325321502194607120321063726072b352b2514051542121303210738575327032532150219230213032107385213032106541532121303210) = box21980_9_gram25_run0 :=
  box21980_9_gram25_run0_eq

private def box21980_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram25_run0 0 0 1 6 (-103142657839337) false).map Grid.toRows)
private def box21980_9_gram25_left : Option (Grid 12) := box21980_9_gram25_leftRows.map Grid.ofRows
private theorem box21980_9_gram25_left_eq : splitChild? row21980Orientation.signs box21980_9_gram25_run0 0 0 1 6 (-103142657839337) false = box21980_9_gram25_left := by decide +kernel

private def box21980_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_9_gram25_run0 0 0 1 6 (-103142657839337) true).map Grid.toRows)
private def box21980_9_gram25_right : Option (Grid 12) := box21980_9_gram25_rightRows.map Grid.ofRows
private theorem box21980_9_gram25_right_eq : splitChild? row21980Orientation.signs box21980_9_gram25_run0 0 0 1 6 (-103142657839337) true = box21980_9_gram25_right := by decide +kernel

private def box21980_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram25_left.bind (run row21980Orientation.signs 32 0xb064b693b352405154b0b4909460b21063b9b396b4a5b1a5a165b065b094b6939043b35265325432436194b09460b640b24063b9b396b096b065b6939043b352b052653243614051b6416031946063b9b296b4a592439043546143614261b64160316321))).map Grid.toRows)
private def box21980_9_gram26_run0 : Option (Grid 12) := box21980_9_gram26_run0Rows.map Grid.ofRows
private theorem box21980_9_gram26_run0_eq : (box21980_9_gram25_left.bind (run row21980Orientation.signs 32 0xb064b693b352405154b0b4909460b21063b9b396b4a5b1a5a165b065b094b6939043b35265325432436194b09460b640b24063b9b396b096b065b6939043b352b052653243614051b6416031946063b9b296b4a592439043546143614261b64160316321)) = box21980_9_gram26_run0 := by decide +kernel

private def box21980_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram26_run0.bind (run row21980Orientation.signs 18 0xb064b693b352405154b0b4909460b21063b9b396b4a5b1a5a165b065b094b6939043b352))).map Grid.toRows)
private def box21980_9_gram26_run32 : Option (Grid 12) := box21980_9_gram26_run32Rows.map Grid.ofRows
private theorem box21980_9_gram26_run32_eq : (box21980_9_gram26_run0.bind (run row21980Orientation.signs 18 0xb064b693b352405154b0b4909460b21063b9b396b4a5b1a5a165b065b094b6939043b352)) = box21980_9_gram26_run32 := by decide +kernel

private theorem box21980_9_gram26_run : box21980_9_gram25_left.bind (run row21980Orientation.signs 50 0xb064b693b352405154b0b4909460b21063b9b396b4a5b1a5a165b065b094b6939043b35265325432436194b09460b640b24063b9b396b096b065b6939043b352b052653243614051b6416031946063b9b296b4a592439043546143614261b64160316321) = box21980_9_gram26_run32 :=
  run_from_eq row21980Orientation.signs 32 18 0xb064b693b352405154b0b4909460b21063b9b396b4a5b1a5a165b065b094b6939043b35265325432436194b09460b640b24063b9b396b096b065b6939043b352b052653243614051b6416031946063b9b296b4a592439043546143614261b64160316321 box21980_9_gram26_run0_eq (box21980_9_gram26_run32_eq)

def box21980_9_gram26 : Tree 12 := .close 50 0xb064b693b352405154b0b4909460b21063b9b396b4a5b1a5a165b065b094b6939043b35265325432436194b09460b640b24063b9b396b096b065b6939043b352b052653243614051b6416031946063b9b296b4a592439043546143614261b64160316321
private theorem box21980_9_gram26_checked : box21980_9_gram26.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box21980_9_gram26_run (by decide +kernel)

private def box21980_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram25_right.bind (run row21980Orientation.signs 32 0x316063b9b352b640b210b094904394b09460b096b06590434361b69094606310b0659043653243616031b690946063b9b096b6939043b352b0524361b251b64194606310b4a5b1a59043a14243614051603154219460631063b942767461b6416031))).map Grid.toRows)
private def box21980_9_gram27_run0 : Option (Grid 12) := box21980_9_gram27_run0Rows.map Grid.ofRows
private theorem box21980_9_gram27_run0_eq : (box21980_9_gram25_right.bind (run row21980Orientation.signs 32 0x316063b9b352b640b210b094904394b09460b096b06590434361b69094606310b0659043653243616031b690946063b9b096b6939043b352b0524361b251b64194606310b4a5b1a59043a14243614051603154219460631063b942767461b6416031)) = box21980_9_gram27_run0 := by decide +kernel

private def box21980_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_9_gram27_run0.bind (run row21980Orientation.signs 17 0x316063b9b352b640b210b094904394b09460b096b06590434361b69094606310b065))).map Grid.toRows)
private def box21980_9_gram27_run32 : Option (Grid 12) := box21980_9_gram27_run32Rows.map Grid.ofRows
private theorem box21980_9_gram27_run32_eq : (box21980_9_gram27_run0.bind (run row21980Orientation.signs 17 0x316063b9b352b640b210b094904394b09460b096b06590434361b69094606310b065)) = box21980_9_gram27_run32 := by decide +kernel

private theorem box21980_9_gram27_run : box21980_9_gram25_right.bind (run row21980Orientation.signs 49 0x316063b9b352b640b210b094904394b09460b096b06590434361b69094606310b0659043653243616031b690946063b9b096b6939043b352b0524361b251b64194606310b4a5b1a59043a14243614051603154219460631063b942767461b6416031) = box21980_9_gram27_run32 :=
  run_from_eq row21980Orientation.signs 32 17 0x316063b9b352b640b210b094904394b09460b096b06590434361b69094606310b0659043653243616031b690946063b9b096b6939043b352b0524361b251b64194606310b4a5b1a59043a14243614051603154219460631063b942767461b6416031 box21980_9_gram27_run0_eq (box21980_9_gram27_run32_eq)

def box21980_9_gram27 : Tree 12 := .close 49 0x316063b9b352b640b210b094904394b09460b096b06590434361b69094606310b0659043653243616031b690946063b9b096b6939043b352b0524361b251b64194606310b4a5b1a59043a14243614051603154219460631063b942767461b6416031
private theorem box21980_9_gram27_checked : box21980_9_gram27.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box21980_9_gram27_run (by decide +kernel)

def box21980_9_gram25 : Tree 12 := .split 30 0xa13271325321502194607120321063726072b352b2514051542121303210738575327032532150219230213032107385213032106541532121303210 1 6 (-103142657839337) box21980_9_gram26 box21980_9_gram27
private theorem box21980_9_gram25_checked : box21980_9_gram25.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box21980_9_gram25_run box21980_9_gram25_left_eq box21980_9_gram25_right_eq box21980_9_gram26_checked box21980_9_gram27_checked

def box21980_9_gram21 : Tree 12 := .split 3 0x742040515461 1 2 (95883614725095) box21980_9_gram22 box21980_9_gram25
private theorem box21980_9_gram21_checked : box21980_9_gram21.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box21980_9_gram21_run box21980_9_gram21_left_eq box21980_9_gram21_right_eq box21980_9_gram22_checked box21980_9_gram25_checked

def box21980_9_gram17 : Tree 12 := .split 0 0x0 1 6 (-110379958149396) box21980_9_gram18 box21980_9_gram21
private theorem box21980_9_gram17_checked : box21980_9_gram17.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box21980_9_gram17_run box21980_9_gram17_left_eq box21980_9_gram17_right_eq box21980_9_gram18_checked box21980_9_gram21_checked

def box21980_9_gram15 : Tree 12 := .split 7 0x7032321054324321502121303210 1 6 (-124854558769514) box21980_9_gram16 box21980_9_gram17
private theorem box21980_9_gram15_checked : box21980_9_gram15.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box21980_9_gram15_run box21980_9_gram15_left_eq box21980_9_gram15_right_eq box21980_9_gram16_checked box21980_9_gram17_checked

def box21980_9_gram1 : Tree 12 := .split 7 0x2130321021532130321021533210 1 2 (85844007677182) box21980_9_gram2 box21980_9_gram15
theorem box21980_9_gram1_checked : box21980_9_gram1.checkToFrom row21980Orientation.signs (fun _ => false) box21980_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box21980_9_gram1_run box21980_9_gram1_left_eq box21980_9_gram1_right_eq box21980_9_gram2_checked box21980_9_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

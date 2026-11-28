module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram342_left.bind (run row17503Orientation.signs 8 0x82a5a28591a4a980904182a5a28591a4408184a582a5a985a285))).map Grid.toRows)
private def box17503_3_gram343_run0 : Option (Grid 11) := box17503_3_gram343_run0Rows.map Grid.ofRows
private theorem box17503_3_gram343_run0_eq : (box17503_3_gram342_left.bind (run row17503Orientation.signs 8 0x82a5a28591a4a980904182a5a28591a4408184a582a5a985a285)) = box17503_3_gram343_run0 := by decide +kernel

private def box17503_3_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram343_run0.bind (run row17503Orientation.signs 5 0x82a5a28591a4a9809041))).map Grid.toRows)
private def box17503_3_gram343_run8 : Option (Grid 11) := box17503_3_gram343_run8Rows.map Grid.ofRows
private theorem box17503_3_gram343_run8_eq : (box17503_3_gram343_run0.bind (run row17503Orientation.signs 5 0x82a5a28591a4a9809041)) = box17503_3_gram343_run8 := by decide +kernel

private theorem box17503_3_gram343_run : box17503_3_gram342_left.bind (run row17503Orientation.signs 13 0x82a5a28591a4a980904182a5a28591a4408184a582a5a985a285) = box17503_3_gram343_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a5a28591a4a980904182a5a28591a4408184a582a5a985a285 box17503_3_gram343_run0_eq (box17503_3_gram343_run8_eq)

private def box17503_3_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram343_run8 0 0 1 8 (46575634123925) false).map Grid.toRows)
private def box17503_3_gram343_left : Option (Grid 11) := box17503_3_gram343_leftRows.map Grid.ofRows
private theorem box17503_3_gram343_left_eq : splitChild? row17503Orientation.signs box17503_3_gram343_run8 0 0 1 8 (46575634123925) false = box17503_3_gram343_left := by decide +kernel

private def box17503_3_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram343_run8 0 0 1 8 (46575634123925) true).map Grid.toRows)
private def box17503_3_gram343_right : Option (Grid 11) := box17503_3_gram343_rightRows.map Grid.ofRows
private theorem box17503_3_gram343_right_eq : splitChild? row17503Orientation.signs box17503_3_gram343_run8 0 0 1 8 (46575634123925) true = box17503_3_gram343_right := by decide +kernel

private def box17503_3_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram343_left.bind (run row17503Orientation.signs 8 0xa98061203210728190817081904187312180))).map Grid.toRows)
private def box17503_3_gram344_run0 : Option (Grid 11) := box17503_3_gram344_run0Rows.map Grid.ofRows
private theorem box17503_3_gram344_run0_eq : (box17503_3_gram343_left.bind (run row17503Orientation.signs 8 0xa98061203210728190817081904187312180)) = box17503_3_gram344_run0 := by decide +kernel

private def box17503_3_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram344_run0.bind (run row17503Orientation.signs 1 0xa980))).map Grid.toRows)
private def box17503_3_gram344_run8 : Option (Grid 11) := box17503_3_gram344_run8Rows.map Grid.ofRows
private theorem box17503_3_gram344_run8_eq : (box17503_3_gram344_run0.bind (run row17503Orientation.signs 1 0xa980)) = box17503_3_gram344_run8 := by decide +kernel

private theorem box17503_3_gram344_run : box17503_3_gram343_left.bind (run row17503Orientation.signs 9 0xa98061203210728190817081904187312180) = box17503_3_gram344_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa98061203210728190817081904187312180 box17503_3_gram344_run0_eq (box17503_3_gram344_run8_eq)

private def box17503_3_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram344_run8 0 0 1 10 (170209619367749) false).map Grid.toRows)
private def box17503_3_gram344_left : Option (Grid 11) := box17503_3_gram344_leftRows.map Grid.ofRows
private theorem box17503_3_gram344_left_eq : splitChild? row17503Orientation.signs box17503_3_gram344_run8 0 0 1 10 (170209619367749) false = box17503_3_gram344_left := by decide +kernel

private def box17503_3_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram344_run8 0 0 1 10 (170209619367749) true).map Grid.toRows)
private def box17503_3_gram344_right : Option (Grid 11) := box17503_3_gram344_rightRows.map Grid.ofRows
private theorem box17503_3_gram344_right_eq : splitChild? row17503Orientation.signs box17503_3_gram344_run8 0 0 1 10 (170209619367749) true = box17503_3_gram344_right := by decide +kernel

private def box17503_3_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram344_left.bind (run row17503Orientation.signs 8 0x408184314310408184314310906290816081408192718431431040818671843143109781408184314310619440818431431091a440818431431040818431431040818431431040818431431092a14081a071))).map Grid.toRows)
private def box17503_3_gram345_run0 : Option (Grid 11) := box17503_3_gram345_run0Rows.map Grid.ofRows
private theorem box17503_3_gram345_run0_eq : (box17503_3_gram344_left.bind (run row17503Orientation.signs 8 0x408184314310408184314310906290816081408192718431431040818671843143109781408184314310619440818431431091a440818431431040818431431040818431431040818431431092a14081a071)) = box17503_3_gram345_run0 := by decide +kernel

private def box17503_3_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram345_run0.bind (run row17503Orientation.signs 8 0x408184314310408184314310906290816081408192718431431040818671843143109781408184314310619440818431431091a44081843143104081843143104081))).map Grid.toRows)
private def box17503_3_gram345_run8 : Option (Grid 11) := box17503_3_gram345_run8Rows.map Grid.ofRows
private theorem box17503_3_gram345_run8_eq : (box17503_3_gram345_run0.bind (run row17503Orientation.signs 8 0x408184314310408184314310906290816081408192718431431040818671843143109781408184314310619440818431431091a44081843143104081843143104081)) = box17503_3_gram345_run8 := by decide +kernel

private def box17503_3_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram345_run8.bind (run row17503Orientation.signs 8 0x4081843143104081843143109062908160814081927184314310408186718431431097814081843143106194408184314310))).map Grid.toRows)
private def box17503_3_gram345_run16 : Option (Grid 11) := box17503_3_gram345_run16Rows.map Grid.ofRows
private theorem box17503_3_gram345_run16_eq : (box17503_3_gram345_run8.bind (run row17503Orientation.signs 8 0x4081843143104081843143109062908160814081927184314310408186718431431097814081843143106194408184314310)) = box17503_3_gram345_run16 := by decide +kernel

private def box17503_3_gram345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram345_run16.bind (run row17503Orientation.signs 8 0x40818431431040818431431090629081608140819271843143104081867184314310))).map Grid.toRows)
private def box17503_3_gram345_run24 : Option (Grid 11) := box17503_3_gram345_run24Rows.map Grid.ofRows
private theorem box17503_3_gram345_run24_eq : (box17503_3_gram345_run16.bind (run row17503Orientation.signs 8 0x40818431431040818431431090629081608140819271843143104081867184314310)) = box17503_3_gram345_run24 := by decide +kernel

private def box17503_3_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram345_run24.bind (run row17503Orientation.signs 8 0x408184314310408184314310906290816081))).map Grid.toRows)
private def box17503_3_gram345_run32 : Option (Grid 11) := box17503_3_gram345_run32Rows.map Grid.ofRows
private theorem box17503_3_gram345_run32_eq : (box17503_3_gram345_run24.bind (run row17503Orientation.signs 8 0x408184314310408184314310906290816081)) = box17503_3_gram345_run32 := by decide +kernel

private def box17503_3_gram345_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram345_run32.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_3_gram345_run40 : Option (Grid 11) := box17503_3_gram345_run40Rows.map Grid.ofRows
private theorem box17503_3_gram345_run40_eq : (box17503_3_gram345_run32.bind (run row17503Orientation.signs 1 0x4081)) = box17503_3_gram345_run40 := by decide +kernel

private theorem box17503_3_gram345_run : box17503_3_gram344_left.bind (run row17503Orientation.signs 41 0x408184314310408184314310906290816081408192718431431040818671843143109781408184314310619440818431431091a440818431431040818431431040818431431040818431431092a14081a071) = box17503_3_gram345_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x408184314310408184314310906290816081408192718431431040818671843143109781408184314310619440818431431091a440818431431040818431431040818431431040818431431092a14081a071 box17503_3_gram345_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x408184314310408184314310906290816081408192718431431040818671843143109781408184314310619440818431431091a44081843143104081843143104081 box17503_3_gram345_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x4081843143104081843143109062908160814081927184314310408186718431431097814081843143106194408184314310 box17503_3_gram345_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x40818431431040818431431090629081608140819271843143104081867184314310 box17503_3_gram345_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x408184314310408184314310906290816081 box17503_3_gram345_run32_eq (box17503_3_gram345_run40_eq)))))

private def box17503_3_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram345_run40 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram345_left : Option (Grid 11) := box17503_3_gram345_leftRows.map Grid.ofRows
private theorem box17503_3_gram345_left_eq : splitChild? row17503Orientation.signs box17503_3_gram345_run40 0 0 8 10 (-170209619367750) false = box17503_3_gram345_left := by decide +kernel

private def box17503_3_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram345_run40 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram345_right : Option (Grid 11) := box17503_3_gram345_rightRows.map Grid.ofRows
private theorem box17503_3_gram345_right_eq : splitChild? row17503Orientation.signs box17503_3_gram345_run40 0 0 8 10 (-170209619367750) true = box17503_3_gram345_right := by decide +kernel

private def box17503_3_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram345_left.bind (run row17503Orientation.signs 8 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a461946084906240818671927184a0a9804280918064206194608490629781428190814081927184a0421091a4608484a1408184a0a980))).map Grid.toRows)
private def box17503_3_gram346_run0 : Option (Grid 11) := box17503_3_gram346_run0Rows.map Grid.ofRows
private theorem box17503_3_gram346_run0_eq : (box17503_3_gram345_left.bind (run row17503Orientation.signs 8 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a461946084906240818671927184a0a9804280918064206194608490629781428190814081927184a0421091a4608484a1408184a0a980)) = box17503_3_gram346_run0 := by decide +kernel

private def box17503_3_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram346_run0.bind (run row17503Orientation.signs 8 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a461946084906240818671927184a0a98042809180642061946084906297814281908140819271))).map Grid.toRows)
private def box17503_3_gram346_run8 : Option (Grid 11) := box17503_3_gram346_run8Rows.map Grid.ofRows
private theorem box17503_3_gram346_run8_eq : (box17503_3_gram346_run0.bind (run row17503Orientation.signs 8 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a461946084906240818671927184a0a98042809180642061946084906297814281908140819271)) = box17503_3_gram346_run8 := by decide +kernel

private def box17503_3_gram346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram346_run8.bind (run row17503Orientation.signs 8 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a461946084906240818671927184a0a980428091806420))).map Grid.toRows)
private def box17503_3_gram346_run16 : Option (Grid 11) := box17503_3_gram346_run16Rows.map Grid.ofRows
private theorem box17503_3_gram346_run16_eq : (box17503_3_gram346_run8.bind (run row17503Orientation.signs 8 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a461946084906240818671927184a0a980428091806420)) = box17503_3_gram346_run16 := by decide +kernel

private def box17503_3_gram346_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram346_run16.bind (run row17503Orientation.signs 8 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a4619460849062))).map Grid.toRows)
private def box17503_3_gram346_run24 : Option (Grid 11) := box17503_3_gram346_run24Rows.map Grid.ofRows
private theorem box17503_3_gram346_run24_eq : (box17503_3_gram346_run16.bind (run row17503Orientation.signs 8 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a4619460849062)) = box17503_3_gram346_run24 := by decide +kernel

private def box17503_3_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram346_run24.bind (run row17503Orientation.signs 8 0x8042408142808420429692a440818490a98042806420429660849062408186719271))).map Grid.toRows)
private def box17503_3_gram346_run32 : Option (Grid 11) := box17503_3_gram346_run32Rows.map Grid.ofRows
private theorem box17503_3_gram346_run32_eq : (box17503_3_gram346_run24.bind (run row17503Orientation.signs 8 0x8042408142808420429692a440818490a98042806420429660849062408186719271)) = box17503_3_gram346_run32 := by decide +kernel

private def box17503_3_gram346_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram346_run32.bind (run row17503Orientation.signs 8 0x8042408142808420429692a440818490a980))).map Grid.toRows)
private def box17503_3_gram346_run40 : Option (Grid 11) := box17503_3_gram346_run40Rows.map Grid.ofRows
private theorem box17503_3_gram346_run40_eq : (box17503_3_gram346_run32.bind (run row17503Orientation.signs 8 0x8042408142808420429692a440818490a980)) = box17503_3_gram346_run40 := by decide +kernel

private def box17503_3_gram346_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram346_run40.bind (run row17503Orientation.signs 1 0x8042))).map Grid.toRows)
private def box17503_3_gram346_run48 : Option (Grid 11) := box17503_3_gram346_run48Rows.map Grid.ofRows
private theorem box17503_3_gram346_run48_eq : (box17503_3_gram346_run40.bind (run row17503Orientation.signs 1 0x8042)) = box17503_3_gram346_run48 := by decide +kernel

private theorem box17503_3_gram346_run : box17503_3_gram345_left.bind (run row17503Orientation.signs 49 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a461946084906240818671927184a0a9804280918064206194608490629781428190814081927184a0421091a4608484a1408184a0a980) = box17503_3_gram346_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a461946084906240818671927184a0a9804280918064206194608490629781428190814081927184a0421091a4608484a1408184a0a980 box17503_3_gram346_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a461946084906240818671927184a0a98042809180642061946084906297814281908140819271 box17503_3_gram346_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a461946084906240818671927184a0a980428091806420 box17503_3_gram346_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a4619460849062 box17503_3_gram346_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x8042408142808420429692a440818490a98042806420429660849062408186719271 box17503_3_gram346_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x8042408142808420429692a440818490a980 box17503_3_gram346_run40_eq (box17503_3_gram346_run48_eq))))))

def box17503_3_gram346 : Tree 11 := .close 49 0x8042408142808420429692a440818490a98042806420429660849062408186719271a04184904280642091a461946084906240818671927184a0a9804280918064206194608490629781428190814081927184a0421091a4608484a1408184a0a980
private theorem box17503_3_gram346_checked : box17503_3_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram345_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram346_run (by decide +kernel)

private def box17503_3_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram345_right.bind (run row17503Orientation.signs 5 0x421082a5a28591a4a980))).map Grid.toRows)
private def box17503_3_gram347_run0 : Option (Grid 11) := box17503_3_gram347_run0Rows.map Grid.ofRows
private theorem box17503_3_gram347_run0_eq : (box17503_3_gram345_right.bind (run row17503Orientation.signs 5 0x421082a5a28591a4a980)) = box17503_3_gram347_run0 := by decide +kernel

private theorem box17503_3_gram347_run : box17503_3_gram345_right.bind (run row17503Orientation.signs 5 0x421082a5a28591a4a980) = box17503_3_gram347_run0 :=
  box17503_3_gram347_run0_eq

private def box17503_3_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram347_run0 0 0 1 8 (21682040778857) false).map Grid.toRows)
private def box17503_3_gram347_left : Option (Grid 11) := box17503_3_gram347_leftRows.map Grid.ofRows
private theorem box17503_3_gram347_left_eq : splitChild? row17503Orientation.signs box17503_3_gram347_run0 0 0 1 8 (21682040778857) false = box17503_3_gram347_left := by decide +kernel

private def box17503_3_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram347_run0 0 0 1 8 (21682040778857) true).map Grid.toRows)
private def box17503_3_gram347_right : Option (Grid 11) := box17503_3_gram347_rightRows.map Grid.ofRows
private theorem box17503_3_gram347_right_eq : splitChild? row17503Orientation.signs box17503_3_gram347_run0 0 0 1 8 (21682040778857) true = box17503_3_gram347_right := by decide +kernel

private def box17503_3_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram347_left.bind (run row17503Orientation.signs 7 0x8421429664814281867187318431))).map Grid.toRows)
private def box17503_3_gram348_run0 : Option (Grid 11) := box17503_3_gram348_run0Rows.map Grid.ofRows
private theorem box17503_3_gram348_run0_eq : (box17503_3_gram347_left.bind (run row17503Orientation.signs 7 0x8421429664814281867187318431)) = box17503_3_gram348_run0 := by decide +kernel

private theorem box17503_3_gram348_run : box17503_3_gram347_left.bind (run row17503Orientation.signs 7 0x8421429664814281867187318431) = box17503_3_gram348_run0 :=
  box17503_3_gram348_run0_eq

def box17503_3_gram348 : Tree 11 := .close 7 0x8421429664814281867187318431
private theorem box17503_3_gram348_checked : box17503_3_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram347_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram348_run (by decide +kernel)

private def box17503_3_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram347_right.bind (run row17503Orientation.signs 8 0x1083806282a18291a2819281867182718721918021806120729682a5a28591a4608490629281408182718490a980218072966084906284a1928190816081408180312180))).map Grid.toRows)
private def box17503_3_gram349_run0 : Option (Grid 11) := box17503_3_gram349_run0Rows.map Grid.ofRows
private theorem box17503_3_gram349_run0_eq : (box17503_3_gram347_right.bind (run row17503Orientation.signs 8 0x1083806282a18291a2819281867182718721918021806120729682a5a28591a4608490629281408182718490a980218072966084906284a1928190816081408180312180)) = box17503_3_gram349_run0 := by decide +kernel

private def box17503_3_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram349_run0.bind (run row17503Orientation.signs 8 0x1083806282a18291a2819281867182718721918021806120729682a5a28591a4608490629281408182718490a980218072966084))).map Grid.toRows)
private def box17503_3_gram349_run8 : Option (Grid 11) := box17503_3_gram349_run8Rows.map Grid.ofRows
private theorem box17503_3_gram349_run8_eq : (box17503_3_gram349_run0.bind (run row17503Orientation.signs 8 0x1083806282a18291a2819281867182718721918021806120729682a5a28591a4608490629281408182718490a980218072966084)) = box17503_3_gram349_run8 := by decide +kernel

private def box17503_3_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram349_run8.bind (run row17503Orientation.signs 8 0x1083806282a18291a2819281867182718721918021806120729682a5a28591a460849062))).map Grid.toRows)
private def box17503_3_gram349_run16 : Option (Grid 11) := box17503_3_gram349_run16Rows.map Grid.ofRows
private theorem box17503_3_gram349_run16_eq : (box17503_3_gram349_run8.bind (run row17503Orientation.signs 8 0x1083806282a18291a2819281867182718721918021806120729682a5a28591a460849062)) = box17503_3_gram349_run16 := by decide +kernel

private def box17503_3_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram349_run16.bind (run row17503Orientation.signs 8 0x1083806282a18291a28192818671827187219180))).map Grid.toRows)
private def box17503_3_gram349_run24 : Option (Grid 11) := box17503_3_gram349_run24Rows.map Grid.ofRows
private theorem box17503_3_gram349_run24_eq : (box17503_3_gram349_run16.bind (run row17503Orientation.signs 8 0x1083806282a18291a28192818671827187219180)) = box17503_3_gram349_run24 := by decide +kernel

private def box17503_3_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram349_run24.bind (run row17503Orientation.signs 2 0x10838062))).map Grid.toRows)
private def box17503_3_gram349_run32 : Option (Grid 11) := box17503_3_gram349_run32Rows.map Grid.ofRows
private theorem box17503_3_gram349_run32_eq : (box17503_3_gram349_run24.bind (run row17503Orientation.signs 2 0x10838062)) = box17503_3_gram349_run32 := by decide +kernel

private theorem box17503_3_gram349_run : box17503_3_gram347_right.bind (run row17503Orientation.signs 34 0x1083806282a18291a2819281867182718721918021806120729682a5a28591a4608490629281408182718490a980218072966084906284a1928190816081408180312180) = box17503_3_gram349_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x1083806282a18291a2819281867182718721918021806120729682a5a28591a4608490629281408182718490a980218072966084906284a1928190816081408180312180 box17503_3_gram349_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x1083806282a18291a2819281867182718721918021806120729682a5a28591a4608490629281408182718490a980218072966084 box17503_3_gram349_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x1083806282a18291a2819281867182718721918021806120729682a5a28591a460849062 box17503_3_gram349_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x1083806282a18291a28192818671827187219180 box17503_3_gram349_run24_eq (box17503_3_gram349_run32_eq))))

def box17503_3_gram349 : Tree 11 := .close 34 0x1083806282a18291a2819281867182718721918021806120729682a5a28591a4608490629281408182718490a980218072966084906284a1928190816081408180312180
private theorem box17503_3_gram349_checked : box17503_3_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram347_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram349_run (by decide +kernel)

def box17503_3_gram347 : Tree 11 := .split 5 0x421082a5a28591a4a980 1 8 (21682040778857) box17503_3_gram348 box17503_3_gram349
private theorem box17503_3_gram347_checked : box17503_3_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram345_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram347_run box17503_3_gram347_left_eq box17503_3_gram347_right_eq box17503_3_gram348_checked box17503_3_gram349_checked

def box17503_3_gram345 : Tree 11 := .split 41 0x408184314310408184314310906290816081408192718431431040818671843143109781408184314310619440818431431091a440818431431040818431431040818431431040818431431092a14081a071 8 10 (-170209619367750) box17503_3_gram346 box17503_3_gram347
private theorem box17503_3_gram345_checked : box17503_3_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram344_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram345_run box17503_3_gram345_left_eq box17503_3_gram345_right_eq box17503_3_gram346_checked box17503_3_gram347_checked

private def box17503_3_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram344_right.bind (run row17503Orientation.signs 8 0x53a8619490814081a38591a48431a9804310908191a44081a071a041a321))).map Grid.toRows)
private def box17503_3_gram350_run0 : Option (Grid 11) := box17503_3_gram350_run0Rows.map Grid.ofRows
private theorem box17503_3_gram350_run0_eq : (box17503_3_gram344_right.bind (run row17503Orientation.signs 8 0x53a8619490814081a38591a48431a9804310908191a44081a071a041a321)) = box17503_3_gram350_run0 := by decide +kernel

private def box17503_3_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram350_run0.bind (run row17503Orientation.signs 7 0x53a8619490814081a38591a48431))).map Grid.toRows)
private def box17503_3_gram350_run8 : Option (Grid 11) := box17503_3_gram350_run8Rows.map Grid.ofRows
private theorem box17503_3_gram350_run8_eq : (box17503_3_gram350_run0.bind (run row17503Orientation.signs 7 0x53a8619490814081a38591a48431)) = box17503_3_gram350_run8 := by decide +kernel

private theorem box17503_3_gram350_run : box17503_3_gram344_right.bind (run row17503Orientation.signs 15 0x53a8619490814081a38591a48431a9804310908191a44081a071a041a321) = box17503_3_gram350_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x53a8619490814081a38591a48431a9804310908191a44081a071a041a321 box17503_3_gram350_run0_eq (box17503_3_gram350_run8_eq)

private def box17503_3_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram350_run8 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram350_left : Option (Grid 11) := box17503_3_gram350_leftRows.map Grid.ofRows
private theorem box17503_3_gram350_left_eq : splitChild? row17503Orientation.signs box17503_3_gram350_run8 0 0 8 10 (-170209619367750) false = box17503_3_gram350_left := by decide +kernel

private def box17503_3_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram350_run8 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram350_right : Option (Grid 11) := box17503_3_gram350_rightRows.map Grid.ofRows
private theorem box17503_3_gram350_right_eq : splitChild? row17503Orientation.signs box17503_3_gram350_run8 0 0 8 10 (-170209619367750) true = box17503_3_gram350_right := by decide +kernel

private def box17503_3_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram350_left.bind (run row17503Orientation.signs 8 0x80428291928140814280218082408420429682a5a2534281408192716480421084a964a953a8a38591a497814081867184a0a980))).map Grid.toRows)
private def box17503_3_gram351_run0 : Option (Grid 11) := box17503_3_gram351_run0Rows.map Grid.ofRows
private theorem box17503_3_gram351_run0_eq : (box17503_3_gram350_left.bind (run row17503Orientation.signs 8 0x80428291928140814280218082408420429682a5a2534281408192716480421084a964a953a8a38591a497814081867184a0a980)) = box17503_3_gram351_run0 := by decide +kernel

private def box17503_3_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram351_run0.bind (run row17503Orientation.signs 8 0x80428291928140814280218082408420429682a5a2534281408192716480421084a964a9))).map Grid.toRows)
private def box17503_3_gram351_run8 : Option (Grid 11) := box17503_3_gram351_run8Rows.map Grid.ofRows
private theorem box17503_3_gram351_run8_eq : (box17503_3_gram351_run0.bind (run row17503Orientation.signs 8 0x80428291928140814280218082408420429682a5a2534281408192716480421084a964a9)) = box17503_3_gram351_run8 := by decide +kernel

private def box17503_3_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram351_run8.bind (run row17503Orientation.signs 8 0x80428291928140814280218082408420429682a5))).map Grid.toRows)
private def box17503_3_gram351_run16 : Option (Grid 11) := box17503_3_gram351_run16Rows.map Grid.ofRows
private theorem box17503_3_gram351_run16_eq : (box17503_3_gram351_run8.bind (run row17503Orientation.signs 8 0x80428291928140814280218082408420429682a5)) = box17503_3_gram351_run16 := by decide +kernel

private def box17503_3_gram351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram351_run16.bind (run row17503Orientation.signs 2 0x80428291))).map Grid.toRows)
private def box17503_3_gram351_run24 : Option (Grid 11) := box17503_3_gram351_run24Rows.map Grid.ofRows
private theorem box17503_3_gram351_run24_eq : (box17503_3_gram351_run16.bind (run row17503Orientation.signs 2 0x80428291)) = box17503_3_gram351_run24 := by decide +kernel

private theorem box17503_3_gram351_run : box17503_3_gram350_left.bind (run row17503Orientation.signs 26 0x80428291928140814280218082408420429682a5a2534281408192716480421084a964a953a8a38591a497814081867184a0a980) = box17503_3_gram351_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x80428291928140814280218082408420429682a5a2534281408192716480421084a964a953a8a38591a497814081867184a0a980 box17503_3_gram351_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x80428291928140814280218082408420429682a5a2534281408192716480421084a964a9 box17503_3_gram351_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x80428291928140814280218082408420429682a5 box17503_3_gram351_run16_eq (box17503_3_gram351_run24_eq)))

def box17503_3_gram351 : Tree 11 := .close 26 0x80428291928140814280218082408420429682a5a2534281408192716480421084a964a953a8a38591a497814081867184a0a980
private theorem box17503_3_gram351_checked : box17503_3_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram350_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram351_run (by decide +kernel)

private def box17503_3_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram350_right.bind (run row17503Orientation.signs 8 0x53a82180431082a5619442a140818431a32142a04310a38591a4a25340818431431053a840818431a9804310))).map Grid.toRows)
private def box17503_3_gram352_run0 : Option (Grid 11) := box17503_3_gram352_run0Rows.map Grid.ofRows
private theorem box17503_3_gram352_run0_eq : (box17503_3_gram350_right.bind (run row17503Orientation.signs 8 0x53a82180431082a5619442a140818431a32142a04310a38591a4a25340818431431053a840818431a9804310)) = box17503_3_gram352_run0 := by decide +kernel

private def box17503_3_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram352_run0.bind (run row17503Orientation.signs 8 0x53a82180431082a5619442a140818431a32142a04310a38591a4a253))).map Grid.toRows)
private def box17503_3_gram352_run8 : Option (Grid 11) := box17503_3_gram352_run8Rows.map Grid.ofRows
private theorem box17503_3_gram352_run8_eq : (box17503_3_gram352_run0.bind (run row17503Orientation.signs 8 0x53a82180431082a5619442a140818431a32142a04310a38591a4a253)) = box17503_3_gram352_run8 := by decide +kernel

private def box17503_3_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram352_run8.bind (run row17503Orientation.signs 6 0x53a82180431082a5619442a1))).map Grid.toRows)
private def box17503_3_gram352_run16 : Option (Grid 11) := box17503_3_gram352_run16Rows.map Grid.ofRows
private theorem box17503_3_gram352_run16_eq : (box17503_3_gram352_run8.bind (run row17503Orientation.signs 6 0x53a82180431082a5619442a1)) = box17503_3_gram352_run16 := by decide +kernel

private theorem box17503_3_gram352_run : box17503_3_gram350_right.bind (run row17503Orientation.signs 22 0x53a82180431082a5619442a140818431a32142a04310a38591a4a25340818431431053a840818431a9804310) = box17503_3_gram352_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x53a82180431082a5619442a140818431a32142a04310a38591a4a25340818431431053a840818431a9804310 box17503_3_gram352_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x53a82180431082a5619442a140818431a32142a04310a38591a4a253 box17503_3_gram352_run8_eq (box17503_3_gram352_run16_eq))

private def box17503_3_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram352_run16 0 0 1 8 (21682040778857) false).map Grid.toRows)
private def box17503_3_gram352_left : Option (Grid 11) := box17503_3_gram352_leftRows.map Grid.ofRows
private theorem box17503_3_gram352_left_eq : splitChild? row17503Orientation.signs box17503_3_gram352_run16 0 0 1 8 (21682040778857) false = box17503_3_gram352_left := by decide +kernel

private def box17503_3_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram352_run16 0 0 1 8 (21682040778857) true).map Grid.toRows)
private def box17503_3_gram352_right : Option (Grid 11) := box17503_3_gram352_rightRows.map Grid.ofRows
private theorem box17503_3_gram352_right_eq : splitChild? row17503Orientation.signs box17503_3_gram352_run16 0 0 1 8 (21682040778857) true = box17503_3_gram352_right := by decide +kernel

private def box17503_3_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram352_left.bind (run row17503Orientation.signs 8 0x8420429682a5a2536481a3819281408186718731843161203210))).map Grid.toRows)
private def box17503_3_gram353_run0 : Option (Grid 11) := box17503_3_gram353_run0Rows.map Grid.ofRows
private theorem box17503_3_gram353_run0_eq : (box17503_3_gram352_left.bind (run row17503Orientation.signs 8 0x8420429682a5a2536481a3819281408186718731843161203210)) = box17503_3_gram353_run0 := by decide +kernel

private def box17503_3_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram353_run0.bind (run row17503Orientation.signs 5 0x8420429682a5a2536481))).map Grid.toRows)
private def box17503_3_gram353_run8 : Option (Grid 11) := box17503_3_gram353_run8Rows.map Grid.ofRows
private theorem box17503_3_gram353_run8_eq : (box17503_3_gram353_run0.bind (run row17503Orientation.signs 5 0x8420429682a5a2536481)) = box17503_3_gram353_run8 := by decide +kernel

private theorem box17503_3_gram353_run : box17503_3_gram352_left.bind (run row17503Orientation.signs 13 0x8420429682a5a2536481a3819281408186718731843161203210) = box17503_3_gram353_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8420429682a5a2536481a3819281408186718731843161203210 box17503_3_gram353_run0_eq (box17503_3_gram353_run8_eq)

def box17503_3_gram353 : Tree 11 := .close 13 0x8420429682a5a2536481a3819281408186718731843161203210
private theorem box17503_3_gram353_checked : box17503_3_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram352_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram353_run (by decide +kernel)

private def box17503_3_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram352_right.bind (run row17503Orientation.signs 8 0x21766194917297626480218064206120729684a19281728142814081867180312180))).map Grid.toRows)
private def box17503_3_gram354_run0 : Option (Grid 11) := box17503_3_gram354_run0Rows.map Grid.ofRows
private theorem box17503_3_gram354_run0_eq : (box17503_3_gram352_right.bind (run row17503Orientation.signs 8 0x21766194917297626480218064206120729684a19281728142814081867180312180)) = box17503_3_gram354_run0 := by decide +kernel

private def box17503_3_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram354_run0.bind (run row17503Orientation.signs 8 0x217661949172976264802180642061207296))).map Grid.toRows)
private def box17503_3_gram354_run8 : Option (Grid 11) := box17503_3_gram354_run8Rows.map Grid.ofRows
private theorem box17503_3_gram354_run8_eq : (box17503_3_gram354_run0.bind (run row17503Orientation.signs 8 0x217661949172976264802180642061207296)) = box17503_3_gram354_run8 := by decide +kernel

private def box17503_3_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram354_run8.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_3_gram354_run16 : Option (Grid 11) := box17503_3_gram354_run16Rows.map Grid.ofRows
private theorem box17503_3_gram354_run16_eq : (box17503_3_gram354_run8.bind (run row17503Orientation.signs 1 0x2176)) = box17503_3_gram354_run16 := by decide +kernel

private theorem box17503_3_gram354_run : box17503_3_gram352_right.bind (run row17503Orientation.signs 17 0x21766194917297626480218064206120729684a19281728142814081867180312180) = box17503_3_gram354_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21766194917297626480218064206120729684a19281728142814081867180312180 box17503_3_gram354_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x217661949172976264802180642061207296 box17503_3_gram354_run8_eq (box17503_3_gram354_run16_eq))

def box17503_3_gram354 : Tree 11 := .close 17 0x21766194917297626480218064206120729684a19281728142814081867180312180
private theorem box17503_3_gram354_checked : box17503_3_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram352_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram354_run (by decide +kernel)

def box17503_3_gram352 : Tree 11 := .split 22 0x53a82180431082a5619442a140818431a32142a04310a38591a4a25340818431431053a840818431a9804310 1 8 (21682040778857) box17503_3_gram353 box17503_3_gram354
private theorem box17503_3_gram352_checked : box17503_3_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram350_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram352_run box17503_3_gram352_left_eq box17503_3_gram352_right_eq box17503_3_gram353_checked box17503_3_gram354_checked

def box17503_3_gram350 : Tree 11 := .split 15 0x53a8619490814081a38591a48431a9804310908191a44081a071a041a321 8 10 (-170209619367750) box17503_3_gram351 box17503_3_gram352
private theorem box17503_3_gram350_checked : box17503_3_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram344_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram350_run box17503_3_gram350_left_eq box17503_3_gram350_right_eq box17503_3_gram351_checked box17503_3_gram352_checked

def box17503_3_gram344 : Tree 11 := .split 9 0xa98061203210728190817081904187312180 1 10 (170209619367749) box17503_3_gram345 box17503_3_gram350
private theorem box17503_3_gram344_checked : box17503_3_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram343_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram344_run box17503_3_gram344_left_eq box17503_3_gram344_right_eq box17503_3_gram345_checked box17503_3_gram350_checked

private def box17503_3_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram343_right.bind (run row17503Orientation.signs 5 0x21806120321080312180))).map Grid.toRows)
private def box17503_3_gram355_run0 : Option (Grid 11) := box17503_3_gram355_run0Rows.map Grid.ofRows
private theorem box17503_3_gram355_run0_eq : (box17503_3_gram343_right.bind (run row17503Orientation.signs 5 0x21806120321080312180)) = box17503_3_gram355_run0 := by decide +kernel

private theorem box17503_3_gram355_run : box17503_3_gram343_right.bind (run row17503Orientation.signs 5 0x21806120321080312180) = box17503_3_gram355_run0 :=
  box17503_3_gram355_run0_eq

private def box17503_3_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram355_run0 0 0 1 10 (170209619367749) false).map Grid.toRows)
private def box17503_3_gram355_left : Option (Grid 11) := box17503_3_gram355_leftRows.map Grid.ofRows
private theorem box17503_3_gram355_left_eq : splitChild? row17503Orientation.signs box17503_3_gram355_run0 0 0 1 10 (170209619367749) false = box17503_3_gram355_left := by decide +kernel

private def box17503_3_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram355_run0 0 0 1 10 (170209619367749) true).map Grid.toRows)
private def box17503_3_gram355_right : Option (Grid 11) := box17503_3_gram355_rightRows.map Grid.ofRows
private theorem box17503_3_gram355_right_eq : splitChild? row17503Orientation.signs box17503_3_gram355_run0 0 0 1 10 (170209619367749) true = box17503_3_gram355_right := by decide +kernel

private def box17503_3_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram355_left.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_3_gram356_run0 : Option (Grid 11) := box17503_3_gram356_run0Rows.map Grid.ofRows
private theorem box17503_3_gram356_run0_eq : (box17503_3_gram355_left.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_3_gram356_run0 := by decide +kernel

private theorem box17503_3_gram356_run : box17503_3_gram355_left.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_3_gram356_run0 :=
  box17503_3_gram356_run0_eq

private def box17503_3_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram356_run0 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram356_left : Option (Grid 11) := box17503_3_gram356_leftRows.map Grid.ofRows
private theorem box17503_3_gram356_left_eq : splitChild? row17503Orientation.signs box17503_3_gram356_run0 0 0 8 10 (-170209619367750) false = box17503_3_gram356_left := by decide +kernel

private def box17503_3_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram356_run0 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram356_right : Option (Grid 11) := box17503_3_gram356_rightRows.map Grid.ofRows
private theorem box17503_3_gram356_right_eq : splitChild? row17503Orientation.signs box17503_3_gram356_run0 0 0 8 10 (-170209619367750) true = box17503_3_gram356_right := by decide +kernel

private def box17503_3_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram356_left.bind (run row17503Orientation.signs 8 0x862121808120821021a982a5a28586929281827172617296619492a164a991a4a980908191a8))).map Grid.toRows)
private def box17503_3_gram357_run0 : Option (Grid 11) := box17503_3_gram357_run0Rows.map Grid.ofRows
private theorem box17503_3_gram357_run0_eq : (box17503_3_gram356_left.bind (run row17503Orientation.signs 8 0x862121808120821021a982a5a28586929281827172617296619492a164a991a4a980908191a8)) = box17503_3_gram357_run0 := by decide +kernel

private def box17503_3_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram357_run0.bind (run row17503Orientation.signs 8 0x862121808120821021a982a5a2858692928182717261))).map Grid.toRows)
private def box17503_3_gram357_run8 : Option (Grid 11) := box17503_3_gram357_run8Rows.map Grid.ofRows
private theorem box17503_3_gram357_run8_eq : (box17503_3_gram357_run0.bind (run row17503Orientation.signs 8 0x862121808120821021a982a5a2858692928182717261)) = box17503_3_gram357_run8 := by decide +kernel

private def box17503_3_gram357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram357_run8.bind (run row17503Orientation.signs 3 0x862121808120))).map Grid.toRows)
private def box17503_3_gram357_run16 : Option (Grid 11) := box17503_3_gram357_run16Rows.map Grid.ofRows
private theorem box17503_3_gram357_run16_eq : (box17503_3_gram357_run8.bind (run row17503Orientation.signs 3 0x862121808120)) = box17503_3_gram357_run16 := by decide +kernel

private theorem box17503_3_gram357_run : box17503_3_gram356_left.bind (run row17503Orientation.signs 19 0x862121808120821021a982a5a28586929281827172617296619492a164a991a4a980908191a8) = box17503_3_gram357_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x862121808120821021a982a5a28586929281827172617296619492a164a991a4a980908191a8 box17503_3_gram357_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x862121808120821021a982a5a2858692928182717261 box17503_3_gram357_run8_eq (box17503_3_gram357_run16_eq))

def box17503_3_gram357 : Tree 11 := .close 19 0x862121808120821021a982a5a28586929281827172617296619492a164a991a4a980908191a8
private theorem box17503_3_gram357_checked : box17503_3_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram356_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram357_run (by decide +kernel)

private def box17503_3_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram356_right.bind (run row17503Orientation.signs 7 0x4210321082a5a28591a4a9809041))).map Grid.toRows)
private def box17503_3_gram358_run0 : Option (Grid 11) := box17503_3_gram358_run0Rows.map Grid.ofRows
private theorem box17503_3_gram358_run0_eq : (box17503_3_gram356_right.bind (run row17503Orientation.signs 7 0x4210321082a5a28591a4a9809041)) = box17503_3_gram358_run0 := by decide +kernel

private theorem box17503_3_gram358_run : box17503_3_gram356_right.bind (run row17503Orientation.signs 7 0x4210321082a5a28591a4a9809041) = box17503_3_gram358_run0 :=
  box17503_3_gram358_run0_eq

private def box17503_3_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram358_run0 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram358_left : Option (Grid 11) := box17503_3_gram358_leftRows.map Grid.ofRows
private theorem box17503_3_gram358_left_eq : splitChild? row17503Orientation.signs box17503_3_gram358_run0 0 0 1 8 (71469227468993) false = box17503_3_gram358_left := by decide +kernel

private def box17503_3_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram358_run0 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram358_right : Option (Grid 11) := box17503_3_gram358_rightRows.map Grid.ofRows
private theorem box17503_3_gram358_right_eq : splitChild? row17503Orientation.signs box17503_3_gram358_run0 0 0 1 8 (71469227468993) true = box17503_3_gram358_right := by decide +kernel

private def box17503_3_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram358_left.bind (run row17503Orientation.signs 8 0x86212180812082102176619491a2917297627281218064206120729682a5a28591a4928140818271a98042802180729684a142a192819081408180312180))).map Grid.toRows)
private def box17503_3_gram359_run0 : Option (Grid 11) := box17503_3_gram359_run0Rows.map Grid.ofRows
private theorem box17503_3_gram359_run0_eq : (box17503_3_gram358_left.bind (run row17503Orientation.signs 8 0x86212180812082102176619491a2917297627281218064206120729682a5a28591a4928140818271a98042802180729684a142a192819081408180312180)) = box17503_3_gram359_run0 := by decide +kernel

private def box17503_3_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram359_run0.bind (run row17503Orientation.signs 8 0x86212180812082102176619491a2917297627281218064206120729682a5a28591a4928140818271a98042802180))).map Grid.toRows)
private def box17503_3_gram359_run8 : Option (Grid 11) := box17503_3_gram359_run8Rows.map Grid.ofRows
private theorem box17503_3_gram359_run8_eq : (box17503_3_gram359_run0.bind (run row17503Orientation.signs 8 0x86212180812082102176619491a2917297627281218064206120729682a5a28591a4928140818271a98042802180)) = box17503_3_gram359_run8 := by decide +kernel

private def box17503_3_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram359_run8.bind (run row17503Orientation.signs 8 0x86212180812082102176619491a2917297627281218064206120729682a5))).map Grid.toRows)
private def box17503_3_gram359_run16 : Option (Grid 11) := box17503_3_gram359_run16Rows.map Grid.ofRows
private theorem box17503_3_gram359_run16_eq : (box17503_3_gram359_run8.bind (run row17503Orientation.signs 8 0x86212180812082102176619491a2917297627281218064206120729682a5)) = box17503_3_gram359_run16 := by decide +kernel

private def box17503_3_gram359_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram359_run16.bind (run row17503Orientation.signs 7 0x86212180812082102176619491a2))).map Grid.toRows)
private def box17503_3_gram359_run24 : Option (Grid 11) := box17503_3_gram359_run24Rows.map Grid.ofRows
private theorem box17503_3_gram359_run24_eq : (box17503_3_gram359_run16.bind (run row17503Orientation.signs 7 0x86212180812082102176619491a2)) = box17503_3_gram359_run24 := by decide +kernel

private theorem box17503_3_gram359_run : box17503_3_gram358_left.bind (run row17503Orientation.signs 31 0x86212180812082102176619491a2917297627281218064206120729682a5a28591a4928140818271a98042802180729684a142a192819081408180312180) = box17503_3_gram359_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x86212180812082102176619491a2917297627281218064206120729682a5a28591a4928140818271a98042802180729684a142a192819081408180312180 box17503_3_gram359_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x86212180812082102176619491a2917297627281218064206120729682a5a28591a4928140818271a98042802180 box17503_3_gram359_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x86212180812082102176619491a2917297627281218064206120729682a5 box17503_3_gram359_run16_eq (box17503_3_gram359_run24_eq)))

def box17503_3_gram359 : Tree 11 := .close 31 0x86212180812082102176619491a2917297627281218064206120729682a5a28591a4928140818271a98042802180729684a142a192819081408180312180
private theorem box17503_3_gram359_checked : box17503_3_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram358_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram359_run (by decide +kernel)

private def box17503_3_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram358_right.bind (run row17503Orientation.signs 8 0x2186619491a2869292a18291928182316480218064206120321082a5a28591a491a2869292a140818231a98042802180421091a882a5a28591a484a1a981a0819081408182318031))).map Grid.toRows)
private def box17503_3_gram360_run0 : Option (Grid 11) := box17503_3_gram360_run0Rows.map Grid.ofRows
private theorem box17503_3_gram360_run0_eq : (box17503_3_gram358_right.bind (run row17503Orientation.signs 8 0x2186619491a2869292a18291928182316480218064206120321082a5a28591a491a2869292a140818231a98042802180421091a882a5a28591a484a1a981a0819081408182318031)) = box17503_3_gram360_run0 := by decide +kernel

private def box17503_3_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram360_run0.bind (run row17503Orientation.signs 8 0x2186619491a2869292a18291928182316480218064206120321082a5a28591a491a2869292a140818231a98042802180421091a882a5a285))).map Grid.toRows)
private def box17503_3_gram360_run8 : Option (Grid 11) := box17503_3_gram360_run8Rows.map Grid.ofRows
private theorem box17503_3_gram360_run8_eq : (box17503_3_gram360_run0.bind (run row17503Orientation.signs 8 0x2186619491a2869292a18291928182316480218064206120321082a5a28591a491a2869292a140818231a98042802180421091a882a5a285)) = box17503_3_gram360_run8 := by decide +kernel

private def box17503_3_gram360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram360_run8.bind (run row17503Orientation.signs 8 0x2186619491a2869292a18291928182316480218064206120321082a5a28591a491a2869292a14081))).map Grid.toRows)
private def box17503_3_gram360_run16 : Option (Grid 11) := box17503_3_gram360_run16Rows.map Grid.ofRows
private theorem box17503_3_gram360_run16_eq : (box17503_3_gram360_run8.bind (run row17503Orientation.signs 8 0x2186619491a2869292a18291928182316480218064206120321082a5a28591a491a2869292a14081)) = box17503_3_gram360_run16 := by decide +kernel

private def box17503_3_gram360_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram360_run16.bind (run row17503Orientation.signs 8 0x2186619491a2869292a18291928182316480218064206120))).map Grid.toRows)
private def box17503_3_gram360_run24 : Option (Grid 11) := box17503_3_gram360_run24Rows.map Grid.ofRows
private theorem box17503_3_gram360_run24_eq : (box17503_3_gram360_run16.bind (run row17503Orientation.signs 8 0x2186619491a2869292a18291928182316480218064206120)) = box17503_3_gram360_run24 := by decide +kernel

private def box17503_3_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram360_run24.bind (run row17503Orientation.signs 4 0x2186619491a28692))).map Grid.toRows)
private def box17503_3_gram360_run32 : Option (Grid 11) := box17503_3_gram360_run32Rows.map Grid.ofRows
private theorem box17503_3_gram360_run32_eq : (box17503_3_gram360_run24.bind (run row17503Orientation.signs 4 0x2186619491a28692)) = box17503_3_gram360_run32 := by decide +kernel

private theorem box17503_3_gram360_run : box17503_3_gram358_right.bind (run row17503Orientation.signs 36 0x2186619491a2869292a18291928182316480218064206120321082a5a28591a491a2869292a140818231a98042802180421091a882a5a28591a484a1a981a0819081408182318031) = box17503_3_gram360_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x2186619491a2869292a18291928182316480218064206120321082a5a28591a491a2869292a140818231a98042802180421091a882a5a28591a484a1a981a0819081408182318031 box17503_3_gram360_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x2186619491a2869292a18291928182316480218064206120321082a5a28591a491a2869292a140818231a98042802180421091a882a5a285 box17503_3_gram360_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x2186619491a2869292a18291928182316480218064206120321082a5a28591a491a2869292a14081 box17503_3_gram360_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x2186619491a2869292a18291928182316480218064206120 box17503_3_gram360_run24_eq (box17503_3_gram360_run32_eq))))

def box17503_3_gram360 : Tree 11 := .close 36 0x2186619491a2869292a18291928182316480218064206120321082a5a28591a491a2869292a140818231a98042802180421091a882a5a28591a484a1a981a0819081408182318031
private theorem box17503_3_gram360_checked : box17503_3_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram358_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram360_run (by decide +kernel)

def box17503_3_gram358 : Tree 11 := .split 7 0x4210321082a5a28591a4a9809041 1 8 (71469227468993) box17503_3_gram359 box17503_3_gram360
private theorem box17503_3_gram358_checked : box17503_3_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram356_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram358_run box17503_3_gram358_left_eq box17503_3_gram358_right_eq box17503_3_gram359_checked box17503_3_gram360_checked

def box17503_3_gram356 : Tree 11 := .split 2 0x408184a1 8 10 (-170209619367750) box17503_3_gram357 box17503_3_gram358
private theorem box17503_3_gram356_checked : box17503_3_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram355_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram356_run box17503_3_gram356_left_eq box17503_3_gram356_right_eq box17503_3_gram357_checked box17503_3_gram358_checked

private def box17503_3_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram355_right.bind (run row17503Orientation.signs 7 0x4081904191a484a1a981a041a321))).map Grid.toRows)
private def box17503_3_gram361_run0 : Option (Grid 11) := box17503_3_gram361_run0Rows.map Grid.ofRows
private theorem box17503_3_gram361_run0_eq : (box17503_3_gram355_right.bind (run row17503Orientation.signs 7 0x4081904191a484a1a981a041a321)) = box17503_3_gram361_run0 := by decide +kernel

private theorem box17503_3_gram361_run : box17503_3_gram355_right.bind (run row17503Orientation.signs 7 0x4081904191a484a1a981a041a321) = box17503_3_gram361_run0 :=
  box17503_3_gram361_run0_eq

private def box17503_3_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram361_run0 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram361_left : Option (Grid 11) := box17503_3_gram361_leftRows.map Grid.ofRows
private theorem box17503_3_gram361_left_eq : splitChild? row17503Orientation.signs box17503_3_gram361_run0 0 0 8 10 (-170209619367750) false = box17503_3_gram361_left := by decide +kernel

private def box17503_3_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram361_run0 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram361_right : Option (Grid 11) := box17503_3_gram361_rightRows.map Grid.ofRows
private theorem box17503_3_gram361_right_eq : splitChild? row17503Orientation.signs box17503_3_gram361_run0 0 0 8 10 (-170209619367750) true = box17503_3_gram361_right := by decide +kernel

private def box17503_3_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram361_left.bind (run row17503Orientation.signs 8 0x21766194729197817281218064a981a991a891a4718387a1a981))).map Grid.toRows)
private def box17503_3_gram362_run0 : Option (Grid 11) := box17503_3_gram362_run0Rows.map Grid.ofRows
private theorem box17503_3_gram362_run0_eq : (box17503_3_gram361_left.bind (run row17503Orientation.signs 8 0x21766194729197817281218064a981a991a891a4718387a1a981)) = box17503_3_gram362_run0 := by decide +kernel

private def box17503_3_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram362_run0.bind (run row17503Orientation.signs 5 0x21766194729197817281))).map Grid.toRows)
private def box17503_3_gram362_run8 : Option (Grid 11) := box17503_3_gram362_run8Rows.map Grid.ofRows
private theorem box17503_3_gram362_run8_eq : (box17503_3_gram362_run0.bind (run row17503Orientation.signs 5 0x21766194729197817281)) = box17503_3_gram362_run8 := by decide +kernel

private theorem box17503_3_gram362_run : box17503_3_gram361_left.bind (run row17503Orientation.signs 13 0x21766194729197817281218064a981a991a891a4718387a1a981) = box17503_3_gram362_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21766194729197817281218064a981a991a891a4718387a1a981 box17503_3_gram362_run0_eq (box17503_3_gram362_run8_eq)

def box17503_3_gram362 : Tree 11 := .close 13 0x21766194729197817281218064a981a991a891a4718387a1a981
private theorem box17503_3_gram362_checked : box17503_3_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram361_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram362_run (by decide +kernel)

private def box17503_3_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram361_right.bind (run row17503Orientation.signs 8 0x321053a8729691a491a292a1a321a980218082a595a3a25391a293819081321053a8a38591a4a25342a1a031a321a98021804210321053a882a5a385a253908153a891a8))).map Grid.toRows)
private def box17503_3_gram363_run0 : Option (Grid 11) := box17503_3_gram363_run0Rows.map Grid.ofRows
private theorem box17503_3_gram363_run0_eq : (box17503_3_gram361_right.bind (run row17503Orientation.signs 8 0x321053a8729691a491a292a1a321a980218082a595a3a25391a293819081321053a8a38591a4a25342a1a031a321a98021804210321053a882a5a385a253908153a891a8)) = box17503_3_gram363_run0 := by decide +kernel

private def box17503_3_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram363_run0.bind (run row17503Orientation.signs 8 0x321053a8729691a491a292a1a321a980218082a595a3a25391a293819081321053a8a38591a4a25342a1a031a321a98021804210))).map Grid.toRows)
private def box17503_3_gram363_run8 : Option (Grid 11) := box17503_3_gram363_run8Rows.map Grid.ofRows
private theorem box17503_3_gram363_run8_eq : (box17503_3_gram363_run0.bind (run row17503Orientation.signs 8 0x321053a8729691a491a292a1a321a980218082a595a3a25391a293819081321053a8a38591a4a25342a1a031a321a98021804210)) = box17503_3_gram363_run8 := by decide +kernel

private def box17503_3_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram363_run8.bind (run row17503Orientation.signs 8 0x321053a8729691a491a292a1a321a980218082a595a3a25391a293819081321053a8a385))).map Grid.toRows)
private def box17503_3_gram363_run16 : Option (Grid 11) := box17503_3_gram363_run16Rows.map Grid.ofRows
private theorem box17503_3_gram363_run16_eq : (box17503_3_gram363_run8.bind (run row17503Orientation.signs 8 0x321053a8729691a491a292a1a321a980218082a595a3a25391a293819081321053a8a385)) = box17503_3_gram363_run16 := by decide +kernel

private def box17503_3_gram363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram363_run16.bind (run row17503Orientation.signs 8 0x321053a8729691a491a292a1a321a980218082a5))).map Grid.toRows)
private def box17503_3_gram363_run24 : Option (Grid 11) := box17503_3_gram363_run24Rows.map Grid.ofRows
private theorem box17503_3_gram363_run24_eq : (box17503_3_gram363_run16.bind (run row17503Orientation.signs 8 0x321053a8729691a491a292a1a321a980218082a5)) = box17503_3_gram363_run24 := by decide +kernel

private def box17503_3_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram363_run24.bind (run row17503Orientation.signs 2 0x321053a8))).map Grid.toRows)
private def box17503_3_gram363_run32 : Option (Grid 11) := box17503_3_gram363_run32Rows.map Grid.ofRows
private theorem box17503_3_gram363_run32_eq : (box17503_3_gram363_run24.bind (run row17503Orientation.signs 2 0x321053a8)) = box17503_3_gram363_run32 := by decide +kernel

private theorem box17503_3_gram363_run : box17503_3_gram361_right.bind (run row17503Orientation.signs 34 0x321053a8729691a491a292a1a321a980218082a595a3a25391a293819081321053a8a38591a4a25342a1a031a321a98021804210321053a882a5a385a253908153a891a8) = box17503_3_gram363_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x321053a8729691a491a292a1a321a980218082a595a3a25391a293819081321053a8a38591a4a25342a1a031a321a98021804210321053a882a5a385a253908153a891a8 box17503_3_gram363_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x321053a8729691a491a292a1a321a980218082a595a3a25391a293819081321053a8a38591a4a25342a1a031a321a98021804210 box17503_3_gram363_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x321053a8729691a491a292a1a321a980218082a595a3a25391a293819081321053a8a385 box17503_3_gram363_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x321053a8729691a491a292a1a321a980218082a5 box17503_3_gram363_run24_eq (box17503_3_gram363_run32_eq))))

private def box17503_3_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram363_run32 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram363_left : Option (Grid 11) := box17503_3_gram363_leftRows.map Grid.ofRows
private theorem box17503_3_gram363_left_eq : splitChild? row17503Orientation.signs box17503_3_gram363_run32 0 0 1 8 (71469227468993) false = box17503_3_gram363_left := by decide +kernel

private def box17503_3_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram363_run32 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram363_right : Option (Grid 11) := box17503_3_gram363_rightRows.map Grid.ofRows
private theorem box17503_3_gram363_right_eq : splitChild? row17503Orientation.signs box17503_3_gram363_run32 0 0 1 8 (71469227468993) true = box17503_3_gram363_right := by decide +kernel

private def box17503_3_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram363_left.bind (run row17503Orientation.signs 8 0x321032a82186a385619486929182615282919281827172612180642053a85198729682a56194a25391a26592928142813281408182718031a3212180))).map Grid.toRows)
private def box17503_3_gram364_run0 : Option (Grid 11) := box17503_3_gram364_run0Rows.map Grid.ofRows
private theorem box17503_3_gram364_run0_eq : (box17503_3_gram363_left.bind (run row17503Orientation.signs 8 0x321032a82186a385619486929182615282919281827172612180642053a85198729682a56194a25391a26592928142813281408182718031a3212180)) = box17503_3_gram364_run0 := by decide +kernel

private def box17503_3_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram364_run0.bind (run row17503Orientation.signs 8 0x321032a82186a385619486929182615282919281827172612180642053a85198729682a56194a25391a26592))).map Grid.toRows)
private def box17503_3_gram364_run8 : Option (Grid 11) := box17503_3_gram364_run8Rows.map Grid.ofRows
private theorem box17503_3_gram364_run8_eq : (box17503_3_gram364_run0.bind (run row17503Orientation.signs 8 0x321032a82186a385619486929182615282919281827172612180642053a85198729682a56194a25391a26592)) = box17503_3_gram364_run8 := by decide +kernel

private def box17503_3_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram364_run8.bind (run row17503Orientation.signs 8 0x321032a82186a3856194869291826152829192818271726121806420))).map Grid.toRows)
private def box17503_3_gram364_run16 : Option (Grid 11) := box17503_3_gram364_run16Rows.map Grid.ofRows
private theorem box17503_3_gram364_run16_eq : (box17503_3_gram364_run8.bind (run row17503Orientation.signs 8 0x321032a82186a3856194869291826152829192818271726121806420)) = box17503_3_gram364_run16 := by decide +kernel

private def box17503_3_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram364_run16.bind (run row17503Orientation.signs 6 0x321032a82186a38561948692))).map Grid.toRows)
private def box17503_3_gram364_run24 : Option (Grid 11) := box17503_3_gram364_run24Rows.map Grid.ofRows
private theorem box17503_3_gram364_run24_eq : (box17503_3_gram364_run16.bind (run row17503Orientation.signs 6 0x321032a82186a38561948692)) = box17503_3_gram364_run24 := by decide +kernel

private theorem box17503_3_gram364_run : box17503_3_gram363_left.bind (run row17503Orientation.signs 30 0x321032a82186a385619486929182615282919281827172612180642053a85198729682a56194a25391a26592928142813281408182718031a3212180) = box17503_3_gram364_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a82186a385619486929182615282919281827172612180642053a85198729682a56194a25391a26592928142813281408182718031a3212180 box17503_3_gram364_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a82186a385619486929182615282919281827172612180642053a85198729682a56194a25391a26592 box17503_3_gram364_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a82186a3856194869291826152829192818271726121806420 box17503_3_gram364_run16_eq (box17503_3_gram364_run24_eq)))

def box17503_3_gram364 : Tree 11 := .close 30 0x321032a82186a385619486929182615282919281827172612180642053a85198729682a56194a25391a26592928142813281408182718031a3212180
private theorem box17503_3_gram364_checked : box17503_3_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram363_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram364_run (by decide +kernel)

private def box17503_3_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram363_right.bind (run row17503Orientation.signs 8 0x72917261973193212130321032a921a991a8a28591a46194718387a1a98193818231))).map Grid.toRows)
private def box17503_3_gram365_run0 : Option (Grid 11) := box17503_3_gram365_run0Rows.map Grid.ofRows
private theorem box17503_3_gram365_run0_eq : (box17503_3_gram363_right.bind (run row17503Orientation.signs 8 0x72917261973193212130321032a921a991a8a28591a46194718387a1a98193818231)) = box17503_3_gram365_run0 := by decide +kernel

private def box17503_3_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram365_run0.bind (run row17503Orientation.signs 8 0x72917261973193212130321032a921a991a8))).map Grid.toRows)
private def box17503_3_gram365_run8 : Option (Grid 11) := box17503_3_gram365_run8Rows.map Grid.ofRows
private theorem box17503_3_gram365_run8_eq : (box17503_3_gram365_run0.bind (run row17503Orientation.signs 8 0x72917261973193212130321032a921a991a8)) = box17503_3_gram365_run8 := by decide +kernel

private def box17503_3_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram365_run8.bind (run row17503Orientation.signs 1 0x7291))).map Grid.toRows)
private def box17503_3_gram365_run16 : Option (Grid 11) := box17503_3_gram365_run16Rows.map Grid.ofRows
private theorem box17503_3_gram365_run16_eq : (box17503_3_gram365_run8.bind (run row17503Orientation.signs 1 0x7291)) = box17503_3_gram365_run16 := by decide +kernel

private theorem box17503_3_gram365_run : box17503_3_gram363_right.bind (run row17503Orientation.signs 17 0x72917261973193212130321032a921a991a8a28591a46194718387a1a98193818231) = box17503_3_gram365_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x72917261973193212130321032a921a991a8a28591a46194718387a1a98193818231 box17503_3_gram365_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x72917261973193212130321032a921a991a8 box17503_3_gram365_run8_eq (box17503_3_gram365_run16_eq))

def box17503_3_gram365 : Tree 11 := .close 17 0x72917261973193212130321032a921a991a8a28591a46194718387a1a98193818231
private theorem box17503_3_gram365_checked : box17503_3_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram363_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram365_run (by decide +kernel)

def box17503_3_gram363 : Tree 11 := .split 34 0x321053a8729691a491a292a1a321a980218082a595a3a25391a293819081321053a8a38591a4a25342a1a031a321a98021804210321053a882a5a385a253908153a891a8 1 8 (71469227468993) box17503_3_gram364 box17503_3_gram365
private theorem box17503_3_gram363_checked : box17503_3_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram361_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram363_run box17503_3_gram363_left_eq box17503_3_gram363_right_eq box17503_3_gram364_checked box17503_3_gram365_checked

def box17503_3_gram361 : Tree 11 := .split 7 0x4081904191a484a1a981a041a321 8 10 (-170209619367750) box17503_3_gram362 box17503_3_gram363
private theorem box17503_3_gram361_checked : box17503_3_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram355_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram361_run box17503_3_gram361_left_eq box17503_3_gram361_right_eq box17503_3_gram362_checked box17503_3_gram363_checked

def box17503_3_gram355 : Tree 11 := .split 5 0x21806120321080312180 1 10 (170209619367749) box17503_3_gram356 box17503_3_gram361
private theorem box17503_3_gram355_checked : box17503_3_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram343_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram355_run box17503_3_gram355_left_eq box17503_3_gram355_right_eq box17503_3_gram356_checked box17503_3_gram361_checked

def box17503_3_gram343 : Tree 11 := .split 13 0x82a5a28591a4a980904182a5a28591a4408184a582a5a985a285 1 8 (46575634123925) box17503_3_gram344 box17503_3_gram355
theorem box17503_3_gram343_checked : box17503_3_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram342_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram343_run box17503_3_gram343_left_eq box17503_3_gram343_right_eq box17503_3_gram344_checked box17503_3_gram355_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

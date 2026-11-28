module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram558_left.bind (run row36647Orientation.signs 3 0x82a6a4968694))).map Grid.toRows)
private def box36647_13_gram559_run0 : Option (Grid 11) := box36647_13_gram559_run0Rows.map Grid.ofRows
private theorem box36647_13_gram559_run0_eq : (box36647_13_gram558_left.bind (run row36647Orientation.signs 3 0x82a6a4968694)) = box36647_13_gram559_run0 := by decide +kernel

private theorem box36647_13_gram559_run : box36647_13_gram558_left.bind (run row36647Orientation.signs 3 0x82a6a4968694) = box36647_13_gram559_run0 :=
  box36647_13_gram559_run0_eq

private def box36647_13_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram559_run0 0 0 5 6 (163102426405524) false).map Grid.toRows)
private def box36647_13_gram559_left : Option (Grid 11) := box36647_13_gram559_leftRows.map Grid.ofRows
private theorem box36647_13_gram559_left_eq : splitChild? row36647Orientation.signs box36647_13_gram559_run0 0 0 5 6 (163102426405524) false = box36647_13_gram559_left := by decide +kernel

private def box36647_13_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram559_run0 0 0 5 6 (163102426405524) true).map Grid.toRows)
private def box36647_13_gram559_right : Option (Grid 11) := box36647_13_gram559_rightRows.map Grid.ofRows
private theorem box36647_13_gram559_right_eq : splitChild? row36647Orientation.signs box36647_13_gram559_run0 0 0 5 6 (163102426405524) true = box36647_13_gram559_right := by decide +kernel

private def box36647_13_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram559_left.bind (run row36647Orientation.signs 3 0x42a621a5a265))).map Grid.toRows)
private def box36647_13_gram560_run0 : Option (Grid 11) := box36647_13_gram560_run0Rows.map Grid.ofRows
private theorem box36647_13_gram560_run0_eq : (box36647_13_gram559_left.bind (run row36647Orientation.signs 3 0x42a621a5a265)) = box36647_13_gram560_run0 := by decide +kernel

private theorem box36647_13_gram560_run : box36647_13_gram559_left.bind (run row36647Orientation.signs 3 0x42a621a5a265) = box36647_13_gram560_run0 :=
  box36647_13_gram560_run0_eq

private def box36647_13_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram560_run0 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram560_left : Option (Grid 11) := box36647_13_gram560_leftRows.map Grid.ofRows
private theorem box36647_13_gram560_left_eq : splitChild? row36647Orientation.signs box36647_13_gram560_run0 0 0 4 5 (14568752610477) false = box36647_13_gram560_left := by decide +kernel

private def box36647_13_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram560_run0 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram560_right : Option (Grid 11) := box36647_13_gram560_rightRows.map Grid.ofRows
private theorem box36647_13_gram560_right_eq : splitChild? row36647Orientation.signs box36647_13_gram560_run0 0 0 4 5 (14568752610477) true = box36647_13_gram560_right := by decide +kernel

private def box36647_13_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram560_left.bind (run row36647Orientation.signs 5 0x43a8a465605240515041))).map Grid.toRows)
private def box36647_13_gram561_run0 : Option (Grid 11) := box36647_13_gram561_run0Rows.map Grid.ofRows
private theorem box36647_13_gram561_run0_eq : (box36647_13_gram560_left.bind (run row36647Orientation.signs 5 0x43a8a465605240515041)) = box36647_13_gram561_run0 := by decide +kernel

private theorem box36647_13_gram561_run : box36647_13_gram560_left.bind (run row36647Orientation.signs 5 0x43a8a465605240515041) = box36647_13_gram561_run0 :=
  box36647_13_gram561_run0_eq

private def box36647_13_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram561_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram561_left : Option (Grid 11) := box36647_13_gram561_leftRows.map Grid.ofRows
private theorem box36647_13_gram561_left_eq : splitChild? row36647Orientation.signs box36647_13_gram561_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram561_left := by decide +kernel

private def box36647_13_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram561_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram561_right : Option (Grid 11) := box36647_13_gram561_rightRows.map Grid.ofRows
private theorem box36647_13_gram561_right_eq : splitChild? row36647Orientation.signs box36647_13_gram561_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram561_right := by decide +kernel

private def box36647_13_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram561_left.bind (run row36647Orientation.signs 8 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654815480546052904185a66384508486548054405185a6865485a68654506285a68065865485a6426586a4869461949564))).map Grid.toRows)
private def box36647_13_gram562_run0 : Option (Grid 11) := box36647_13_gram562_run0Rows.map Grid.ofRows
private theorem box36647_13_gram562_run0_eq : (box36647_13_gram561_left.bind (run row36647Orientation.signs 8 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654815480546052904185a66384508486548054405185a6865485a68654506285a68065865485a6426586a4869461949564)) = box36647_13_gram562_run0 := by decide +kernel

private def box36647_13_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram562_run0.bind (run row36647Orientation.signs 8 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654815480546052904185a66384508486548054405185a6865485a68654506285a6))).map Grid.toRows)
private def box36647_13_gram562_run8 : Option (Grid 11) := box36647_13_gram562_run8Rows.map Grid.ofRows
private theorem box36647_13_gram562_run8_eq : (box36647_13_gram562_run0.bind (run row36647Orientation.signs 8 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654815480546052904185a66384508486548054405185a6865485a68654506285a6)) = box36647_13_gram562_run8 := by decide +kernel

private def box36647_13_gram562_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram562_run8.bind (run row36647Orientation.signs 8 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654815480546052904185a6638450848654))).map Grid.toRows)
private def box36647_13_gram562_run16 : Option (Grid 11) := box36647_13_gram562_run16Rows.map Grid.ofRows
private theorem box36647_13_gram562_run16_eq : (box36647_13_gram562_run8.bind (run row36647Orientation.signs 8 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654815480546052904185a6638450848654)) = box36647_13_gram562_run16 := by decide +kernel

private def box36647_13_gram562_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram562_run16.bind (run row36647Orientation.signs 8 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654))).map Grid.toRows)
private def box36647_13_gram562_run24 : Option (Grid 11) := box36647_13_gram562_run24Rows.map Grid.ofRows
private theorem box36647_13_gram562_run24_eq : (box36647_13_gram562_run16.bind (run row36647Orientation.signs 8 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654)) = box36647_13_gram562_run24 := by decide +kernel

private def box36647_13_gram562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram562_run24.bind (run row36647Orientation.signs 8 0x86a086306320a0986384a0834382a06290626052a32132803270316063208210508680657062506260523180))).map Grid.toRows)
private def box36647_13_gram562_run32 : Option (Grid 11) := box36647_13_gram562_run32Rows.map Grid.ofRows
private theorem box36647_13_gram562_run32_eq : (box36647_13_gram562_run24.bind (run row36647Orientation.signs 8 0x86a086306320a0986384a0834382a06290626052a32132803270316063208210508680657062506260523180)) = box36647_13_gram562_run32 := by decide +kernel

private def box36647_13_gram562_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram562_run32.bind (run row36647Orientation.signs 8 0x86a086306320a0986384a0834382a06290626052a321328032703160))).map Grid.toRows)
private def box36647_13_gram562_run40 : Option (Grid 11) := box36647_13_gram562_run40Rows.map Grid.ofRows
private theorem box36647_13_gram562_run40_eq : (box36647_13_gram562_run32.bind (run row36647Orientation.signs 8 0x86a086306320a0986384a0834382a06290626052a321328032703160)) = box36647_13_gram562_run40 := by decide +kernel

private def box36647_13_gram562_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram562_run40.bind (run row36647Orientation.signs 6 0x86a086306320a0986384a083))).map Grid.toRows)
private def box36647_13_gram562_run48 : Option (Grid 11) := box36647_13_gram562_run48Rows.map Grid.ofRows
private theorem box36647_13_gram562_run48_eq : (box36647_13_gram562_run40.bind (run row36647Orientation.signs 6 0x86a086306320a0986384a083)) = box36647_13_gram562_run48 := by decide +kernel

private theorem box36647_13_gram562_run : box36647_13_gram561_left.bind (run row36647Orientation.signs 54 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654815480546052904185a66384508486548054405185a6865485a68654506285a68065865485a6426586a4869461949564) = box36647_13_gram562_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654815480546052904185a66384508486548054405185a6865485a68654506285a68065865485a6426586a4869461949564 box36647_13_gram562_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654815480546052904185a66384508486548054405185a6865485a68654506285a6 box36647_13_gram562_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654815480546052904185a6638450848654 box36647_13_gram562_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654 box36647_13_gram562_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x86a086306320a0986384a0834382a06290626052a32132803270316063208210508680657062506260523180 box36647_13_gram562_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x86a086306320a0986384a0834382a06290626052a321328032703160 box36647_13_gram562_run40_eq (box36647_13_gram562_run48_eq))))))

def box36647_13_gram562 : Tree 11 := .close 54 0x86a086306320a0986384a0834382a06290626052a3213280327031606320821050868065706250626052318082a985a692a6a9865086508498548654815480546052904185a66384508486548054405185a6865485a68654506285a68065865485a6426586a4869461949564
private theorem box36647_13_gram562_checked : box36647_13_gram562.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram561_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram562_run (by decide +kernel)

private def box36647_13_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram561_right.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a342821085a6508686548154315443828542821085a6806586548254815485a68654904185a686a491542154a465426595646154))).map Grid.toRows)
private def box36647_13_gram563_run0 : Option (Grid 11) := box36647_13_gram563_run0Rows.map Grid.ofRows
private theorem box36647_13_gram563_run0_eq : (box36647_13_gram561_right.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a342821085a6508686548154315443828542821085a6806586548254815485a68654904185a686a491542154a465426595646154)) = box36647_13_gram563_run0 := by decide +kernel

private def box36647_13_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram563_run0.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a342821085a6508686548154315443828542821085a6806586548254815485a686549041))).map Grid.toRows)
private def box36647_13_gram563_run8 : Option (Grid 11) := box36647_13_gram563_run8Rows.map Grid.ofRows
private theorem box36647_13_gram563_run8_eq : (box36647_13_gram563_run0.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a342821085a6508686548154315443828542821085a6806586548254815485a686549041)) = box36647_13_gram563_run8 := by decide +kernel

private def box36647_13_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram563_run8.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a342821085a65086865481543154438285428210))).map Grid.toRows)
private def box36647_13_gram563_run16 : Option (Grid 11) := box36647_13_gram563_run16Rows.map Grid.ofRows
private theorem box36647_13_gram563_run16_eq : (box36647_13_gram563_run8.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a342821085a65086865481543154438285428210)) = box36647_13_gram563_run16 := by decide +kernel

private def box36647_13_gram563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram563_run16.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a3428210))).map Grid.toRows)
private def box36647_13_gram563_run24 : Option (Grid 11) := box36647_13_gram563_run24Rows.map Grid.ofRows
private theorem box36647_13_gram563_run24_eq : (box36647_13_gram563_run16.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a3428210)) = box36647_13_gram563_run24 := by decide +kernel

private def box36647_13_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram563_run24.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a8))).map Grid.toRows)
private def box36647_13_gram563_run32 : Option (Grid 11) := box36647_13_gram563_run32Rows.map Grid.ofRows
private theorem box36647_13_gram563_run32_eq : (box36647_13_gram563_run24.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a8)) = box36647_13_gram563_run32 := by decide +kernel

private def box36647_13_gram563_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram563_run32.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062))).map Grid.toRows)
private def box36647_13_gram563_run40 : Option (Grid 11) := box36647_13_gram563_run40Rows.map Grid.ofRows
private theorem box36647_13_gram563_run40_eq : (box36647_13_gram563_run32.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062)) = box36647_13_gram563_run40 := by decide +kernel

private def box36647_13_gram563_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram563_run40.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065))).map Grid.toRows)
private def box36647_13_gram563_run48 : Option (Grid 11) := box36647_13_gram563_run48Rows.map Grid.ofRows
private theorem box36647_13_gram563_run48_eq : (box36647_13_gram563_run40.bind (run row36647Orientation.signs 8 0x3241432121a03280316063208210a098a98643858065)) = box36647_13_gram563_run48 := by decide +kernel

private def box36647_13_gram563_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram563_run48.bind (run row36647Orientation.signs 3 0x3241432121a0))).map Grid.toRows)
private def box36647_13_gram563_run56 : Option (Grid 11) := box36647_13_gram563_run56Rows.map Grid.ofRows
private theorem box36647_13_gram563_run56_eq : (box36647_13_gram563_run48.bind (run row36647Orientation.signs 3 0x3241432121a0)) = box36647_13_gram563_run56 := by decide +kernel

private theorem box36647_13_gram563_run : box36647_13_gram561_right.bind (run row36647Orientation.signs 59 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a342821085a6508686548154315443828542821085a6806586548254815485a68654904185a686a491542154a465426595646154) = box36647_13_gram563_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a342821085a6508686548154315443828542821085a6806586548254815485a68654904185a686a491542154a465426595646154 box36647_13_gram563_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a342821085a6508686548154315443828542821085a6806586548254815485a686549041 box36647_13_gram563_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a342821085a65086865481543154438285428210 box36647_13_gram563_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a3428210 box36647_13_gram563_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a8 box36647_13_gram563_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062 box36647_13_gram563_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x3241432121a03280316063208210a098a98643858065 box36647_13_gram563_run48_eq (box36647_13_gram563_run56_eq)))))))

def box36647_13_gram563 : Tree 11 := .close 59 0x3241432121a03280316063208210a098a98643858065638498548654825481549054a0835062a05260524052854253425341821043a885a650868065865460528542a342821085a6508686548154315443828542821085a6806586548254815485a68654904185a686a491542154a465426595646154
private theorem box36647_13_gram563_checked : box36647_13_gram563.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram561_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram563_run (by decide +kernel)

def box36647_13_gram561 : Tree 11 := .split 5 0x43a8a465605240515041 4 6 (-187858038704700) box36647_13_gram562 box36647_13_gram563
private theorem box36647_13_gram561_checked : box36647_13_gram561.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram560_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram561_run box36647_13_gram561_left_eq box36647_13_gram561_right_eq box36647_13_gram562_checked box36647_13_gram563_checked

private def box36647_13_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram560_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_13_gram564_run0 : Option (Grid 11) := box36647_13_gram564_run0Rows.map Grid.ofRows
private theorem box36647_13_gram564_run0_eq : (box36647_13_gram560_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_13_gram564_run0 := by decide +kernel

private theorem box36647_13_gram564_run : box36647_13_gram560_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_13_gram564_run0 :=
  box36647_13_gram564_run0_eq

private def box36647_13_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram564_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram564_left : Option (Grid 11) := box36647_13_gram564_leftRows.map Grid.ofRows
private theorem box36647_13_gram564_left_eq : splitChild? row36647Orientation.signs box36647_13_gram564_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram564_left := by decide +kernel

private def box36647_13_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram564_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram564_right : Option (Grid 11) := box36647_13_gram564_rightRows.map Grid.ofRows
private theorem box36647_13_gram564_right_eq : splitChild? row36647Orientation.signs box36647_13_gram564_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram564_right := by decide +kernel

private def box36647_13_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram564_left.bind (run row36647Orientation.signs 8 0x85a6867282a9a964985485a6a46586949564))).map Grid.toRows)
private def box36647_13_gram565_run0 : Option (Grid 11) := box36647_13_gram565_run0Rows.map Grid.ofRows
private theorem box36647_13_gram565_run0_eq : (box36647_13_gram564_left.bind (run row36647Orientation.signs 8 0x85a6867282a9a964985485a6a46586949564)) = box36647_13_gram565_run0 := by decide +kernel

private def box36647_13_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram565_run0.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_13_gram565_run8 : Option (Grid 11) := box36647_13_gram565_run8Rows.map Grid.ofRows
private theorem box36647_13_gram565_run8_eq : (box36647_13_gram565_run0.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_13_gram565_run8 := by decide +kernel

private theorem box36647_13_gram565_run : box36647_13_gram564_left.bind (run row36647Orientation.signs 9 0x85a6867282a9a964985485a6a46586949564) = box36647_13_gram565_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x85a6867282a9a964985485a6a46586949564 box36647_13_gram565_run0_eq (box36647_13_gram565_run8_eq)

private def box36647_13_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram565_run8 0 0 4 5 (20757655685270) false).map Grid.toRows)
private def box36647_13_gram565_left : Option (Grid 11) := box36647_13_gram565_leftRows.map Grid.ofRows
private theorem box36647_13_gram565_left_eq : splitChild? row36647Orientation.signs box36647_13_gram565_run8 0 0 4 5 (20757655685270) false = box36647_13_gram565_left := by decide +kernel

private def box36647_13_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram565_run8 0 0 4 5 (20757655685270) true).map Grid.toRows)
private def box36647_13_gram565_right : Option (Grid 11) := box36647_13_gram565_rightRows.map Grid.ofRows
private theorem box36647_13_gram565_right_eq : splitChild? row36647Orientation.signs box36647_13_gram565_run8 0 0 4 5 (20757655685270) true = box36647_13_gram565_right := by decide +kernel

private def box36647_13_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram565_left.bind (run row36647Orientation.signs 8 0x6052405185a686545062605285a6865485a6865492549154506185a6426561949564865481546154))).map Grid.toRows)
private def box36647_13_gram566_run0 : Option (Grid 11) := box36647_13_gram566_run0Rows.map Grid.ofRows
private theorem box36647_13_gram566_run0_eq : (box36647_13_gram565_left.bind (run row36647Orientation.signs 8 0x6052405185a686545062605285a6865485a6865492549154506185a6426561949564865481546154)) = box36647_13_gram566_run0 := by decide +kernel

private def box36647_13_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram566_run0.bind (run row36647Orientation.signs 8 0x6052405185a686545062605285a6865485a6865492549154))).map Grid.toRows)
private def box36647_13_gram566_run8 : Option (Grid 11) := box36647_13_gram566_run8Rows.map Grid.ofRows
private theorem box36647_13_gram566_run8_eq : (box36647_13_gram566_run0.bind (run row36647Orientation.signs 8 0x6052405185a686545062605285a6865485a6865492549154)) = box36647_13_gram566_run8 := by decide +kernel

private def box36647_13_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram566_run8.bind (run row36647Orientation.signs 4 0x6052405185a68654))).map Grid.toRows)
private def box36647_13_gram566_run16 : Option (Grid 11) := box36647_13_gram566_run16Rows.map Grid.ofRows
private theorem box36647_13_gram566_run16_eq : (box36647_13_gram566_run8.bind (run row36647Orientation.signs 4 0x6052405185a68654)) = box36647_13_gram566_run16 := by decide +kernel

private theorem box36647_13_gram566_run : box36647_13_gram565_left.bind (run row36647Orientation.signs 20 0x6052405185a686545062605285a6865485a6865492549154506185a6426561949564865481546154) = box36647_13_gram566_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x6052405185a686545062605285a6865485a6865492549154506185a6426561949564865481546154 box36647_13_gram566_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x6052405185a686545062605285a6865485a6865492549154 box36647_13_gram566_run8_eq (box36647_13_gram566_run16_eq))

private def box36647_13_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram566_run16 0 0 4 6 (-194046941779494) false).map Grid.toRows)
private def box36647_13_gram566_left : Option (Grid 11) := box36647_13_gram566_leftRows.map Grid.ofRows
private theorem box36647_13_gram566_left_eq : splitChild? row36647Orientation.signs box36647_13_gram566_run16 0 0 4 6 (-194046941779494) false = box36647_13_gram566_left := by decide +kernel

private def box36647_13_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram566_run16 0 0 4 6 (-194046941779494) true).map Grid.toRows)
private def box36647_13_gram566_right : Option (Grid 11) := box36647_13_gram566_rightRows.map Grid.ofRows
private theorem box36647_13_gram566_right_eq : splitChild? row36647Orientation.signs box36647_13_gram566_run16 0 0 4 6 (-194046941779494) true = box36647_13_gram566_right := by decide +kernel

private def box36647_13_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram566_left.bind (run row36647Orientation.signs 8 0x5084504240818120821082a985a68195216580656194a96498548654915450626052506185a6a465869461949564))).map Grid.toRows)
private def box36647_13_gram567_run0 : Option (Grid 11) := box36647_13_gram567_run0Rows.map Grid.ofRows
private theorem box36647_13_gram567_run0_eq : (box36647_13_gram566_left.bind (run row36647Orientation.signs 8 0x5084504240818120821082a985a68195216580656194a96498548654915450626052506185a6a465869461949564)) = box36647_13_gram567_run0 := by decide +kernel

private def box36647_13_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram567_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821082a985a68195216580656194a964985486549154))).map Grid.toRows)
private def box36647_13_gram567_run8 : Option (Grid 11) := box36647_13_gram567_run8Rows.map Grid.ofRows
private theorem box36647_13_gram567_run8_eq : (box36647_13_gram567_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821082a985a68195216580656194a964985486549154)) = box36647_13_gram567_run8 := by decide +kernel

private def box36647_13_gram567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram567_run8.bind (run row36647Orientation.signs 7 0x5084504240818120821082a985a6))).map Grid.toRows)
private def box36647_13_gram567_run16 : Option (Grid 11) := box36647_13_gram567_run16Rows.map Grid.ofRows
private theorem box36647_13_gram567_run16_eq : (box36647_13_gram567_run8.bind (run row36647Orientation.signs 7 0x5084504240818120821082a985a6)) = box36647_13_gram567_run16 := by decide +kernel

private theorem box36647_13_gram567_run : box36647_13_gram566_left.bind (run row36647Orientation.signs 23 0x5084504240818120821082a985a68195216580656194a96498548654915450626052506185a6a465869461949564) = box36647_13_gram567_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x5084504240818120821082a985a68195216580656194a96498548654915450626052506185a6a465869461949564 box36647_13_gram567_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x5084504240818120821082a985a68195216580656194a964985486549154 box36647_13_gram567_run8_eq (box36647_13_gram567_run16_eq))

def box36647_13_gram567 : Tree 11 := .close 23 0x5084504240818120821082a985a68195216580656194a96498548654915450626052506185a6a465869461949564
private theorem box36647_13_gram567_checked : box36647_13_gram567.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram566_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram567_run (by decide +kernel)

private def box36647_13_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram566_right.bind (run row36647Orientation.signs 8 0x408540655084605250424081506180418120821082a985a6a986819542652165806561949564985486546154))).map Grid.toRows)
private def box36647_13_gram568_run0 : Option (Grid 11) := box36647_13_gram568_run0Rows.map Grid.ofRows
private theorem box36647_13_gram568_run0_eq : (box36647_13_gram566_right.bind (run row36647Orientation.signs 8 0x408540655084605250424081506180418120821082a985a6a986819542652165806561949564985486546154)) = box36647_13_gram568_run0 := by decide +kernel

private def box36647_13_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram568_run0.bind (run row36647Orientation.signs 8 0x408540655084605250424081506180418120821082a985a6a9868195))).map Grid.toRows)
private def box36647_13_gram568_run8 : Option (Grid 11) := box36647_13_gram568_run8Rows.map Grid.ofRows
private theorem box36647_13_gram568_run8_eq : (box36647_13_gram568_run0.bind (run row36647Orientation.signs 8 0x408540655084605250424081506180418120821082a985a6a9868195)) = box36647_13_gram568_run8 := by decide +kernel

private def box36647_13_gram568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram568_run8.bind (run row36647Orientation.signs 6 0x408540655084605250424081))).map Grid.toRows)
private def box36647_13_gram568_run16 : Option (Grid 11) := box36647_13_gram568_run16Rows.map Grid.ofRows
private theorem box36647_13_gram568_run16_eq : (box36647_13_gram568_run8.bind (run row36647Orientation.signs 6 0x408540655084605250424081)) = box36647_13_gram568_run16 := by decide +kernel

private theorem box36647_13_gram568_run : box36647_13_gram566_right.bind (run row36647Orientation.signs 22 0x408540655084605250424081506180418120821082a985a6a986819542652165806561949564985486546154) = box36647_13_gram568_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x408540655084605250424081506180418120821082a985a6a986819542652165806561949564985486546154 box36647_13_gram568_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x408540655084605250424081506180418120821082a985a6a9868195 box36647_13_gram568_run8_eq (box36647_13_gram568_run16_eq))

def box36647_13_gram568 : Tree 11 := .close 22 0x408540655084605250424081506180418120821082a985a6a986819542652165806561949564985486546154
private theorem box36647_13_gram568_checked : box36647_13_gram568.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram566_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram568_run (by decide +kernel)

def box36647_13_gram566 : Tree 11 := .split 20 0x6052405185a686545062605285a6865485a6865492549154506185a6426561949564865481546154 4 6 (-194046941779494) box36647_13_gram567 box36647_13_gram568
private theorem box36647_13_gram566_checked : box36647_13_gram566.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram565_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram566_run box36647_13_gram566_left_eq box36647_13_gram566_right_eq box36647_13_gram567_checked box36647_13_gram568_checked

private def box36647_13_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram565_right.bind (run row36647Orientation.signs 8 0x9041805440519854823085a9a9618065619486549154a06250626052506185a6619495648654915481546154))).map Grid.toRows)
private def box36647_13_gram569_run0 : Option (Grid 11) := box36647_13_gram569_run0Rows.map Grid.ofRows
private theorem box36647_13_gram569_run0_eq : (box36647_13_gram565_right.bind (run row36647Orientation.signs 8 0x9041805440519854823085a9a9618065619486549154a06250626052506185a6619495648654915481546154)) = box36647_13_gram569_run0 := by decide +kernel

private def box36647_13_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram569_run0.bind (run row36647Orientation.signs 8 0x9041805440519854823085a9a9618065619486549154a06250626052))).map Grid.toRows)
private def box36647_13_gram569_run8 : Option (Grid 11) := box36647_13_gram569_run8Rows.map Grid.ofRows
private theorem box36647_13_gram569_run8_eq : (box36647_13_gram569_run0.bind (run row36647Orientation.signs 8 0x9041805440519854823085a9a9618065619486549154a06250626052)) = box36647_13_gram569_run8 := by decide +kernel

private def box36647_13_gram569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram569_run8.bind (run row36647Orientation.signs 6 0x9041805440519854823085a9))).map Grid.toRows)
private def box36647_13_gram569_run16 : Option (Grid 11) := box36647_13_gram569_run16Rows.map Grid.ofRows
private theorem box36647_13_gram569_run16_eq : (box36647_13_gram569_run8.bind (run row36647Orientation.signs 6 0x9041805440519854823085a9)) = box36647_13_gram569_run16 := by decide +kernel

private theorem box36647_13_gram569_run : box36647_13_gram565_right.bind (run row36647Orientation.signs 22 0x9041805440519854823085a9a9618065619486549154a06250626052506185a6619495648654915481546154) = box36647_13_gram569_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x9041805440519854823085a9a9618065619486549154a06250626052506185a6619495648654915481546154 box36647_13_gram569_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x9041805440519854823085a9a9618065619486549154a06250626052 box36647_13_gram569_run8_eq (box36647_13_gram569_run16_eq))

private def box36647_13_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram569_run16 0 0 4 6 (-194046941779494) false).map Grid.toRows)
private def box36647_13_gram569_left : Option (Grid 11) := box36647_13_gram569_leftRows.map Grid.ofRows
private theorem box36647_13_gram569_left_eq : splitChild? row36647Orientation.signs box36647_13_gram569_run16 0 0 4 6 (-194046941779494) false = box36647_13_gram569_left := by decide +kernel

private def box36647_13_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram569_run16 0 0 4 6 (-194046941779494) true).map Grid.toRows)
private def box36647_13_gram569_right : Option (Grid 11) := box36647_13_gram569_rightRows.map Grid.ofRows
private theorem box36647_13_gram569_right_eq : splitChild? row36647Orientation.signs box36647_13_gram569_run16 0 0 4 6 (-194046941779494) true = box36647_13_gram569_right := by decide +kernel

private def box36647_13_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram569_left.bind (run row36647Orientation.signs 8 0x508450825042408140518041502121808120821085a982a9a9618041812082a981a64265a1652165869495646154))).map Grid.toRows)
private def box36647_13_gram570_run0 : Option (Grid 11) := box36647_13_gram570_run0Rows.map Grid.ofRows
private theorem box36647_13_gram570_run0_eq : (box36647_13_gram569_left.bind (run row36647Orientation.signs 8 0x508450825042408140518041502121808120821085a982a9a9618041812082a981a64265a1652165869495646154)) = box36647_13_gram570_run0 := by decide +kernel

private def box36647_13_gram570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram570_run0.bind (run row36647Orientation.signs 8 0x508450825042408140518041502121808120821085a982a9a96180418120))).map Grid.toRows)
private def box36647_13_gram570_run8 : Option (Grid 11) := box36647_13_gram570_run8Rows.map Grid.ofRows
private theorem box36647_13_gram570_run8_eq : (box36647_13_gram570_run0.bind (run row36647Orientation.signs 8 0x508450825042408140518041502121808120821085a982a9a96180418120)) = box36647_13_gram570_run8 := by decide +kernel

private def box36647_13_gram570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram570_run8.bind (run row36647Orientation.signs 7 0x5084508250424081405180415021))).map Grid.toRows)
private def box36647_13_gram570_run16 : Option (Grid 11) := box36647_13_gram570_run16Rows.map Grid.ofRows
private theorem box36647_13_gram570_run16_eq : (box36647_13_gram570_run8.bind (run row36647Orientation.signs 7 0x5084508250424081405180415021)) = box36647_13_gram570_run16 := by decide +kernel

private theorem box36647_13_gram570_run : box36647_13_gram569_left.bind (run row36647Orientation.signs 23 0x508450825042408140518041502121808120821085a982a9a9618041812082a981a64265a1652165869495646154) = box36647_13_gram570_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x508450825042408140518041502121808120821085a982a9a9618041812082a981a64265a1652165869495646154 box36647_13_gram570_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x508450825042408140518041502121808120821085a982a9a96180418120 box36647_13_gram570_run8_eq (box36647_13_gram570_run16_eq))

def box36647_13_gram570 : Tree 11 := .close 23 0x508450825042408140518041502121808120821085a982a9a9618041812082a981a64265a1652165869495646154
private theorem box36647_13_gram570_checked : box36647_13_gram570.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram569_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram570_run (by decide +kernel)

private def box36647_13_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram569_right.bind (run row36647Orientation.signs 8 0x805450828542408140518541804182908120821082a990a898549254a961a06190615061405180415021812085a982a981a64265a165216595646154))).map Grid.toRows)
private def box36647_13_gram571_run0 : Option (Grid 11) := box36647_13_gram571_run0Rows.map Grid.ofRows
private theorem box36647_13_gram571_run0_eq : (box36647_13_gram569_right.bind (run row36647Orientation.signs 8 0x805450828542408140518541804182908120821082a990a898549254a961a06190615061405180415021812085a982a981a64265a165216595646154)) = box36647_13_gram571_run0 := by decide +kernel

private def box36647_13_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram571_run0.bind (run row36647Orientation.signs 8 0x805450828542408140518541804182908120821082a990a898549254a961a061906150614051804150218120))).map Grid.toRows)
private def box36647_13_gram571_run8 : Option (Grid 11) := box36647_13_gram571_run8Rows.map Grid.ofRows
private theorem box36647_13_gram571_run8_eq : (box36647_13_gram571_run0.bind (run row36647Orientation.signs 8 0x805450828542408140518541804182908120821082a990a898549254a961a061906150614051804150218120)) = box36647_13_gram571_run8 := by decide +kernel

private def box36647_13_gram571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram571_run8.bind (run row36647Orientation.signs 8 0x805450828542408140518541804182908120821082a990a898549254))).map Grid.toRows)
private def box36647_13_gram571_run16 : Option (Grid 11) := box36647_13_gram571_run16Rows.map Grid.ofRows
private theorem box36647_13_gram571_run16_eq : (box36647_13_gram571_run8.bind (run row36647Orientation.signs 8 0x805450828542408140518541804182908120821082a990a898549254)) = box36647_13_gram571_run16 := by decide +kernel

private def box36647_13_gram571_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram571_run16.bind (run row36647Orientation.signs 6 0x805450828542408140518541))).map Grid.toRows)
private def box36647_13_gram571_run24 : Option (Grid 11) := box36647_13_gram571_run24Rows.map Grid.ofRows
private theorem box36647_13_gram571_run24_eq : (box36647_13_gram571_run16.bind (run row36647Orientation.signs 6 0x805450828542408140518541)) = box36647_13_gram571_run24 := by decide +kernel

private theorem box36647_13_gram571_run : box36647_13_gram569_right.bind (run row36647Orientation.signs 30 0x805450828542408140518541804182908120821082a990a898549254a961a06190615061405180415021812085a982a981a64265a165216595646154) = box36647_13_gram571_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x805450828542408140518541804182908120821082a990a898549254a961a06190615061405180415021812085a982a981a64265a165216595646154 box36647_13_gram571_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x805450828542408140518541804182908120821082a990a898549254a961a061906150614051804150218120 box36647_13_gram571_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x805450828542408140518541804182908120821082a990a898549254 box36647_13_gram571_run16_eq (box36647_13_gram571_run24_eq)))

def box36647_13_gram571 : Tree 11 := .close 30 0x805450828542408140518541804182908120821082a990a898549254a961a06190615061405180415021812085a982a981a64265a165216595646154
private theorem box36647_13_gram571_checked : box36647_13_gram571.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram569_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram571_run (by decide +kernel)

def box36647_13_gram569 : Tree 11 := .split 22 0x9041805440519854823085a9a9618065619486549154a06250626052506185a6619495648654915481546154 4 6 (-194046941779494) box36647_13_gram570 box36647_13_gram571
private theorem box36647_13_gram569_checked : box36647_13_gram569.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram565_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram569_run box36647_13_gram569_left_eq box36647_13_gram569_right_eq box36647_13_gram570_checked box36647_13_gram571_checked

def box36647_13_gram565 : Tree 11 := .split 9 0x85a6867282a9a964985485a6a46586949564 4 5 (20757655685270) box36647_13_gram566 box36647_13_gram569
private theorem box36647_13_gram565_checked : box36647_13_gram565.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram564_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram565_run box36647_13_gram565_left_eq box36647_13_gram565_right_eq box36647_13_gram566_checked box36647_13_gram569_checked

private def box36647_13_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram564_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865460525061506261526052506185a6216586a46194915421a6a4654265619495646154))).map Grid.toRows)
private def box36647_13_gram572_run0 : Option (Grid 11) := box36647_13_gram572_run0Rows.map Grid.ofRows
private theorem box36647_13_gram572_run0_eq : (box36647_13_gram564_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865460525061506261526052506185a6216586a46194915421a6a4654265619495646154)) = box36647_13_gram572_run0 := by decide +kernel

private def box36647_13_gram572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram572_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865460525061506261526052506185a6216586a4))).map Grid.toRows)
private def box36647_13_gram572_run8 : Option (Grid 11) := box36647_13_gram572_run8Rows.map Grid.ofRows
private theorem box36647_13_gram572_run8_eq : (box36647_13_gram572_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865460525061506261526052506185a6216586a4)) = box36647_13_gram572_run8 := by decide +kernel

private def box36647_13_gram572_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram572_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a686546052))).map Grid.toRows)
private def box36647_13_gram572_run16 : Option (Grid 11) := box36647_13_gram572_run16Rows.map Grid.ofRows
private theorem box36647_13_gram572_run16_eq : (box36647_13_gram572_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a686546052)) = box36647_13_gram572_run16 := by decide +kernel

private theorem box36647_13_gram572_run : box36647_13_gram564_right.bind (run row36647Orientation.signs 23 0x85a6865485a6865485a6865460525061506261526052506185a6216586a46194915421a6a4654265619495646154) = box36647_13_gram572_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a6865485a6865485a6865460525061506261526052506185a6216586a46194915421a6a4654265619495646154 box36647_13_gram572_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865460525061506261526052506185a6216586a4 box36647_13_gram572_run8_eq (box36647_13_gram572_run16_eq))

private def box36647_13_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram572_run16 0 0 4 5 (20757655685270) false).map Grid.toRows)
private def box36647_13_gram572_left : Option (Grid 11) := box36647_13_gram572_leftRows.map Grid.ofRows
private theorem box36647_13_gram572_left_eq : splitChild? row36647Orientation.signs box36647_13_gram572_run16 0 0 4 5 (20757655685270) false = box36647_13_gram572_left := by decide +kernel

private def box36647_13_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram572_run16 0 0 4 5 (20757655685270) true).map Grid.toRows)
private def box36647_13_gram572_right : Option (Grid 11) := box36647_13_gram572_rightRows.map Grid.ofRows
private theorem box36647_13_gram572_right_eq : splitChild? row36647Orientation.signs box36647_13_gram572_run16 0 0 4 5 (20757655685270) true = box36647_13_gram572_right := by decide +kernel

private def box36647_13_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram572_left.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a6985486542154805450614051502185a62165a964865461546052506185a6a465426580656194956486549154815461544251))).map Grid.toRows)
private def box36647_13_gram573_run0 : Option (Grid 11) := box36647_13_gram573_run0Rows.map Grid.ofRows
private theorem box36647_13_gram573_run0_eq : (box36647_13_gram572_left.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a6985486542154805450614051502185a62165a964865461546052506185a6a465426580656194956486549154815461544251)) = box36647_13_gram573_run0 := by decide +kernel

private def box36647_13_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram573_run0.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a6985486542154805450614051502185a62165a964865461546052506185a6a4654265))).map Grid.toRows)
private def box36647_13_gram573_run8 : Option (Grid 11) := box36647_13_gram573_run8Rows.map Grid.ofRows
private theorem box36647_13_gram573_run8_eq : (box36647_13_gram573_run0.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a6985486542154805450614051502185a62165a964865461546052506185a6a4654265)) = box36647_13_gram573_run8 := by decide +kernel

private def box36647_13_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram573_run8.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a6985486542154805450614051502185a62165))).map Grid.toRows)
private def box36647_13_gram573_run16 : Option (Grid 11) := box36647_13_gram573_run16Rows.map Grid.ofRows
private theorem box36647_13_gram573_run16_eq : (box36647_13_gram573_run8.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a6985486542154805450614051502185a62165)) = box36647_13_gram573_run16 := by decide +kernel

private def box36647_13_gram573_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram573_run16.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a69854))).map Grid.toRows)
private def box36647_13_gram573_run24 : Option (Grid 11) := box36647_13_gram573_run24Rows.map Grid.ofRows
private theorem box36647_13_gram573_run24_eq : (box36647_13_gram573_run16.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a69854)) = box36647_13_gram573_run24 := by decide +kernel

private def box36647_13_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram573_run24.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152))).map Grid.toRows)
private def box36647_13_gram573_run32 : Option (Grid 11) := box36647_13_gram573_run32Rows.map Grid.ofRows
private theorem box36647_13_gram573_run32_eq : (box36647_13_gram573_run24.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152)) = box36647_13_gram573_run32 := by decide +kernel

private def box36647_13_gram573_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram573_run32.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052854250424081506180418120821082a9))).map Grid.toRows)
private def box36647_13_gram573_run40 : Option (Grid 11) := box36647_13_gram573_run40Rows.map Grid.ofRows
private theorem box36647_13_gram573_run40_eq : (box36647_13_gram573_run32.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052854250424081506180418120821082a9)) = box36647_13_gram573_run40 := by decide +kernel

private def box36647_13_gram573_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram573_run40.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052))).map Grid.toRows)
private def box36647_13_gram573_run48 : Option (Grid 11) := box36647_13_gram573_run48Rows.map Grid.ofRows
private theorem box36647_13_gram573_run48_eq : (box36647_13_gram573_run40.bind (run row36647Orientation.signs 8 0x6098908686a5908560855084985490546052)) = box36647_13_gram573_run48 := by decide +kernel

private def box36647_13_gram573_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram573_run48.bind (run row36647Orientation.signs 1 0x6098))).map Grid.toRows)
private def box36647_13_gram573_run56 : Option (Grid 11) := box36647_13_gram573_run56Rows.map Grid.ofRows
private theorem box36647_13_gram573_run56_eq : (box36647_13_gram573_run48.bind (run row36647Orientation.signs 1 0x6098)) = box36647_13_gram573_run56 := by decide +kernel

private theorem box36647_13_gram573_run : box36647_13_gram572_left.bind (run row36647Orientation.signs 57 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a6985486542154805450614051502185a62165a964865461546052506185a6a465426580656194956486549154815461544251) = box36647_13_gram573_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a6985486542154805450614051502185a62165a964865461546052506185a6a465426580656194956486549154815461544251 box36647_13_gram573_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a6985486542154805450614051502185a62165a964865461546052506185a6a4654265 box36647_13_gram573_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a6985486542154805450614051502185a62165 box36647_13_gram573_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a69854 box36647_13_gram573_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152 box36647_13_gram573_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x6098908686a5908560855084985490546052854250424081506180418120821082a9 box36647_13_gram573_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x6098908686a5908560855084985490546052 box36647_13_gram573_run48_eq (box36647_13_gram573_run56_eq)))))))

def box36647_13_gram573 : Tree 11 := .close 57 0x6098908686a5908560855084985490546052854250424081506180418120821082a985a681a6a16598548654815480546152854240515021821082a985a681a6985486542154805450614051502185a62165a964865461546052506185a6a465426580656194956486549154815461544251
private theorem box36647_13_gram573_checked : box36647_13_gram573.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram572_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram573_run (by decide +kernel)

private def box36647_13_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram572_right.bind (run row36647Orientation.signs 8 0x40a84085a065a084508460525042408180418120821085a982a981a6a16598548054a96150614051502185a686549254915461542154615285a642658065a96495648654815421544251))).map Grid.toRows)
private def box36647_13_gram574_run0 : Option (Grid 11) := box36647_13_gram574_run0Rows.map Grid.ofRows
private theorem box36647_13_gram574_run0_eq : (box36647_13_gram572_right.bind (run row36647Orientation.signs 8 0x40a84085a065a084508460525042408180418120821085a982a981a6a16598548054a96150614051502185a686549254915461542154615285a642658065a96495648654815421544251)) = box36647_13_gram574_run0 := by decide +kernel

private def box36647_13_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram574_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a084508460525042408180418120821085a982a981a6a16598548054a96150614051502185a686549254915461542154615285a6))).map Grid.toRows)
private def box36647_13_gram574_run8 : Option (Grid 11) := box36647_13_gram574_run8Rows.map Grid.ofRows
private theorem box36647_13_gram574_run8_eq : (box36647_13_gram574_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a084508460525042408180418120821085a982a981a6a16598548054a96150614051502185a686549254915461542154615285a6)) = box36647_13_gram574_run8 := by decide +kernel

private def box36647_13_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram574_run8.bind (run row36647Orientation.signs 8 0x40a84085a065a084508460525042408180418120821085a982a981a6a16598548054a961506140515021))).map Grid.toRows)
private def box36647_13_gram574_run16 : Option (Grid 11) := box36647_13_gram574_run16Rows.map Grid.ofRows
private theorem box36647_13_gram574_run16_eq : (box36647_13_gram574_run8.bind (run row36647Orientation.signs 8 0x40a84085a065a084508460525042408180418120821085a982a981a6a16598548054a961506140515021)) = box36647_13_gram574_run16 := by decide +kernel

private def box36647_13_gram574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram574_run16.bind (run row36647Orientation.signs 8 0x40a84085a065a084508460525042408180418120821085a982a9))).map Grid.toRows)
private def box36647_13_gram574_run24 : Option (Grid 11) := box36647_13_gram574_run24Rows.map Grid.ofRows
private theorem box36647_13_gram574_run24_eq : (box36647_13_gram574_run16.bind (run row36647Orientation.signs 8 0x40a84085a065a084508460525042408180418120821085a982a9)) = box36647_13_gram574_run24 := by decide +kernel

private def box36647_13_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram574_run24.bind (run row36647Orientation.signs 5 0x40a84085a065a0845084))).map Grid.toRows)
private def box36647_13_gram574_run32 : Option (Grid 11) := box36647_13_gram574_run32Rows.map Grid.ofRows
private theorem box36647_13_gram574_run32_eq : (box36647_13_gram574_run24.bind (run row36647Orientation.signs 5 0x40a84085a065a0845084)) = box36647_13_gram574_run32 := by decide +kernel

private theorem box36647_13_gram574_run : box36647_13_gram572_right.bind (run row36647Orientation.signs 37 0x40a84085a065a084508460525042408180418120821085a982a981a6a16598548054a96150614051502185a686549254915461542154615285a642658065a96495648654815421544251) = box36647_13_gram574_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x40a84085a065a084508460525042408180418120821085a982a981a6a16598548054a96150614051502185a686549254915461542154615285a642658065a96495648654815421544251 box36647_13_gram574_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x40a84085a065a084508460525042408180418120821085a982a981a6a16598548054a96150614051502185a686549254915461542154615285a6 box36647_13_gram574_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x40a84085a065a084508460525042408180418120821085a982a981a6a16598548054a961506140515021 box36647_13_gram574_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x40a84085a065a084508460525042408180418120821085a982a9 box36647_13_gram574_run24_eq (box36647_13_gram574_run32_eq))))

def box36647_13_gram574 : Tree 11 := .close 37 0x40a84085a065a084508460525042408180418120821085a982a981a6a16598548054a96150614051502185a686549254915461542154615285a642658065a96495648654815421544251
private theorem box36647_13_gram574_checked : box36647_13_gram574.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram572_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram574_run (by decide +kernel)

def box36647_13_gram572 : Tree 11 := .split 23 0x85a6865485a6865485a6865460525061506261526052506185a6216586a46194915421a6a4654265619495646154 4 5 (20757655685270) box36647_13_gram573 box36647_13_gram574
private theorem box36647_13_gram572_checked : box36647_13_gram572.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram564_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram572_run box36647_13_gram572_left_eq box36647_13_gram572_right_eq box36647_13_gram573_checked box36647_13_gram574_checked

def box36647_13_gram564 : Tree 11 := .split 2 0x91549564 4 6 (-187858038704700) box36647_13_gram565 box36647_13_gram572
private theorem box36647_13_gram564_checked : box36647_13_gram564.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram560_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram564_run box36647_13_gram564_left_eq box36647_13_gram564_right_eq box36647_13_gram565_checked box36647_13_gram572_checked

def box36647_13_gram560 : Tree 11 := .split 3 0x42a621a5a265 4 5 (14568752610477) box36647_13_gram561 box36647_13_gram564
private theorem box36647_13_gram560_checked : box36647_13_gram560.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram559_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram560_run box36647_13_gram560_left_eq box36647_13_gram560_right_eq box36647_13_gram561_checked box36647_13_gram564_checked

private def box36647_13_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram559_right.bind (run row36647Orientation.signs 3 0x42a6a2657652))).map Grid.toRows)
private def box36647_13_gram575_run0 : Option (Grid 11) := box36647_13_gram575_run0Rows.map Grid.ofRows
private theorem box36647_13_gram575_run0_eq : (box36647_13_gram559_right.bind (run row36647Orientation.signs 3 0x42a6a2657652)) = box36647_13_gram575_run0 := by decide +kernel

private theorem box36647_13_gram575_run : box36647_13_gram559_right.bind (run row36647Orientation.signs 3 0x42a6a2657652) = box36647_13_gram575_run0 :=
  box36647_13_gram575_run0_eq

private def box36647_13_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram575_run0 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram575_left : Option (Grid 11) := box36647_13_gram575_leftRows.map Grid.ofRows
private theorem box36647_13_gram575_left_eq : splitChild? row36647Orientation.signs box36647_13_gram575_run0 0 0 4 5 (14568752610477) false = box36647_13_gram575_left := by decide +kernel

private def box36647_13_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram575_run0 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram575_right : Option (Grid 11) := box36647_13_gram575_rightRows.map Grid.ofRows
private theorem box36647_13_gram575_right_eq : splitChild? row36647Orientation.signs box36647_13_gram575_run0 0 0 4 5 (14568752610477) true = box36647_13_gram575_right := by decide +kernel

private def box36647_13_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram575_left.bind (run row36647Orientation.signs 8 0x40519041815450626052a45140515041))).map Grid.toRows)
private def box36647_13_gram576_run0 : Option (Grid 11) := box36647_13_gram576_run0Rows.map Grid.ofRows
private theorem box36647_13_gram576_run0_eq : (box36647_13_gram575_left.bind (run row36647Orientation.signs 8 0x40519041815450626052a45140515041)) = box36647_13_gram576_run0 := by decide +kernel

private theorem box36647_13_gram576_run : box36647_13_gram575_left.bind (run row36647Orientation.signs 8 0x40519041815450626052a45140515041) = box36647_13_gram576_run0 :=
  box36647_13_gram576_run0_eq

private def box36647_13_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram576_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram576_left : Option (Grid 11) := box36647_13_gram576_leftRows.map Grid.ofRows
private theorem box36647_13_gram576_left_eq : splitChild? row36647Orientation.signs box36647_13_gram576_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram576_left := by decide +kernel

private def box36647_13_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram576_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram576_right : Option (Grid 11) := box36647_13_gram576_rightRows.map Grid.ofRows
private theorem box36647_13_gram576_right_eq : splitChild? row36647Orientation.signs box36647_13_gram576_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram576_right := by decide +kernel

private def box36647_13_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram576_left.bind (run row36647Orientation.signs 8 0x85a6867282a980956194a964985491549054a06185a6a465869495646154))).map Grid.toRows)
private def box36647_13_gram577_run0 : Option (Grid 11) := box36647_13_gram577_run0Rows.map Grid.ofRows
private theorem box36647_13_gram577_run0_eq : (box36647_13_gram576_left.bind (run row36647Orientation.signs 8 0x85a6867282a980956194a964985491549054a06185a6a465869495646154)) = box36647_13_gram577_run0 := by decide +kernel

private def box36647_13_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram577_run0.bind (run row36647Orientation.signs 7 0x85a6867282a980956194a9649854))).map Grid.toRows)
private def box36647_13_gram577_run8 : Option (Grid 11) := box36647_13_gram577_run8Rows.map Grid.ofRows
private theorem box36647_13_gram577_run8_eq : (box36647_13_gram577_run0.bind (run row36647Orientation.signs 7 0x85a6867282a980956194a9649854)) = box36647_13_gram577_run8 := by decide +kernel

private theorem box36647_13_gram577_run : box36647_13_gram576_left.bind (run row36647Orientation.signs 15 0x85a6867282a980956194a964985491549054a06185a6a465869495646154) = box36647_13_gram577_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a6867282a980956194a964985491549054a06185a6a465869495646154 box36647_13_gram577_run0_eq (box36647_13_gram577_run8_eq)

private def box36647_13_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram577_run8 0 0 5 6 (169291329480318) false).map Grid.toRows)
private def box36647_13_gram577_left : Option (Grid 11) := box36647_13_gram577_leftRows.map Grid.ofRows
private theorem box36647_13_gram577_left_eq : splitChild? row36647Orientation.signs box36647_13_gram577_run8 0 0 5 6 (169291329480318) false = box36647_13_gram577_left := by decide +kernel

private def box36647_13_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram577_run8 0 0 5 6 (169291329480318) true).map Grid.toRows)
private def box36647_13_gram577_right : Option (Grid 11) := box36647_13_gram577_rightRows.map Grid.ofRows
private theorem box36647_13_gram577_right_eq : splitChild? row36647Orientation.signs box36647_13_gram577_run8 0 0 5 6 (169291329480318) true = box36647_13_gram577_right := by decide +kernel

private def box36647_13_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram577_left.bind (run row36647Orientation.signs 8 0x982082a992a890a890858065a9649854865485a2a0625062821082a985a681a621a5a465a26598548654805460525061))).map Grid.toRows)
private def box36647_13_gram578_run0 : Option (Grid 11) := box36647_13_gram578_run0Rows.map Grid.ofRows
private theorem box36647_13_gram578_run0_eq : (box36647_13_gram577_left.bind (run row36647Orientation.signs 8 0x982082a992a890a890858065a9649854865485a2a0625062821082a985a681a621a5a465a26598548654805460525061)) = box36647_13_gram578_run0 := by decide +kernel

private def box36647_13_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram578_run0.bind (run row36647Orientation.signs 8 0x982082a992a890a890858065a9649854865485a2a0625062821082a985a681a6))).map Grid.toRows)
private def box36647_13_gram578_run8 : Option (Grid 11) := box36647_13_gram578_run8Rows.map Grid.ofRows
private theorem box36647_13_gram578_run8_eq : (box36647_13_gram578_run0.bind (run row36647Orientation.signs 8 0x982082a992a890a890858065a9649854865485a2a0625062821082a985a681a6)) = box36647_13_gram578_run8 := by decide +kernel

private def box36647_13_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram578_run8.bind (run row36647Orientation.signs 8 0x982082a992a890a890858065a9649854))).map Grid.toRows)
private def box36647_13_gram578_run16 : Option (Grid 11) := box36647_13_gram578_run16Rows.map Grid.ofRows
private theorem box36647_13_gram578_run16_eq : (box36647_13_gram578_run8.bind (run row36647Orientation.signs 8 0x982082a992a890a890858065a9649854)) = box36647_13_gram578_run16 := by decide +kernel

private theorem box36647_13_gram578_run : box36647_13_gram577_left.bind (run row36647Orientation.signs 24 0x982082a992a890a890858065a9649854865485a2a0625062821082a985a681a621a5a465a26598548654805460525061) = box36647_13_gram578_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x982082a992a890a890858065a9649854865485a2a0625062821082a985a681a621a5a465a26598548654805460525061 box36647_13_gram578_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x982082a992a890a890858065a9649854865485a2a0625062821082a985a681a6 box36647_13_gram578_run8_eq (box36647_13_gram578_run16_eq))

def box36647_13_gram578 : Tree 11 := .close 24 0x982082a992a890a890858065a9649854865485a2a0625062821082a985a681a621a5a465a26598548654805460525061
private theorem box36647_13_gram578_checked : box36647_13_gram578.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram577_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram578_run (by decide +kernel)

private def box36647_13_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram577_right.bind (run row36647Orientation.signs 8 0x4095908540855084805485a2821082a940a885a681a621a58095a465a265a0659564985486545062a05260525061))).map Grid.toRows)
private def box36647_13_gram579_run0 : Option (Grid 11) := box36647_13_gram579_run0Rows.map Grid.ofRows
private theorem box36647_13_gram579_run0_eq : (box36647_13_gram577_right.bind (run row36647Orientation.signs 8 0x4095908540855084805485a2821082a940a885a681a621a58095a465a265a0659564985486545062a05260525061)) = box36647_13_gram579_run0 := by decide +kernel

private def box36647_13_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram579_run0.bind (run row36647Orientation.signs 8 0x4095908540855084805485a2821082a940a885a681a621a58095a465a265))).map Grid.toRows)
private def box36647_13_gram579_run8 : Option (Grid 11) := box36647_13_gram579_run8Rows.map Grid.ofRows
private theorem box36647_13_gram579_run8_eq : (box36647_13_gram579_run0.bind (run row36647Orientation.signs 8 0x4095908540855084805485a2821082a940a885a681a621a58095a465a265)) = box36647_13_gram579_run8 := by decide +kernel

private def box36647_13_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram579_run8.bind (run row36647Orientation.signs 7 0x4095908540855084805485a28210))).map Grid.toRows)
private def box36647_13_gram579_run16 : Option (Grid 11) := box36647_13_gram579_run16Rows.map Grid.ofRows
private theorem box36647_13_gram579_run16_eq : (box36647_13_gram579_run8.bind (run row36647Orientation.signs 7 0x4095908540855084805485a28210)) = box36647_13_gram579_run16 := by decide +kernel

private theorem box36647_13_gram579_run : box36647_13_gram577_right.bind (run row36647Orientation.signs 23 0x4095908540855084805485a2821082a940a885a681a621a58095a465a265a0659564985486545062a05260525061) = box36647_13_gram579_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x4095908540855084805485a2821082a940a885a681a621a58095a465a265a0659564985486545062a05260525061 box36647_13_gram579_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x4095908540855084805485a2821082a940a885a681a621a58095a465a265 box36647_13_gram579_run8_eq (box36647_13_gram579_run16_eq))

def box36647_13_gram579 : Tree 11 := .close 23 0x4095908540855084805485a2821082a940a885a681a621a58095a465a265a0659564985486545062a05260525061
private theorem box36647_13_gram579_checked : box36647_13_gram579.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram577_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram579_run (by decide +kernel)

def box36647_13_gram577 : Tree 11 := .split 15 0x85a6867282a980956194a964985491549054a06185a6a465869495646154 5 6 (169291329480318) box36647_13_gram578 box36647_13_gram579
private theorem box36647_13_gram577_checked : box36647_13_gram577.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram576_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram577_run box36647_13_gram577_left_eq box36647_13_gram577_right_eq box36647_13_gram578_checked box36647_13_gram579_checked

private def box36647_13_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram576_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6809598548654904185a686a461949154a4659564))).map Grid.toRows)
private def box36647_13_gram580_run0 : Option (Grid 11) := box36647_13_gram580_run0Rows.map Grid.ofRows
private theorem box36647_13_gram580_run0_eq : (box36647_13_gram576_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6809598548654904185a686a461949154a4659564)) = box36647_13_gram580_run0 := by decide +kernel

private def box36647_13_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram580_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a680959854))).map Grid.toRows)
private def box36647_13_gram580_run8 : Option (Grid 11) := box36647_13_gram580_run8Rows.map Grid.ofRows
private theorem box36647_13_gram580_run8_eq : (box36647_13_gram580_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a680959854)) = box36647_13_gram580_run8 := by decide +kernel

private def box36647_13_gram580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram580_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_13_gram580_run16 : Option (Grid 11) := box36647_13_gram580_run16Rows.map Grid.ofRows
private theorem box36647_13_gram580_run16_eq : (box36647_13_gram580_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_13_gram580_run16 := by decide +kernel

private theorem box36647_13_gram580_run : box36647_13_gram576_right.bind (run row36647Orientation.signs 19 0x85a6865485a6865485a6865485a6865485a6809598548654904185a686a461949154a4659564) = box36647_13_gram580_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x85a6865485a6865485a6865485a6865485a6809598548654904185a686a461949154a4659564 box36647_13_gram580_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a6865485a6865485a680959854 box36647_13_gram580_run8_eq (box36647_13_gram580_run16_eq))

private def box36647_13_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram580_run16 0 0 5 6 (169291329480318) false).map Grid.toRows)
private def box36647_13_gram580_left : Option (Grid 11) := box36647_13_gram580_leftRows.map Grid.ofRows
private theorem box36647_13_gram580_left_eq : splitChild? row36647Orientation.signs box36647_13_gram580_run16 0 0 5 6 (169291329480318) false = box36647_13_gram580_left := by decide +kernel

private def box36647_13_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram580_run16 0 0 5 6 (169291329480318) true).map Grid.toRows)
private def box36647_13_gram580_right : Option (Grid 11) := box36647_13_gram580_rightRows.map Grid.ofRows
private theorem box36647_13_gram580_right_eq : splitChild? row36647Orientation.signs box36647_13_gram580_run16 0 0 5 6 (169291329480318) true = box36647_13_gram580_right := by decide +kernel

private def box36647_13_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram580_left.bind (run row36647Orientation.signs 8 0x109690869085806586a491a4a964985485a2a4826052821082a9509885a6a9649854865481542154805485a6a465a26542658654))).map Grid.toRows)
private def box36647_13_gram581_run0 : Option (Grid 11) := box36647_13_gram581_run0Rows.map Grid.ofRows
private theorem box36647_13_gram581_run0_eq : (box36647_13_gram580_left.bind (run row36647Orientation.signs 8 0x109690869085806586a491a4a964985485a2a4826052821082a9509885a6a9649854865481542154805485a6a465a26542658654)) = box36647_13_gram581_run0 := by decide +kernel

private def box36647_13_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram581_run0.bind (run row36647Orientation.signs 8 0x109690869085806586a491a4a964985485a2a4826052821082a9509885a6a96498548654))).map Grid.toRows)
private def box36647_13_gram581_run8 : Option (Grid 11) := box36647_13_gram581_run8Rows.map Grid.ofRows
private theorem box36647_13_gram581_run8_eq : (box36647_13_gram581_run0.bind (run row36647Orientation.signs 8 0x109690869085806586a491a4a964985485a2a4826052821082a9509885a6a96498548654)) = box36647_13_gram581_run8 := by decide +kernel

private def box36647_13_gram581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram581_run8.bind (run row36647Orientation.signs 8 0x109690869085806586a491a4a964985485a2a482))).map Grid.toRows)
private def box36647_13_gram581_run16 : Option (Grid 11) := box36647_13_gram581_run16Rows.map Grid.ofRows
private theorem box36647_13_gram581_run16_eq : (box36647_13_gram581_run8.bind (run row36647Orientation.signs 8 0x109690869085806586a491a4a964985485a2a482)) = box36647_13_gram581_run16 := by decide +kernel

private def box36647_13_gram581_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram581_run16.bind (run row36647Orientation.signs 2 0x10969086))).map Grid.toRows)
private def box36647_13_gram581_run24 : Option (Grid 11) := box36647_13_gram581_run24Rows.map Grid.ofRows
private theorem box36647_13_gram581_run24_eq : (box36647_13_gram581_run16.bind (run row36647Orientation.signs 2 0x10969086)) = box36647_13_gram581_run24 := by decide +kernel

private theorem box36647_13_gram581_run : box36647_13_gram580_left.bind (run row36647Orientation.signs 26 0x109690869085806586a491a4a964985485a2a4826052821082a9509885a6a9649854865481542154805485a6a465a26542658654) = box36647_13_gram581_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x109690869085806586a491a4a964985485a2a4826052821082a9509885a6a9649854865481542154805485a6a465a26542658654 box36647_13_gram581_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x109690869085806586a491a4a964985485a2a4826052821082a9509885a6a96498548654 box36647_13_gram581_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x109690869085806586a491a4a964985485a2a482 box36647_13_gram581_run16_eq (box36647_13_gram581_run24_eq)))

def box36647_13_gram581 : Tree 11 := .close 26 0x109690869085806586a491a4a964985485a2a4826052821082a9509885a6a9649854865481542154805485a6a465a26542658654
private theorem box36647_13_gram581_checked : box36647_13_gram581.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram580_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram581_run (by decide +kernel)

private def box36647_13_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram580_right.bind (run row36647Orientation.signs 8 0x84a2a482821082a921a5a175a96498549254815480545062a75260525061405185a6a765a465a2654265716595648654615450626052))).map Grid.toRows)
private def box36647_13_gram582_run0 : Option (Grid 11) := box36647_13_gram582_run0Rows.map Grid.ofRows
private theorem box36647_13_gram582_run0_eq : (box36647_13_gram580_right.bind (run row36647Orientation.signs 8 0x84a2a482821082a921a5a175a96498549254815480545062a75260525061405185a6a765a465a2654265716595648654615450626052)) = box36647_13_gram582_run0 := by decide +kernel

private def box36647_13_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram582_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a921a5a175a96498549254815480545062a75260525061405185a6a765a465))).map Grid.toRows)
private def box36647_13_gram582_run8 : Option (Grid 11) := box36647_13_gram582_run8Rows.map Grid.ofRows
private theorem box36647_13_gram582_run8_eq : (box36647_13_gram582_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a921a5a175a96498549254815480545062a75260525061405185a6a765a465)) = box36647_13_gram582_run8 := by decide +kernel

private def box36647_13_gram582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram582_run8.bind (run row36647Orientation.signs 8 0x84a2a482821082a921a5a175a9649854925481548054))).map Grid.toRows)
private def box36647_13_gram582_run16 : Option (Grid 11) := box36647_13_gram582_run16Rows.map Grid.ofRows
private theorem box36647_13_gram582_run16_eq : (box36647_13_gram582_run8.bind (run row36647Orientation.signs 8 0x84a2a482821082a921a5a175a9649854925481548054)) = box36647_13_gram582_run16 := by decide +kernel

private def box36647_13_gram582_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram582_run16.bind (run row36647Orientation.signs 3 0x84a2a4828210))).map Grid.toRows)
private def box36647_13_gram582_run24 : Option (Grid 11) := box36647_13_gram582_run24Rows.map Grid.ofRows
private theorem box36647_13_gram582_run24_eq : (box36647_13_gram582_run16.bind (run row36647Orientation.signs 3 0x84a2a4828210)) = box36647_13_gram582_run24 := by decide +kernel

private theorem box36647_13_gram582_run : box36647_13_gram580_right.bind (run row36647Orientation.signs 27 0x84a2a482821082a921a5a175a96498549254815480545062a75260525061405185a6a765a465a2654265716595648654615450626052) = box36647_13_gram582_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x84a2a482821082a921a5a175a96498549254815480545062a75260525061405185a6a765a465a2654265716595648654615450626052 box36647_13_gram582_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x84a2a482821082a921a5a175a96498549254815480545062a75260525061405185a6a765a465 box36647_13_gram582_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x84a2a482821082a921a5a175a9649854925481548054 box36647_13_gram582_run16_eq (box36647_13_gram582_run24_eq)))

def box36647_13_gram582 : Tree 11 := .close 27 0x84a2a482821082a921a5a175a96498549254815480545062a75260525061405185a6a765a465a2654265716595648654615450626052
private theorem box36647_13_gram582_checked : box36647_13_gram582.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram580_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram582_run (by decide +kernel)

def box36647_13_gram580 : Tree 11 := .split 19 0x85a6865485a6865485a6865485a6865485a6809598548654904185a686a461949154a4659564 5 6 (169291329480318) box36647_13_gram581 box36647_13_gram582
private theorem box36647_13_gram580_checked : box36647_13_gram580.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram576_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram580_run box36647_13_gram580_left_eq box36647_13_gram580_right_eq box36647_13_gram581_checked box36647_13_gram582_checked

def box36647_13_gram576 : Tree 11 := .split 8 0x40519041815450626052a45140515041 4 6 (-187858038704700) box36647_13_gram577 box36647_13_gram580
private theorem box36647_13_gram576_checked : box36647_13_gram576.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram575_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram576_run box36647_13_gram576_left_eq box36647_13_gram576_right_eq box36647_13_gram577_checked box36647_13_gram580_checked

private def box36647_13_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram575_right.bind (run row36647Orientation.signs 1 0x8154))).map Grid.toRows)
private def box36647_13_gram583_run0 : Option (Grid 11) := box36647_13_gram583_run0Rows.map Grid.ofRows
private theorem box36647_13_gram583_run0_eq : (box36647_13_gram575_right.bind (run row36647Orientation.signs 1 0x8154)) = box36647_13_gram583_run0 := by decide +kernel

private theorem box36647_13_gram583_run : box36647_13_gram575_right.bind (run row36647Orientation.signs 1 0x8154) = box36647_13_gram583_run0 :=
  box36647_13_gram583_run0_eq

private def box36647_13_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram583_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram583_left : Option (Grid 11) := box36647_13_gram583_leftRows.map Grid.ofRows
private theorem box36647_13_gram583_left_eq : splitChild? row36647Orientation.signs box36647_13_gram583_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram583_left := by decide +kernel

private def box36647_13_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram583_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram583_right : Option (Grid 11) := box36647_13_gram583_rightRows.map Grid.ofRows
private theorem box36647_13_gram583_right_eq : splitChild? row36647Orientation.signs box36647_13_gram583_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram583_right := by decide +kernel

private def box36647_13_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram583_left.bind (run row36647Orientation.signs 8 0x405185a921a9a4958095985450626052a96150619051904185a6427686a56194a964915485a674967465426586949564))).map Grid.toRows)
private def box36647_13_gram584_run0 : Option (Grid 11) := box36647_13_gram584_run0Rows.map Grid.ofRows
private theorem box36647_13_gram584_run0_eq : (box36647_13_gram583_left.bind (run row36647Orientation.signs 8 0x405185a921a9a4958095985450626052a96150619051904185a6427686a56194a964915485a674967465426586949564)) = box36647_13_gram584_run0 := by decide +kernel

private def box36647_13_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram584_run0.bind (run row36647Orientation.signs 8 0x405185a921a9a4958095985450626052a96150619051904185a6427686a56194))).map Grid.toRows)
private def box36647_13_gram584_run8 : Option (Grid 11) := box36647_13_gram584_run8Rows.map Grid.ofRows
private theorem box36647_13_gram584_run8_eq : (box36647_13_gram584_run0.bind (run row36647Orientation.signs 8 0x405185a921a9a4958095985450626052a96150619051904185a6427686a56194)) = box36647_13_gram584_run8 := by decide +kernel

private def box36647_13_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram584_run8.bind (run row36647Orientation.signs 8 0x405185a921a9a4958095985450626052))).map Grid.toRows)
private def box36647_13_gram584_run16 : Option (Grid 11) := box36647_13_gram584_run16Rows.map Grid.ofRows
private theorem box36647_13_gram584_run16_eq : (box36647_13_gram584_run8.bind (run row36647Orientation.signs 8 0x405185a921a9a4958095985450626052)) = box36647_13_gram584_run16 := by decide +kernel

private theorem box36647_13_gram584_run : box36647_13_gram583_left.bind (run row36647Orientation.signs 24 0x405185a921a9a4958095985450626052a96150619051904185a6427686a56194a964915485a674967465426586949564) = box36647_13_gram584_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x405185a921a9a4958095985450626052a96150619051904185a6427686a56194a964915485a674967465426586949564 box36647_13_gram584_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x405185a921a9a4958095985450626052a96150619051904185a6427686a56194 box36647_13_gram584_run8_eq (box36647_13_gram584_run16_eq))

private def box36647_13_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram584_run16 0 0 5 6 (169291329480318) false).map Grid.toRows)
private def box36647_13_gram584_left : Option (Grid 11) := box36647_13_gram584_leftRows.map Grid.ofRows
private theorem box36647_13_gram584_left_eq : splitChild? row36647Orientation.signs box36647_13_gram584_run16 0 0 5 6 (169291329480318) false = box36647_13_gram584_left := by decide +kernel

private def box36647_13_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram584_run16 0 0 5 6 (169291329480318) true).map Grid.toRows)
private def box36647_13_gram584_right : Option (Grid 11) := box36647_13_gram584_rightRows.map Grid.ofRows
private theorem box36647_13_gram584_right_eq : splitChild? row36647Orientation.signs box36647_13_gram584_run16 0 0 5 6 (169291329480318) true = box36647_13_gram584_right := by decide +kernel

private def box36647_13_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram584_left.bind (run row36647Orientation.signs 8 0x40a8a065a0845042408180418120821082a94296819598549254805485a9a964a465a265426521656154))).map Grid.toRows)
private def box36647_13_gram585_run0 : Option (Grid 11) := box36647_13_gram585_run0Rows.map Grid.ofRows
private theorem box36647_13_gram585_run0_eq : (box36647_13_gram584_left.bind (run row36647Orientation.signs 8 0x40a8a065a0845042408180418120821082a94296819598549254805485a9a964a465a265426521656154)) = box36647_13_gram585_run0 := by decide +kernel

private def box36647_13_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram585_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845042408180418120821082a94296819598549254))).map Grid.toRows)
private def box36647_13_gram585_run8 : Option (Grid 11) := box36647_13_gram585_run8Rows.map Grid.ofRows
private theorem box36647_13_gram585_run8_eq : (box36647_13_gram585_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845042408180418120821082a94296819598549254)) = box36647_13_gram585_run8 := by decide +kernel

private def box36647_13_gram585_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram585_run8.bind (run row36647Orientation.signs 5 0x40a8a065a08450424081))).map Grid.toRows)
private def box36647_13_gram585_run16 : Option (Grid 11) := box36647_13_gram585_run16Rows.map Grid.ofRows
private theorem box36647_13_gram585_run16_eq : (box36647_13_gram585_run8.bind (run row36647Orientation.signs 5 0x40a8a065a08450424081)) = box36647_13_gram585_run16 := by decide +kernel

private theorem box36647_13_gram585_run : box36647_13_gram584_left.bind (run row36647Orientation.signs 21 0x40a8a065a0845042408180418120821082a94296819598549254805485a9a964a465a265426521656154) = box36647_13_gram585_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x40a8a065a0845042408180418120821082a94296819598549254805485a9a964a465a265426521656154 box36647_13_gram585_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x40a8a065a0845042408180418120821082a94296819598549254 box36647_13_gram585_run8_eq (box36647_13_gram585_run16_eq))

def box36647_13_gram585 : Tree 11 := .close 21 0x40a8a065a0845042408180418120821082a94296819598549254805485a9a964a465a265426521656154
private theorem box36647_13_gram585_checked : box36647_13_gram585.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram584_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram585_run (by decide +kernel)

private def box36647_13_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram584_right.bind (run row36647Orientation.signs 8 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041a321821085a982a974964296317681954375a4657465a265426571659564765463549254615480545062a05260525061))).map Grid.toRows)
private def box36647_13_gram586_run0 : Option (Grid 11) := box36647_13_gram586_run0Rows.map Grid.ofRows
private theorem box36647_13_gram586_run0_eq : (box36647_13_gram584_right.bind (run row36647Orientation.signs 8 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041a321821085a982a974964296317681954375a4657465a265426571659564765463549254615480545062a05260525061)) = box36647_13_gram586_run0 := by decide +kernel

private def box36647_13_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram586_run0.bind (run row36647Orientation.signs 8 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041a321821085a982a974964296317681954375a4657465a2654265716595647654))).map Grid.toRows)
private def box36647_13_gram586_run8 : Option (Grid 11) := box36647_13_gram586_run8Rows.map Grid.ofRows
private theorem box36647_13_gram586_run8_eq : (box36647_13_gram586_run0.bind (run row36647Orientation.signs 8 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041a321821085a982a974964296317681954375a4657465a2654265716595647654)) = box36647_13_gram586_run8 := by decide +kernel

private def box36647_13_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram586_run8.bind (run row36647Orientation.signs 8 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041a321821085a982a97496429631768195))).map Grid.toRows)
private def box36647_13_gram586_run16 : Option (Grid 11) := box36647_13_gram586_run16Rows.map Grid.ofRows
private theorem box36647_13_gram586_run16_eq : (box36647_13_gram586_run8.bind (run row36647Orientation.signs 8 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041a321821085a982a97496429631768195)) = box36647_13_gram586_run16 := by decide +kernel

private def box36647_13_gram586_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram586_run16.bind (run row36647Orientation.signs 8 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041))).map Grid.toRows)
private def box36647_13_gram586_run24 : Option (Grid 11) := box36647_13_gram586_run24Rows.map Grid.ofRows
private theorem box36647_13_gram586_run24_eq : (box36647_13_gram586_run16.bind (run row36647Orientation.signs 8 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041)) = box36647_13_gram586_run24 := by decide +kernel

private def box36647_13_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram586_run24.bind (run row36647Orientation.signs 8 0xa960a92090a8a0989085a964985492549054))).map Grid.toRows)
private def box36647_13_gram586_run32 : Option (Grid 11) := box36647_13_gram586_run32Rows.map Grid.ofRows
private theorem box36647_13_gram586_run32_eq : (box36647_13_gram586_run24.bind (run row36647Orientation.signs 8 0xa960a92090a8a0989085a964985492549054)) = box36647_13_gram586_run32 := by decide +kernel

private def box36647_13_gram586_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram586_run32.bind (run row36647Orientation.signs 1 0xa960))).map Grid.toRows)
private def box36647_13_gram586_run40 : Option (Grid 11) := box36647_13_gram586_run40Rows.map Grid.ofRows
private theorem box36647_13_gram586_run40_eq : (box36647_13_gram586_run32.bind (run row36647Orientation.signs 1 0xa960)) = box36647_13_gram586_run40 := by decide +kernel

private theorem box36647_13_gram586_run : box36647_13_gram584_right.bind (run row36647Orientation.signs 41 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041a321821085a982a974964296317681954375a4657465a265426571659564765463549254615480545062a05260525061) = box36647_13_gram586_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041a321821085a982a974964296317681954375a4657465a265426571659564765463549254615480545062a05260525061 box36647_13_gram586_run0_eq (run_from_eq row36647Orientation.signs 8 25 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041a321821085a982a974964296317681954375a4657465a2654265716595647654 box36647_13_gram586_run8_eq (run_from_eq row36647Orientation.signs 8 17 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041a321821085a982a97496429631768195 box36647_13_gram586_run16_eq (run_from_eq row36647Orientation.signs 8 9 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041 box36647_13_gram586_run24_eq (run_from_eq row36647Orientation.signs 8 1 0xa960a92090a8a0989085a964985492549054 box36647_13_gram586_run32_eq (box36647_13_gram586_run40_eq)))))

def box36647_13_gram586 : Tree 11 := .close 41 0xa960a92090a8a0989085a964985492549054a083a0728072a7428742a34290517041a321821085a982a974964296317681954375a4657465a265426571659564765463549254615480545062a05260525061
private theorem box36647_13_gram586_checked : box36647_13_gram586.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram584_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram586_run (by decide +kernel)

def box36647_13_gram584 : Tree 11 := .split 24 0x405185a921a9a4958095985450626052a96150619051904185a6427686a56194a964915485a674967465426586949564 5 6 (169291329480318) box36647_13_gram585 box36647_13_gram586
private theorem box36647_13_gram584_checked : box36647_13_gram584.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram583_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram584_run box36647_13_gram584_left_eq box36647_13_gram584_right_eq box36647_13_gram585_checked box36647_13_gram586_checked

private def box36647_13_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram583_right.bind (run row36647Orientation.signs 8 0x985485a621a66194a964915492a6a465a9649564))).map Grid.toRows)
private def box36647_13_gram587_run0 : Option (Grid 11) := box36647_13_gram587_run0Rows.map Grid.ofRows
private theorem box36647_13_gram587_run0_eq : (box36647_13_gram583_right.bind (run row36647Orientation.signs 8 0x985485a621a66194a964915492a6a465a9649564)) = box36647_13_gram587_run0 := by decide +kernel

private def box36647_13_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram587_run0.bind (run row36647Orientation.signs 2 0x985485a6))).map Grid.toRows)
private def box36647_13_gram587_run8 : Option (Grid 11) := box36647_13_gram587_run8Rows.map Grid.ofRows
private theorem box36647_13_gram587_run8_eq : (box36647_13_gram587_run0.bind (run row36647Orientation.signs 2 0x985485a6)) = box36647_13_gram587_run8 := by decide +kernel

private theorem box36647_13_gram587_run : box36647_13_gram583_right.bind (run row36647Orientation.signs 10 0x985485a621a66194a964915492a6a465a9649564) = box36647_13_gram587_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x985485a621a66194a964915492a6a465a9649564 box36647_13_gram587_run0_eq (box36647_13_gram587_run8_eq)

private def box36647_13_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram587_run8 0 0 5 6 (169291329480318) false).map Grid.toRows)
private def box36647_13_gram587_left : Option (Grid 11) := box36647_13_gram587_leftRows.map Grid.ofRows
private theorem box36647_13_gram587_left_eq : splitChild? row36647Orientation.signs box36647_13_gram587_run8 0 0 5 6 (169291329480318) false = box36647_13_gram587_left := by decide +kernel

private def box36647_13_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram587_run8 0 0 5 6 (169291329480318) true).map Grid.toRows)
private def box36647_13_gram587_right : Option (Grid 11) := box36647_13_gram587_rightRows.map Grid.ofRows
private theorem box36647_13_gram587_right_eq : splitChild? row36647Orientation.signs box36647_13_gram587_run8 0 0 5 6 (169291329480318) true = box36647_13_gram587_right := by decide +kernel

private def box36647_13_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram587_left.bind (run row36647Orientation.signs 8 0x8065865450626052506185a986a4a964a062a465a265426521656154))).map Grid.toRows)
private def box36647_13_gram588_run0 : Option (Grid 11) := box36647_13_gram588_run0Rows.map Grid.ofRows
private theorem box36647_13_gram588_run0_eq : (box36647_13_gram587_left.bind (run row36647Orientation.signs 8 0x8065865450626052506185a986a4a964a062a465a265426521656154)) = box36647_13_gram588_run0 := by decide +kernel

private def box36647_13_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram588_run0.bind (run row36647Orientation.signs 6 0x8065865450626052506185a9))).map Grid.toRows)
private def box36647_13_gram588_run8 : Option (Grid 11) := box36647_13_gram588_run8Rows.map Grid.ofRows
private theorem box36647_13_gram588_run8_eq : (box36647_13_gram588_run0.bind (run row36647Orientation.signs 6 0x8065865450626052506185a9)) = box36647_13_gram588_run8 := by decide +kernel

private theorem box36647_13_gram588_run : box36647_13_gram587_left.bind (run row36647Orientation.signs 14 0x8065865450626052506185a986a4a964a062a465a265426521656154) = box36647_13_gram588_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x8065865450626052506185a986a4a964a062a465a265426521656154 box36647_13_gram588_run0_eq (box36647_13_gram588_run8_eq)

private def box36647_13_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram588_run8 0 0 4 5 (20757655685270) false).map Grid.toRows)
private def box36647_13_gram588_left : Option (Grid 11) := box36647_13_gram588_leftRows.map Grid.ofRows
private theorem box36647_13_gram588_left_eq : splitChild? row36647Orientation.signs box36647_13_gram588_run8 0 0 4 5 (20757655685270) false = box36647_13_gram588_left := by decide +kernel

private def box36647_13_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram588_run8 0 0 4 5 (20757655685270) true).map Grid.toRows)
private def box36647_13_gram588_right : Option (Grid 11) := box36647_13_gram588_rightRows.map Grid.ofRows
private theorem box36647_13_gram588_right_eq : splitChild? row36647Orientation.signs box36647_13_gram588_run8 0 0 4 5 (20757655685270) true = box36647_13_gram588_right := by decide +kernel

private def box36647_13_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram588_left.bind (run row36647Orientation.signs 8 0x8054504240814051854150218120821082a981a6a165a96498549254615421548054506260525061405185a9a4654265216561949564915481546154))).map Grid.toRows)
private def box36647_13_gram589_run0 : Option (Grid 11) := box36647_13_gram589_run0Rows.map Grid.ofRows
private theorem box36647_13_gram589_run0_eq : (box36647_13_gram588_left.bind (run row36647Orientation.signs 8 0x8054504240814051854150218120821082a981a6a165a96498549254615421548054506260525061405185a9a4654265216561949564915481546154)) = box36647_13_gram589_run0 := by decide +kernel

private def box36647_13_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram589_run0.bind (run row36647Orientation.signs 8 0x8054504240814051854150218120821082a981a6a165a96498549254615421548054506260525061405185a9))).map Grid.toRows)
private def box36647_13_gram589_run8 : Option (Grid 11) := box36647_13_gram589_run8Rows.map Grid.ofRows
private theorem box36647_13_gram589_run8_eq : (box36647_13_gram589_run0.bind (run row36647Orientation.signs 8 0x8054504240814051854150218120821082a981a6a165a96498549254615421548054506260525061405185a9)) = box36647_13_gram589_run8 := by decide +kernel

private def box36647_13_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram589_run8.bind (run row36647Orientation.signs 8 0x8054504240814051854150218120821082a981a6a165a96498549254))).map Grid.toRows)
private def box36647_13_gram589_run16 : Option (Grid 11) := box36647_13_gram589_run16Rows.map Grid.ofRows
private theorem box36647_13_gram589_run16_eq : (box36647_13_gram589_run8.bind (run row36647Orientation.signs 8 0x8054504240814051854150218120821082a981a6a165a96498549254)) = box36647_13_gram589_run16 := by decide +kernel

private def box36647_13_gram589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram589_run16.bind (run row36647Orientation.signs 6 0x805450424081405185415021))).map Grid.toRows)
private def box36647_13_gram589_run24 : Option (Grid 11) := box36647_13_gram589_run24Rows.map Grid.ofRows
private theorem box36647_13_gram589_run24_eq : (box36647_13_gram589_run16.bind (run row36647Orientation.signs 6 0x805450424081405185415021)) = box36647_13_gram589_run24 := by decide +kernel

private theorem box36647_13_gram589_run : box36647_13_gram588_left.bind (run row36647Orientation.signs 30 0x8054504240814051854150218120821082a981a6a165a96498549254615421548054506260525061405185a9a4654265216561949564915481546154) = box36647_13_gram589_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x8054504240814051854150218120821082a981a6a165a96498549254615421548054506260525061405185a9a4654265216561949564915481546154 box36647_13_gram589_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x8054504240814051854150218120821082a981a6a165a96498549254615421548054506260525061405185a9 box36647_13_gram589_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x8054504240814051854150218120821082a981a6a165a96498549254 box36647_13_gram589_run16_eq (box36647_13_gram589_run24_eq)))

def box36647_13_gram589 : Tree 11 := .close 30 0x8054504240814051854150218120821082a981a6a165a96498549254615421548054506260525061405185a9a4654265216561949564915481546154
private theorem box36647_13_gram589_checked : box36647_13_gram589.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram588_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram589_run (by decide +kernel)

private def box36647_13_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram588_right.bind (run row36647Orientation.signs 8 0x80418120821082a940a88054a083a3424051a021502185a981a943a8a4654265a9649564985491542154a4524251))).map Grid.toRows)
private def box36647_13_gram590_run0 : Option (Grid 11) := box36647_13_gram590_run0Rows.map Grid.ofRows
private theorem box36647_13_gram590_run0_eq : (box36647_13_gram588_right.bind (run row36647Orientation.signs 8 0x80418120821082a940a88054a083a3424051a021502185a981a943a8a4654265a9649564985491542154a4524251)) = box36647_13_gram590_run0 := by decide +kernel

private def box36647_13_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram590_run0.bind (run row36647Orientation.signs 8 0x80418120821082a940a88054a083a3424051a021502185a981a943a8a465))).map Grid.toRows)
private def box36647_13_gram590_run8 : Option (Grid 11) := box36647_13_gram590_run8Rows.map Grid.ofRows
private theorem box36647_13_gram590_run8_eq : (box36647_13_gram590_run0.bind (run row36647Orientation.signs 8 0x80418120821082a940a88054a083a3424051a021502185a981a943a8a465)) = box36647_13_gram590_run8 := by decide +kernel

private def box36647_13_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram590_run8.bind (run row36647Orientation.signs 7 0x80418120821082a940a88054a083))).map Grid.toRows)
private def box36647_13_gram590_run16 : Option (Grid 11) := box36647_13_gram590_run16Rows.map Grid.ofRows
private theorem box36647_13_gram590_run16_eq : (box36647_13_gram590_run8.bind (run row36647Orientation.signs 7 0x80418120821082a940a88054a083)) = box36647_13_gram590_run16 := by decide +kernel

private theorem box36647_13_gram590_run : box36647_13_gram588_right.bind (run row36647Orientation.signs 23 0x80418120821082a940a88054a083a3424051a021502185a981a943a8a4654265a9649564985491542154a4524251) = box36647_13_gram590_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x80418120821082a940a88054a083a3424051a021502185a981a943a8a4654265a9649564985491542154a4524251 box36647_13_gram590_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x80418120821082a940a88054a083a3424051a021502185a981a943a8a465 box36647_13_gram590_run8_eq (box36647_13_gram590_run16_eq))

def box36647_13_gram590 : Tree 11 := .close 23 0x80418120821082a940a88054a083a3424051a021502185a981a943a8a4654265a9649564985491542154a4524251
private theorem box36647_13_gram590_checked : box36647_13_gram590.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram588_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram590_run (by decide +kernel)

def box36647_13_gram588 : Tree 11 := .split 14 0x8065865450626052506185a986a4a964a062a465a265426521656154 4 5 (20757655685270) box36647_13_gram589 box36647_13_gram590
private theorem box36647_13_gram588_checked : box36647_13_gram588.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram587_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram588_run box36647_13_gram588_left_eq box36647_13_gram588_right_eq box36647_13_gram589_checked box36647_13_gram590_checked

private def box36647_13_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram587_right.bind (run row36647Orientation.signs 8 0x40a8a0655084805450424081a0618120821082a942968195985492548054405185a9429680952165a964985492549154a062506260525061905185a9a465a2654265956461545061))).map Grid.toRows)
private def box36647_13_gram591_run0 : Option (Grid 11) := box36647_13_gram591_run0Rows.map Grid.ofRows
private theorem box36647_13_gram591_run0_eq : (box36647_13_gram587_right.bind (run row36647Orientation.signs 8 0x40a8a0655084805450424081a0618120821082a942968195985492548054405185a9429680952165a964985492549154a062506260525061905185a9a465a2654265956461545061)) = box36647_13_gram591_run0 := by decide +kernel

private def box36647_13_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram591_run0.bind (run row36647Orientation.signs 8 0x40a8a0655084805450424081a0618120821082a942968195985492548054405185a9429680952165a964985492549154a062506260525061))).map Grid.toRows)
private def box36647_13_gram591_run8 : Option (Grid 11) := box36647_13_gram591_run8Rows.map Grid.ofRows
private theorem box36647_13_gram591_run8_eq : (box36647_13_gram591_run0.bind (run row36647Orientation.signs 8 0x40a8a0655084805450424081a0618120821082a942968195985492548054405185a9429680952165a964985492549154a062506260525061)) = box36647_13_gram591_run8 := by decide +kernel

private def box36647_13_gram591_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram591_run8.bind (run row36647Orientation.signs 8 0x40a8a0655084805450424081a0618120821082a942968195985492548054405185a9429680952165))).map Grid.toRows)
private def box36647_13_gram591_run16 : Option (Grid 11) := box36647_13_gram591_run16Rows.map Grid.ofRows
private theorem box36647_13_gram591_run16_eq : (box36647_13_gram591_run8.bind (run row36647Orientation.signs 8 0x40a8a0655084805450424081a0618120821082a942968195985492548054405185a9429680952165)) = box36647_13_gram591_run16 := by decide +kernel

private def box36647_13_gram591_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram591_run16.bind (run row36647Orientation.signs 8 0x40a8a0655084805450424081a0618120821082a942968195))).map Grid.toRows)
private def box36647_13_gram591_run24 : Option (Grid 11) := box36647_13_gram591_run24Rows.map Grid.ofRows
private theorem box36647_13_gram591_run24_eq : (box36647_13_gram591_run16.bind (run row36647Orientation.signs 8 0x40a8a0655084805450424081a0618120821082a942968195)) = box36647_13_gram591_run24 := by decide +kernel

private def box36647_13_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram591_run24.bind (run row36647Orientation.signs 4 0x40a8a06550848054))).map Grid.toRows)
private def box36647_13_gram591_run32 : Option (Grid 11) := box36647_13_gram591_run32Rows.map Grid.ofRows
private theorem box36647_13_gram591_run32_eq : (box36647_13_gram591_run24.bind (run row36647Orientation.signs 4 0x40a8a06550848054)) = box36647_13_gram591_run32 := by decide +kernel

private theorem box36647_13_gram591_run : box36647_13_gram587_right.bind (run row36647Orientation.signs 36 0x40a8a0655084805450424081a0618120821082a942968195985492548054405185a9429680952165a964985492549154a062506260525061905185a9a465a2654265956461545061) = box36647_13_gram591_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x40a8a0655084805450424081a0618120821082a942968195985492548054405185a9429680952165a964985492549154a062506260525061905185a9a465a2654265956461545061 box36647_13_gram591_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x40a8a0655084805450424081a0618120821082a942968195985492548054405185a9429680952165a964985492549154a062506260525061 box36647_13_gram591_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a0655084805450424081a0618120821082a942968195985492548054405185a9429680952165 box36647_13_gram591_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a0655084805450424081a0618120821082a942968195 box36647_13_gram591_run24_eq (box36647_13_gram591_run32_eq))))

def box36647_13_gram591 : Tree 11 := .close 36 0x40a8a0655084805450424081a0618120821082a942968195985492548054405185a9429680952165a964985492549154a062506260525061905185a9a465a2654265956461545061
private theorem box36647_13_gram591_checked : box36647_13_gram591.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram587_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram591_run (by decide +kernel)

def box36647_13_gram587 : Tree 11 := .split 10 0x985485a621a66194a964915492a6a465a9649564 5 6 (169291329480318) box36647_13_gram588 box36647_13_gram591
private theorem box36647_13_gram587_checked : box36647_13_gram587.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram583_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram587_run box36647_13_gram587_left_eq box36647_13_gram587_right_eq box36647_13_gram588_checked box36647_13_gram591_checked

def box36647_13_gram583 : Tree 11 := .split 1 0x8154 4 6 (-187858038704700) box36647_13_gram584 box36647_13_gram587
private theorem box36647_13_gram583_checked : box36647_13_gram583.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram575_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram583_run box36647_13_gram583_left_eq box36647_13_gram583_right_eq box36647_13_gram584_checked box36647_13_gram587_checked

def box36647_13_gram575 : Tree 11 := .split 3 0x42a6a2657652 4 5 (14568752610477) box36647_13_gram576 box36647_13_gram583
private theorem box36647_13_gram575_checked : box36647_13_gram575.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram559_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram575_run box36647_13_gram575_left_eq box36647_13_gram575_right_eq box36647_13_gram576_checked box36647_13_gram583_checked

def box36647_13_gram559 : Tree 11 := .split 3 0x82a6a4968694 5 6 (163102426405524) box36647_13_gram560 box36647_13_gram575
theorem box36647_13_gram559_checked : box36647_13_gram559.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram558_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram559_run box36647_13_gram559_left_eq box36647_13_gram559_right_eq box36647_13_gram560_checked box36647_13_gram575_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

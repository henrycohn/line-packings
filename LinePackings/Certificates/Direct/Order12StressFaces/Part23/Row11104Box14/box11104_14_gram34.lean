module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

/-! # Gram checks for row 11104 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_14_gram34_run : box11104_14_gram33_left.bind (run row11104Orientation.signs 0 0x0) = box11104_14_gram33_left :=
  run_from_zero row11104Orientation.signs 0 box11104_14_gram33_left

private def box11104_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram33_left 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11104_14_gram34_left : Option (Grid 12) := box11104_14_gram34_leftRows.map Grid.ofRows
private theorem box11104_14_gram34_left_eq : splitChild? row11104Orientation.signs box11104_14_gram33_left 0 0 3 4 (86370567182594) false = box11104_14_gram34_left := by decide +kernel

private def box11104_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram33_left 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11104_14_gram34_right : Option (Grid 12) := box11104_14_gram34_rightRows.map Grid.ofRows
private theorem box11104_14_gram34_right_eq : splitChild? row11104Orientation.signs box11104_14_gram33_left 0 0 3 4 (86370567182594) true = box11104_14_gram34_right := by decide +kernel

private def box11104_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram34_left.bind (run row11104Orientation.signs 22 0x814380438490804384908043849080438490324042638043849032404263914390439364a041904140313240))).map Grid.toRows)
private def box11104_14_gram35_run0 : Option (Grid 12) := box11104_14_gram35_run0Rows.map Grid.ofRows
private theorem box11104_14_gram35_run0_eq : (box11104_14_gram34_left.bind (run row11104Orientation.signs 22 0x814380438490804384908043849080438490324042638043849032404263914390439364a041904140313240)) = box11104_14_gram35_run0 := by decide +kernel

private theorem box11104_14_gram35_run : box11104_14_gram34_left.bind (run row11104Orientation.signs 22 0x814380438490804384908043849080438490324042638043849032404263914390439364a041904140313240) = box11104_14_gram35_run0 :=
  box11104_14_gram35_run0_eq

private def box11104_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram35_run0 0 0 3 6 (39076417321973) false).map Grid.toRows)
private def box11104_14_gram35_left : Option (Grid 12) := box11104_14_gram35_leftRows.map Grid.ofRows
private theorem box11104_14_gram35_left_eq : splitChild? row11104Orientation.signs box11104_14_gram35_run0 0 0 3 6 (39076417321973) false = box11104_14_gram35_left := by decide +kernel

private def box11104_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram35_run0 0 0 3 6 (39076417321973) true).map Grid.toRows)
private def box11104_14_gram35_right : Option (Grid 12) := box11104_14_gram35_rightRows.map Grid.ofRows
private theorem box11104_14_gram35_right_eq : splitChild? row11104Orientation.signs box11104_14_gram35_run0 0 0 3 6 (39076417321973) true = box11104_14_gram35_right := by decide +kernel

private def box11104_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram35_left.bind (run row11104Orientation.signs 32 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a3403240742054baa0b975b853b850b8b397b097b276b285a285b6a4b5a4b584a964a8649764b0735463726342635163a6538643a342a0426532b67187318490b480824072403240742054bab397b197b097a285b584a674a8649764b483b0738763546372634263a65386438243814380436532a34190318490b180a34082403240a1407420a7b9a0b9b397b197b097a6749764b07372634263716393419031724032407430b39793649164b683b183617375637463726342637063614360436532))).map Grid.toRows)
private def box11104_14_gram36_run0 : Option (Grid 12) := box11104_14_gram36_run0Rows.map Grid.ofRows
private theorem box11104_14_gram36_run0_eq : (box11104_14_gram35_left.bind (run row11104Orientation.signs 32 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a3403240742054baa0b975b853b850b8b397b097b276b285a285b6a4b5a4b584a964a8649764b0735463726342635163a6538643a342a0426532b67187318490b480824072403240742054bab397b197b097a285b584a674a8649764b483b0738763546372634263a65386438243814380436532a34190318490b180a34082403240a1407420a7b9a0b9b397b197b097a6749764b07372634263716393419031724032407430b39793649164b683b183617375637463726342637063614360436532)) = box11104_14_gram36_run0 := by decide +kernel

private def box11104_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram36_run0.bind (run row11104Orientation.signs 32 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a3403240742054baa0b975b853b850b8b397b097b276b285a285b6a4b5a4b584a964a8649764b0735463726342635163a6538643a342a0426532b67187318490b480824072403240742054bab397b197b097a285b584a674a8649764b483b0738763546372634263a65386438243814380436532a34190318490b180a34082403240))).map Grid.toRows)
private def box11104_14_gram36_run32 : Option (Grid 12) := box11104_14_gram36_run32Rows.map Grid.ofRows
private theorem box11104_14_gram36_run32_eq : (box11104_14_gram36_run0.bind (run row11104Orientation.signs 32 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a3403240742054baa0b975b853b850b8b397b097b276b285a285b6a4b5a4b584a964a8649764b0735463726342635163a6538643a342a0426532b67187318490b480824072403240742054bab397b197b097a285b584a674a8649764b483b0738763546372634263a65386438243814380436532a34190318490b180a34082403240)) = box11104_14_gram36_run32 := by decide +kernel

private def box11104_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram36_run32.bind (run row11104Orientation.signs 32 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a3403240742054baa0b975b853b850b8b397b097b276b285a285b6a4b5a4b584a964a8649764b0735463726342635163a6538643a342a0426532b67187318490b480))).map Grid.toRows)
private def box11104_14_gram36_run64 : Option (Grid 12) := box11104_14_gram36_run64Rows.map Grid.ofRows
private theorem box11104_14_gram36_run64_eq : (box11104_14_gram36_run32.bind (run row11104Orientation.signs 32 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a3403240742054baa0b975b853b850b8b397b097b276b285a285b6a4b5a4b584a964a8649764b0735463726342635163a6538643a342a0426532b67187318490b480)) = box11104_14_gram36_run64 := by decide +kernel

private def box11104_14_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram36_run64.bind (run row11104Orientation.signs 21 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a340))).map Grid.toRows)
private def box11104_14_gram36_run96 : Option (Grid 12) := box11104_14_gram36_run96Rows.map Grid.ofRows
private theorem box11104_14_gram36_run96_eq : (box11104_14_gram36_run64.bind (run row11104Orientation.signs 21 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a340)) = box11104_14_gram36_run96 := by decide +kernel

private theorem box11104_14_gram36_run : box11104_14_gram35_left.bind (run row11104Orientation.signs 117 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a3403240742054baa0b975b853b850b8b397b097b276b285a285b6a4b5a4b584a964a8649764b0735463726342635163a6538643a342a0426532b67187318490b480824072403240742054bab397b197b097a285b584a674a8649764b483b0738763546372634263a65386438243814380436532a34190318490b180a34082403240a1407420a7b9a0b9b397b197b097a6749764b07372634263716393419031724032407430b39793649164b683b183617375637463726342637063614360436532) = box11104_14_gram36_run96 :=
  run_from_eq row11104Orientation.signs 32 85 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a3403240742054baa0b975b853b850b8b397b097b276b285a285b6a4b5a4b584a964a8649764b0735463726342635163a6538643a342a0426532b67187318490b480824072403240742054bab397b197b097a285b584a674a8649764b483b0738763546372634263a65386438243814380436532a34190318490b180a34082403240a1407420a7b9a0b9b397b197b097a6749764b07372634263716393419031724032407430b39793649164b683b183617375637463726342637063614360436532 box11104_14_gram36_run0_eq (run_from_eq row11104Orientation.signs 32 53 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a3403240742054baa0b975b853b850b8b397b097b276b285a285b6a4b5a4b584a964a8649764b0735463726342635163a6538643a342a0426532b67187318490b480824072403240742054bab397b197b097a285b584a674a8649764b483b0738763546372634263a65386438243814380436532a34190318490b180a34082403240 box11104_14_gram36_run32_eq (run_from_eq row11104Orientation.signs 32 21 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a3403240742054baa0b975b853b850b8b397b097b276b285a285b6a4b5a4b584a964a8649764b0735463726342635163a6538643a342a0426532b67187318490b480 box11104_14_gram36_run64_eq (box11104_14_gram36_run96_eq)))

def box11104_14_gram36 : Tree 12 := .close 117 0x407674b5b4756075746575b4b5a460a4b574a0545463a653b4a2a3425342a042504265327561b480a3403240742054baa0b975b853b850b8b397b097b276b285a285b6a4b5a4b584a964a8649764b0735463726342635163a6538643a342a0426532b67187318490b480824072403240742054bab397b197b097a285b584a674a8649764b483b0738763546372634263a65386438243814380436532a34190318490b180a34082403240a1407420a7b9a0b9b397b197b097a6749764b07372634263716393419031724032407430b39793649164b683b183617375637463726342637063614360436532
private theorem box11104_14_gram36_checked : box11104_14_gram36.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram36_run (by decide +kernel)

private def box11104_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram35_right.bind (run row11104Orientation.signs 29 0x54bab57372637532b480a3403240a197a097b073a7b9b397976474637263426391437561324074309364a2547563546342635163706360436532))).map Grid.toRows)
private def box11104_14_gram37_run0 : Option (Grid 12) := box11104_14_gram37_run0Rows.map Grid.ofRows
private theorem box11104_14_gram37_run0_eq : (box11104_14_gram35_right.bind (run row11104Orientation.signs 29 0x54bab57372637532b480a3403240a197a097b073a7b9b397976474637263426391437561324074309364a2547563546342635163706360436532)) = box11104_14_gram37_run0 := by decide +kernel

private theorem box11104_14_gram37_run : box11104_14_gram35_right.bind (run row11104Orientation.signs 29 0x54bab57372637532b480a3403240a197a097b073a7b9b397976474637263426391437561324074309364a2547563546342635163706360436532) = box11104_14_gram37_run0 :=
  box11104_14_gram37_run0_eq

private def box11104_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram37_run0 0 0 3 4 (76771866361946) false).map Grid.toRows)
private def box11104_14_gram37_left : Option (Grid 12) := box11104_14_gram37_leftRows.map Grid.ofRows
private theorem box11104_14_gram37_left_eq : splitChild? row11104Orientation.signs box11104_14_gram37_run0 0 0 3 4 (76771866361946) false = box11104_14_gram37_left := by decide +kernel

private def box11104_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram37_run0 0 0 3 4 (76771866361946) true).map Grid.toRows)
private def box11104_14_gram37_right : Option (Grid 12) := box11104_14_gram37_rightRows.map Grid.ofRows
private theorem box11104_14_gram37_right_eq : splitChild? row11104Orientation.signs box11104_14_gram37_run0 0 0 3 4 (76771866361946) true = box11104_14_gram37_right := by decide +kernel

private def box11104_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram37_left.bind (run row11104Orientation.signs 32 0xa74242baa7b974a5b285a28575a4a274a964a864a764b483756354637263a65386438243a342753265328490a340324054baa7b9b597b397b29775a4a6749764956493649264b2737463546372634263a25392439043804375326532a34140313240))).map Grid.toRows)
private def box11104_14_gram38_run0 : Option (Grid 12) := box11104_14_gram38_run0Rows.map Grid.ofRows
private theorem box11104_14_gram38_run0_eq : (box11104_14_gram37_left.bind (run row11104Orientation.signs 32 0xa74242baa7b974a5b285a28575a4a274a964a864a764b483756354637263a65386438243a342753265328490a340324054baa7b9b597b397b29775a4a6749764956493649264b2737463546372634263a25392439043804375326532a34140313240)) = box11104_14_gram38_run0 := by decide +kernel

private def box11104_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram38_run0.bind (run row11104Orientation.signs 17 0xa74242baa7b974a5b285a28575a4a274a964a864a764b483756354637263a6538643))).map Grid.toRows)
private def box11104_14_gram38_run32 : Option (Grid 12) := box11104_14_gram38_run32Rows.map Grid.ofRows
private theorem box11104_14_gram38_run32_eq : (box11104_14_gram38_run0.bind (run row11104Orientation.signs 17 0xa74242baa7b974a5b285a28575a4a274a964a864a764b483756354637263a6538643)) = box11104_14_gram38_run32 := by decide +kernel

private theorem box11104_14_gram38_run : box11104_14_gram37_left.bind (run row11104Orientation.signs 49 0xa74242baa7b974a5b285a28575a4a274a964a864a764b483756354637263a65386438243a342753265328490a340324054baa7b9b597b397b29775a4a6749764956493649264b2737463546372634263a25392439043804375326532a34140313240) = box11104_14_gram38_run32 :=
  run_from_eq row11104Orientation.signs 32 17 0xa74242baa7b974a5b285a28575a4a274a964a864a764b483756354637263a65386438243a342753265328490a340324054baa7b9b597b397b29775a4a6749764956493649264b2737463546372634263a25392439043804375326532a34140313240 box11104_14_gram38_run0_eq (box11104_14_gram38_run32_eq)

def box11104_14_gram38 : Tree 12 := .close 49 0xa74242baa7b974a5b285a28575a4a274a964a864a764b483756354637263a65386438243a342753265328490a340324054baa7b9b597b397b29775a4a6749764956493649264b2737463546372634263a25392439043804375326532a34140313240
private theorem box11104_14_gram38_checked : box11104_14_gram38.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram38_run (by decide +kernel)

private def box11104_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram37_right.bind (run row11104Orientation.signs 32 0xb475746575b4b5a4b5745463b4a2b48075ba54bab297b097b285a285a864a7649264b573b273756372634263a653864392438243904375326532a3418490b4803240b397a197b097a674976493647463426391439043804340313240))).map Grid.toRows)
private def box11104_14_gram39_run0 : Option (Grid 12) := box11104_14_gram39_run0Rows.map Grid.ofRows
private theorem box11104_14_gram39_run0_eq : (box11104_14_gram37_right.bind (run row11104Orientation.signs 32 0xb475746575b4b5a4b5745463b4a2b48075ba54bab297b097b285a285a864a7649264b573b273756372634263a653864392438243904375326532a3418490b4803240b397a197b097a674976493647463426391439043804340313240)) = box11104_14_gram39_run0 := by decide +kernel

private def box11104_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram39_run0.bind (run row11104Orientation.signs 14 0xb475746575b4b5a4b5745463b4a2b48075ba54bab297b097b285a285))).map Grid.toRows)
private def box11104_14_gram39_run32 : Option (Grid 12) := box11104_14_gram39_run32Rows.map Grid.ofRows
private theorem box11104_14_gram39_run32_eq : (box11104_14_gram39_run0.bind (run row11104Orientation.signs 14 0xb475746575b4b5a4b5745463b4a2b48075ba54bab297b097b285a285)) = box11104_14_gram39_run32 := by decide +kernel

private theorem box11104_14_gram39_run : box11104_14_gram37_right.bind (run row11104Orientation.signs 46 0xb475746575b4b5a4b5745463b4a2b48075ba54bab297b097b285a285a864a7649264b573b273756372634263a653864392438243904375326532a3418490b4803240b397a197b097a674976493647463426391439043804340313240) = box11104_14_gram39_run32 :=
  run_from_eq row11104Orientation.signs 32 14 0xb475746575b4b5a4b5745463b4a2b48075ba54bab297b097b285a285a864a7649264b573b273756372634263a653864392438243904375326532a3418490b4803240b397a197b097a674976493647463426391439043804340313240 box11104_14_gram39_run0_eq (box11104_14_gram39_run32_eq)

def box11104_14_gram39 : Tree 12 := .close 46 0xb475746575b4b5a4b5745463b4a2b48075ba54bab297b097b285a285a864a7649264b573b273756372634263a653864392438243904375326532a3418490b4803240b397a197b097a674976493647463426391439043804340313240
private theorem box11104_14_gram39_checked : box11104_14_gram39.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram39_run (by decide +kernel)

def box11104_14_gram37 : Tree 12 := .split 29 0x54bab57372637532b480a3403240a197a097b073a7b9b397976474637263426391437561324074309364a2547563546342635163706360436532 3 4 (76771866361946) box11104_14_gram38 box11104_14_gram39
private theorem box11104_14_gram37_checked : box11104_14_gram37.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram37_run box11104_14_gram37_left_eq box11104_14_gram37_right_eq box11104_14_gram38_checked box11104_14_gram39_checked

def box11104_14_gram35 : Tree 12 := .split 22 0x814380438490804384908043849080438490324042638043849032404263914390439364a041904140313240 3 6 (39076417321973) box11104_14_gram36 box11104_14_gram37
private theorem box11104_14_gram35_checked : box11104_14_gram35.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram35_run box11104_14_gram35_left_eq box11104_14_gram35_right_eq box11104_14_gram36_checked box11104_14_gram37_checked

private def box11104_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram34_right.bind (run row11104Orientation.signs 3 0xb39793644031))).map Grid.toRows)
private def box11104_14_gram40_run0 : Option (Grid 12) := box11104_14_gram40_run0Rows.map Grid.ofRows
private theorem box11104_14_gram40_run0_eq : (box11104_14_gram34_right.bind (run row11104Orientation.signs 3 0xb39793644031)) = box11104_14_gram40_run0 := by decide +kernel

private theorem box11104_14_gram40_run : box11104_14_gram34_right.bind (run row11104Orientation.signs 3 0xb39793644031) = box11104_14_gram40_run0 :=
  box11104_14_gram40_run0_eq

private def box11104_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram40_run0 0 0 3 6 (39076417321973) false).map Grid.toRows)
private def box11104_14_gram40_left : Option (Grid 12) := box11104_14_gram40_leftRows.map Grid.ofRows
private theorem box11104_14_gram40_left_eq : splitChild? row11104Orientation.signs box11104_14_gram40_run0 0 0 3 6 (39076417321973) false = box11104_14_gram40_left := by decide +kernel

private def box11104_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram40_run0 0 0 3 6 (39076417321973) true).map Grid.toRows)
private def box11104_14_gram40_right : Option (Grid 12) := box11104_14_gram40_rightRows.map Grid.ofRows
private theorem box11104_14_gram40_right_eq : splitChild? row11104Orientation.signs box11104_14_gram40_run0 0 0 3 6 (39076417321973) true = box11104_14_gram40_right := by decide +kernel

private def box11104_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram40_left.bind (run row11104Orientation.signs 2 0x63416173))).map Grid.toRows)
private def box11104_14_gram41_run0 : Option (Grid 12) := box11104_14_gram41_run0Rows.map Grid.ofRows
private theorem box11104_14_gram41_run0_eq : (box11104_14_gram40_left.bind (run row11104Orientation.signs 2 0x63416173)) = box11104_14_gram41_run0 := by decide +kernel

private theorem box11104_14_gram41_run : box11104_14_gram40_left.bind (run row11104Orientation.signs 2 0x63416173) = box11104_14_gram41_run0 :=
  box11104_14_gram41_run0_eq

def box11104_14_gram41 : Tree 12 := .close 2 0x63416173
private theorem box11104_14_gram41_checked : box11104_14_gram41.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram41_run (by decide +kernel)

private def box11104_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram40_right.bind (run row11104Orientation.signs 14 0x84909043906275617430936475634263516370639243614360436532))).map Grid.toRows)
private def box11104_14_gram42_run0 : Option (Grid 12) := box11104_14_gram42_run0Rows.map Grid.ofRows
private theorem box11104_14_gram42_run0_eq : (box11104_14_gram40_right.bind (run row11104Orientation.signs 14 0x84909043906275617430936475634263516370639243614360436532)) = box11104_14_gram42_run0 := by decide +kernel

private theorem box11104_14_gram42_run : box11104_14_gram40_right.bind (run row11104Orientation.signs 14 0x84909043906275617430936475634263516370639243614360436532) = box11104_14_gram42_run0 :=
  box11104_14_gram42_run0_eq

private def box11104_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram42_run0 0 0 3 4 (95969268003241) false).map Grid.toRows)
private def box11104_14_gram42_left : Option (Grid 12) := box11104_14_gram42_leftRows.map Grid.ofRows
private theorem box11104_14_gram42_left_eq : splitChild? row11104Orientation.signs box11104_14_gram42_run0 0 0 3 4 (95969268003241) false = box11104_14_gram42_left := by decide +kernel

private def box11104_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram42_run0 0 0 3 4 (95969268003241) true).map Grid.toRows)
private def box11104_14_gram42_right : Option (Grid 12) := box11104_14_gram42_rightRows.map Grid.ofRows
private theorem box11104_14_gram42_right_eq : splitChild? row11104Orientation.signs box11104_14_gram42_run0 0 0 3 4 (95969268003241) true = box11104_14_gram42_right := by decide +kernel

private def box11104_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram42_left.bind (run row11104Orientation.signs 32 0x631060b7b6a7b6a4b0a4a674a764a653b4a2a342a04265326032b480a240b297b097a097b285b0a4a25382438043a342a0428490b980b4803240a7b9b097a9649264b57372634263a653a253904380436532a3418490a3403240b397a197a097a67497649364b273b073746372634263706391436143904380436043403132407430))).map Grid.toRows)
private def box11104_14_gram43_run0 : Option (Grid 12) := box11104_14_gram43_run0Rows.map Grid.ofRows
private theorem box11104_14_gram43_run0_eq : (box11104_14_gram42_left.bind (run row11104Orientation.signs 32 0x631060b7b6a7b6a4b0a4a674a764a653b4a2a342a04265326032b480a240b297b097a097b285b0a4a25382438043a342a0428490b980b4803240a7b9b097a9649264b57372634263a653a253904380436532a3418490a3403240b397a197a097a67497649364b273b073746372634263706391436143904380436043403132407430)) = box11104_14_gram43_run0 := by decide +kernel

private def box11104_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram43_run0.bind (run row11104Orientation.signs 32 0x631060b7b6a7b6a4b0a4a674a764a653b4a2a342a04265326032b480a240b297b097a097b285b0a4a25382438043a342a0428490b980b4803240a7b9b097a9649264))).map Grid.toRows)
private def box11104_14_gram43_run32 : Option (Grid 12) := box11104_14_gram43_run32Rows.map Grid.ofRows
private theorem box11104_14_gram43_run32_eq : (box11104_14_gram43_run0.bind (run row11104Orientation.signs 32 0x631060b7b6a7b6a4b0a4a674a764a653b4a2a342a04265326032b480a240b297b097a097b285b0a4a25382438043a342a0428490b980b4803240a7b9b097a9649264)) = box11104_14_gram43_run32 := by decide +kernel

private def box11104_14_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram43_run32.bind (run row11104Orientation.signs 1 0x6310))).map Grid.toRows)
private def box11104_14_gram43_run64 : Option (Grid 12) := box11104_14_gram43_run64Rows.map Grid.ofRows
private theorem box11104_14_gram43_run64_eq : (box11104_14_gram43_run32.bind (run row11104Orientation.signs 1 0x6310)) = box11104_14_gram43_run64 := by decide +kernel

private theorem box11104_14_gram43_run : box11104_14_gram42_left.bind (run row11104Orientation.signs 65 0x631060b7b6a7b6a4b0a4a674a764a653b4a2a342a04265326032b480a240b297b097a097b285b0a4a25382438043a342a0428490b980b4803240a7b9b097a9649264b57372634263a653a253904380436532a3418490a3403240b397a197a097a67497649364b273b073746372634263706391436143904380436043403132407430) = box11104_14_gram43_run64 :=
  run_from_eq row11104Orientation.signs 32 33 0x631060b7b6a7b6a4b0a4a674a764a653b4a2a342a04265326032b480a240b297b097a097b285b0a4a25382438043a342a0428490b980b4803240a7b9b097a9649264b57372634263a653a253904380436532a3418490a3403240b397a197a097a67497649364b273b073746372634263706391436143904380436043403132407430 box11104_14_gram43_run0_eq (run_from_eq row11104Orientation.signs 32 1 0x631060b7b6a7b6a4b0a4a674a764a653b4a2a342a04265326032b480a240b297b097a097b285b0a4a25382438043a342a0428490b980b4803240a7b9b097a9649264 box11104_14_gram43_run32_eq (box11104_14_gram43_run64_eq))

def box11104_14_gram43 : Tree 12 := .close 65 0x631060b7b6a7b6a4b0a4a674a764a653b4a2a342a04265326032b480a240b297b097a097b285b0a4a25382438043a342a0428490b980b4803240a7b9b097a9649264b57372634263a653a253904380436532a3418490a3403240b397a197a097a67497649364b273b073746372634263706391436143904380436043403132407430
private theorem box11104_14_gram43_checked : box11104_14_gram43.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram43_run (by decide +kernel)

private def box11104_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram42_right.bind (run row11104Orientation.signs 32 0xb0a4b4a2a042b480b240b097b285a285b0a4b574b4a08490b980b480a8408240a097b0a480439062a0428490b480b09792644263a2539043804390626032a3418490a3403240a7b9a0b9a197b0979074976493649264b07374635463426370639143804360439062603240313240))).map Grid.toRows)
private def box11104_14_gram44_run0 : Option (Grid 12) := box11104_14_gram44_run0Rows.map Grid.ofRows
private theorem box11104_14_gram44_run0_eq : (box11104_14_gram42_right.bind (run row11104Orientation.signs 32 0xb0a4b4a2a042b480b240b097b285a285b0a4b574b4a08490b980b480a8408240a097b0a480439062a0428490b480b09792644263a2539043804390626032a3418490a3403240a7b9a0b9a197b0979074976493649264b07374635463426370639143804360439062603240313240)) = box11104_14_gram44_run0 := by decide +kernel

private def box11104_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram44_run0.bind (run row11104Orientation.signs 23 0xb0a4b4a2a042b480b240b097b285a285b0a4b574b4a08490b980b480a8408240a097b0a480439062a0428490b480))).map Grid.toRows)
private def box11104_14_gram44_run32 : Option (Grid 12) := box11104_14_gram44_run32Rows.map Grid.ofRows
private theorem box11104_14_gram44_run32_eq : (box11104_14_gram44_run0.bind (run row11104Orientation.signs 23 0xb0a4b4a2a042b480b240b097b285a285b0a4b574b4a08490b980b480a8408240a097b0a480439062a0428490b480)) = box11104_14_gram44_run32 := by decide +kernel

private theorem box11104_14_gram44_run : box11104_14_gram42_right.bind (run row11104Orientation.signs 55 0xb0a4b4a2a042b480b240b097b285a285b0a4b574b4a08490b980b480a8408240a097b0a480439062a0428490b480b09792644263a2539043804390626032a3418490a3403240a7b9a0b9a197b0979074976493649264b07374635463426370639143804360439062603240313240) = box11104_14_gram44_run32 :=
  run_from_eq row11104Orientation.signs 32 23 0xb0a4b4a2a042b480b240b097b285a285b0a4b574b4a08490b980b480a8408240a097b0a480439062a0428490b480b09792644263a2539043804390626032a3418490a3403240a7b9a0b9a197b0979074976493649264b07374635463426370639143804360439062603240313240 box11104_14_gram44_run0_eq (box11104_14_gram44_run32_eq)

def box11104_14_gram44 : Tree 12 := .close 55 0xb0a4b4a2a042b480b240b097b285a285b0a4b574b4a08490b980b480a8408240a097b0a480439062a0428490b480b09792644263a2539043804390626032a3418490a3403240a7b9a0b9a197b0979074976493649264b07374635463426370639143804360439062603240313240
private theorem box11104_14_gram44_checked : box11104_14_gram44.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram44_run (by decide +kernel)

def box11104_14_gram42 : Tree 12 := .split 14 0x84909043906275617430936475634263516370639243614360436532 3 4 (95969268003241) box11104_14_gram43 box11104_14_gram44
private theorem box11104_14_gram42_checked : box11104_14_gram42.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram42_run box11104_14_gram42_left_eq box11104_14_gram42_right_eq box11104_14_gram43_checked box11104_14_gram44_checked

def box11104_14_gram40 : Tree 12 := .split 3 0xb39793644031 3 6 (39076417321973) box11104_14_gram41 box11104_14_gram42
private theorem box11104_14_gram40_checked : box11104_14_gram40.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram40_run box11104_14_gram40_left_eq box11104_14_gram40_right_eq box11104_14_gram41_checked box11104_14_gram42_checked

def box11104_14_gram34 : Tree 12 := .split 0 0x0 3 4 (86370567182594) box11104_14_gram35 box11104_14_gram40
theorem box11104_14_gram34_checked : box11104_14_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram34_run box11104_14_gram34_left_eq box11104_14_gram34_right_eq box11104_14_gram35_checked box11104_14_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

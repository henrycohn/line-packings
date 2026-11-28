module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.Bounds

/-! # Gram checks for row 27773 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram1_right.bind (run row27773Orientation.signs 21 0x813271326132823173212130321021303210637280322130321021303210a28776428271823121303210))).map Grid.toRows)
private def box27773_9_gram33_run0 : Option (Grid 12) := box27773_9_gram33_run0Rows.map Grid.ofRows
private theorem box27773_9_gram33_run0_eq : (box27773_9_gram1_right.bind (run row27773Orientation.signs 21 0x813271326132823173212130321021303210637280322130321021303210a28776428271823121303210)) = box27773_9_gram33_run0 := by decide +kernel

private theorem box27773_9_gram33_run : box27773_9_gram1_right.bind (run row27773Orientation.signs 21 0x813271326132823173212130321021303210637280322130321021303210a28776428271823121303210) = box27773_9_gram33_run0 :=
  box27773_9_gram33_run0_eq

private def box27773_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram33_run0 0 0 0 5 (73718392573747) false).map Grid.toRows)
private def box27773_9_gram33_left : Option (Grid 12) := box27773_9_gram33_leftRows.map Grid.ofRows
private theorem box27773_9_gram33_left_eq : splitChild? row27773Orientation.signs box27773_9_gram33_run0 0 0 0 5 (73718392573747) false = box27773_9_gram33_left := by decide +kernel

private def box27773_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram33_run0 0 0 0 5 (73718392573747) true).map Grid.toRows)
private def box27773_9_gram33_right : Option (Grid 12) := box27773_9_gram33_rightRows.map Grid.ofRows
private theorem box27773_9_gram33_right_eq : splitChild? row27773Orientation.signs box27773_9_gram33_run0 0 0 0 5 (73718392573747) true = box27773_9_gram33_right := by decide +kernel

private def box27773_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram33_left.bind (run row27773Orientation.signs 21 0xa6734372a35260427632a2814031a321a265b264635261528132a781a281827143514251532143505210))).map Grid.toRows)
private def box27773_9_gram34_run0 : Option (Grid 12) := box27773_9_gram34_run0Rows.map Grid.ofRows
private theorem box27773_9_gram34_run0_eq : (box27773_9_gram33_left.bind (run row27773Orientation.signs 21 0xa6734372a35260427632a2814031a321a265b264635261528132a781a281827143514251532143505210)) = box27773_9_gram34_run0 := by decide +kernel

private theorem box27773_9_gram34_run : box27773_9_gram33_left.bind (run row27773Orientation.signs 21 0xa6734372a35260427632a2814031a321a265b264635261528132a781a281827143514251532143505210) = box27773_9_gram34_run0 :=
  box27773_9_gram34_run0_eq

private def box27773_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram34_run0 0 0 0 5 (51813304320637) false).map Grid.toRows)
private def box27773_9_gram34_left : Option (Grid 12) := box27773_9_gram34_leftRows.map Grid.ofRows
private theorem box27773_9_gram34_left_eq : splitChild? row27773Orientation.signs box27773_9_gram34_run0 0 0 0 5 (51813304320637) false = box27773_9_gram34_left := by decide +kernel

private def box27773_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram34_run0 0 0 0 5 (51813304320637) true).map Grid.toRows)
private def box27773_9_gram34_right : Option (Grid 12) := box27773_9_gram34_rightRows.map Grid.ofRows
private theorem box27773_9_gram34_right_eq : splitChild? row27773Orientation.signs box27773_9_gram34_run0 0 0 0 5 (51813304320637) true = box27773_9_gram34_right := by decide +kernel

private def box27773_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram34_left.bind (run row27773Orientation.signs 32 0x40b6b0a5b495b574b593a083b7926072b362b062a352b7a1a781a2815341b490435092509540a2b6b7a5b2a5a265b165a165b06571547054b593b493b193a673975391539053b362b062a35263526152605276327532a051405153414031502163504350915095405210))).map Grid.toRows)
private def box27773_9_gram35_run0 : Option (Grid 12) := box27773_9_gram35_run0Rows.map Grid.ofRows
private theorem box27773_9_gram35_run0_eq : (box27773_9_gram34_left.bind (run row27773Orientation.signs 32 0x40b6b0a5b495b574b593a083b7926072b362b062a352b7a1a781a2815341b490435092509540a2b6b7a5b2a5a265b165a165b06571547054b593b493b193a673975391539053b362b062a35263526152605276327532a051405153414031502163504350915095405210)) = box27773_9_gram35_run0 := by decide +kernel

private def box27773_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram35_run0.bind (run row27773Orientation.signs 21 0x40b6b0a5b495b574b593a083b7926072b362b062a352b7a1a781a2815341b490435092509540a2b6b7a5))).map Grid.toRows)
private def box27773_9_gram35_run32 : Option (Grid 12) := box27773_9_gram35_run32Rows.map Grid.ofRows
private theorem box27773_9_gram35_run32_eq : (box27773_9_gram35_run0.bind (run row27773Orientation.signs 21 0x40b6b0a5b495b574b593a083b7926072b362b062a352b7a1a781a2815341b490435092509540a2b6b7a5)) = box27773_9_gram35_run32 := by decide +kernel

private theorem box27773_9_gram35_run : box27773_9_gram34_left.bind (run row27773Orientation.signs 53 0x40b6b0a5b495b574b593a083b7926072b362b062a352b7a1a781a2815341b490435092509540a2b6b7a5b2a5a265b165a165b06571547054b593b493b193a673975391539053b362b062a35263526152605276327532a051405153414031502163504350915095405210) = box27773_9_gram35_run32 :=
  run_from_eq row27773Orientation.signs 32 21 0x40b6b0a5b495b574b593a083b7926072b362b062a352b7a1a781a2815341b490435092509540a2b6b7a5b2a5a265b165a165b06571547054b593b493b193a673975391539053b362b062a35263526152605276327532a051405153414031502163504350915095405210 box27773_9_gram35_run0_eq (box27773_9_gram35_run32_eq)

def box27773_9_gram35 : Tree 12 := .close 53 0x40b6b0a5b495b574b593a083b7926072b362b062a352b7a1a781a2815341b490435092509540a2b6b7a5b2a5a265b165a165b06571547054b593b493b193a673975391539053b362b062a35263526152605276327532a051405153414031502163504350915095405210
private theorem box27773_9_gram35_checked : box27773_9_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram35_run (by decide +kernel)

private def box27773_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram34_right.bind (run row27773Orientation.signs 28 0x90539540a2b660a5a0839053a621a3219540a2b69053a352a6219540a2b69053a621a2b6a6219540a2b6a621b26490534051423143509540))).map Grid.toRows)
private def box27773_9_gram36_run0 : Option (Grid 12) := box27773_9_gram36_run0Rows.map Grid.ofRows
private theorem box27773_9_gram36_run0_eq : (box27773_9_gram34_right.bind (run row27773Orientation.signs 28 0x90539540a2b660a5a0839053a621a3219540a2b69053a352a6219540a2b69053a621a2b6a6219540a2b6a621b26490534051423143509540)) = box27773_9_gram36_run0 := by decide +kernel

private theorem box27773_9_gram36_run : box27773_9_gram34_right.bind (run row27773Orientation.signs 28 0x90539540a2b660a5a0839053a621a3219540a2b69053a352a6219540a2b69053a621a2b6a6219540a2b6a621b26490534051423143509540) = box27773_9_gram36_run0 :=
  box27773_9_gram36_run0_eq

private def box27773_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram36_run0 0 0 0 5 (62765848447192) false).map Grid.toRows)
private def box27773_9_gram36_left : Option (Grid 12) := box27773_9_gram36_leftRows.map Grid.ofRows
private theorem box27773_9_gram36_left_eq : splitChild? row27773Orientation.signs box27773_9_gram36_run0 0 0 0 5 (62765848447192) false = box27773_9_gram36_left := by decide +kernel

private def box27773_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram36_run0 0 0 0 5 (62765848447192) true).map Grid.toRows)
private def box27773_9_gram36_right : Option (Grid 12) := box27773_9_gram36_rightRows.map Grid.ofRows
private theorem box27773_9_gram36_right_eq : splitChild? row27773Orientation.signs box27773_9_gram36_run0 0 0 0 5 (62765848447192) true = box27773_9_gram36_right := by decide +kernel

private def box27773_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram36_left.bind (run row27773Orientation.signs 32 0x50b6b0a5a065b593a0836072b362b062a352b052a2b6b2a57054b5936372b36263509540a2b660a5b264a083a3527532a28140518231423173214350325053105210))).map Grid.toRows)
private def box27773_9_gram37_run0 : Option (Grid 12) := box27773_9_gram37_run0Rows.map Grid.ofRows
private theorem box27773_9_gram37_run0_eq : (box27773_9_gram36_left.bind (run row27773Orientation.signs 32 0x50b6b0a5a065b593a0836072b362b062a352b052a2b6b2a57054b5936372b36263509540a2b660a5b264a083a3527532a28140518231423173214350325053105210)) = box27773_9_gram37_run0 := by decide +kernel

private def box27773_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram37_run0.bind (run row27773Orientation.signs 1 0x50b6))).map Grid.toRows)
private def box27773_9_gram37_run32 : Option (Grid 12) := box27773_9_gram37_run32Rows.map Grid.ofRows
private theorem box27773_9_gram37_run32_eq : (box27773_9_gram37_run0.bind (run row27773Orientation.signs 1 0x50b6)) = box27773_9_gram37_run32 := by decide +kernel

private theorem box27773_9_gram37_run : box27773_9_gram36_left.bind (run row27773Orientation.signs 33 0x50b6b0a5a065b593a0836072b362b062a352b052a2b6b2a57054b5936372b36263509540a2b660a5b264a083a3527532a28140518231423173214350325053105210) = box27773_9_gram37_run32 :=
  run_from_eq row27773Orientation.signs 32 1 0x50b6b0a5a065b593a0836072b362b062a352b052a2b6b2a57054b5936372b36263509540a2b660a5b264a083a3527532a28140518231423173214350325053105210 box27773_9_gram37_run0_eq (box27773_9_gram37_run32_eq)

def box27773_9_gram37 : Tree 12 := .close 33 0x50b6b0a5a065b593a0836072b362b062a352b052a2b6b2a57054b5936372b36263509540a2b660a5b264a083a3527532a28140518231423173214350325053105210
private theorem box27773_9_gram37_checked : box27773_9_gram37.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram37_run (by decide +kernel)

private def box27773_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram36_right.bind (run row27773Orientation.signs 31 0x85a9a9b696b498a39853a352853282a1a321b490a950a65096506450954060a5a265a065b093a0839053b492b062a3526052405192509540853053105210))).map Grid.toRows)
private def box27773_9_gram38_run0 : Option (Grid 12) := box27773_9_gram38_run0Rows.map Grid.ofRows
private theorem box27773_9_gram38_run0_eq : (box27773_9_gram36_right.bind (run row27773Orientation.signs 31 0x85a9a9b696b498a39853a352853282a1a321b490a950a65096506450954060a5a265a065b093a0839053b492b062a3526052405192509540853053105210)) = box27773_9_gram38_run0 := by decide +kernel

private theorem box27773_9_gram38_run : box27773_9_gram36_right.bind (run row27773Orientation.signs 31 0x85a9a9b696b498a39853a352853282a1a321b490a950a65096506450954060a5a265a065b093a0839053b492b062a3526052405192509540853053105210) = box27773_9_gram38_run0 :=
  box27773_9_gram38_run0_eq

def box27773_9_gram38 : Tree 12 := .close 31 0x85a9a9b696b498a39853a352853282a1a321b490a950a65096506450954060a5a265a065b093a0839053b492b062a3526052405192509540853053105210
private theorem box27773_9_gram38_checked : box27773_9_gram38.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram38_run (by decide +kernel)

def box27773_9_gram36 : Tree 12 := .split 28 0x90539540a2b660a5a0839053a621a3219540a2b69053a352a6219540a2b69053a621a2b6a6219540a2b6a621b26490534051423143509540 0 5 (62765848447192) box27773_9_gram37 box27773_9_gram38
private theorem box27773_9_gram36_checked : box27773_9_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram36_run box27773_9_gram36_left_eq box27773_9_gram36_right_eq box27773_9_gram37_checked box27773_9_gram38_checked

def box27773_9_gram34 : Tree 12 := .split 21 0xa6734372a35260427632a2814031a321a265b264635261528132a781a281827143514251532143505210 0 5 (51813304320637) box27773_9_gram35 box27773_9_gram36
private theorem box27773_9_gram34_checked : box27773_9_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram34_run box27773_9_gram34_left_eq box27773_9_gram34_right_eq box27773_9_gram35_checked box27773_9_gram36_checked

private def box27773_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram33_right.bind (run row27773Orientation.signs 3 0xa28181328271))).map Grid.toRows)
private def box27773_9_gram39_run0 : Option (Grid 12) := box27773_9_gram39_run0Rows.map Grid.ofRows
private theorem box27773_9_gram39_run0_eq : (box27773_9_gram33_right.bind (run row27773Orientation.signs 3 0xa28181328271)) = box27773_9_gram39_run0 := by decide +kernel

private theorem box27773_9_gram39_run : box27773_9_gram33_right.bind (run row27773Orientation.signs 3 0xa28181328271) = box27773_9_gram39_run0 :=
  box27773_9_gram39_run0_eq

private def box27773_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram39_run0 0 0 0 5 (95623480826857) false).map Grid.toRows)
private def box27773_9_gram39_left : Option (Grid 12) := box27773_9_gram39_leftRows.map Grid.ofRows
private theorem box27773_9_gram39_left_eq : splitChild? row27773Orientation.signs box27773_9_gram39_run0 0 0 0 5 (95623480826857) false = box27773_9_gram39_left := by decide +kernel

private def box27773_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram39_run0 0 0 0 5 (95623480826857) true).map Grid.toRows)
private def box27773_9_gram39_right : Option (Grid 12) := box27773_9_gram39_rightRows.map Grid.ofRows
private theorem box27773_9_gram39_right_eq : splitChild? row27773Orientation.signs box27773_9_gram39_run0 0 0 0 5 (95623480826857) true = box27773_9_gram39_right := by decide +kernel

private def box27773_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram39_left.bind (run row27773Orientation.signs 32 0x216561a2a281a6b9a9b6a1656182a6219650a940954096baa9b686a5a065905361828532813282a1a621a9509650a45096409540612086a560a5a08390538532813282a1a3219540a265a0659053a62195408530a475a2659053615260527532405153215210))).map Grid.toRows)
private def box27773_9_gram40_run0 : Option (Grid 12) := box27773_9_gram40_run0Rows.map Grid.ofRows
private theorem box27773_9_gram40_run0_eq : (box27773_9_gram39_left.bind (run row27773Orientation.signs 32 0x216561a2a281a6b9a9b6a1656182a6219650a940954096baa9b686a5a065905361828532813282a1a621a9509650a45096409540612086a560a5a08390538532813282a1a3219540a265a0659053a62195408530a475a2659053615260527532405153215210)) = box27773_9_gram40_run0 := by decide +kernel

private def box27773_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram40_run0.bind (run row27773Orientation.signs 19 0x216561a2a281a6b9a9b6a1656182a6219650a940954096baa9b686a5a0659053618285328132))).map Grid.toRows)
private def box27773_9_gram40_run32 : Option (Grid 12) := box27773_9_gram40_run32Rows.map Grid.ofRows
private theorem box27773_9_gram40_run32_eq : (box27773_9_gram40_run0.bind (run row27773Orientation.signs 19 0x216561a2a281a6b9a9b6a1656182a6219650a940954096baa9b686a5a0659053618285328132)) = box27773_9_gram40_run32 := by decide +kernel

private theorem box27773_9_gram40_run : box27773_9_gram39_left.bind (run row27773Orientation.signs 51 0x216561a2a281a6b9a9b6a1656182a6219650a940954096baa9b686a5a065905361828532813282a1a621a9509650a45096409540612086a560a5a08390538532813282a1a3219540a265a0659053a62195408530a475a2659053615260527532405153215210) = box27773_9_gram40_run32 :=
  run_from_eq row27773Orientation.signs 32 19 0x216561a2a281a6b9a9b6a1656182a6219650a940954096baa9b686a5a065905361828532813282a1a621a9509650a45096409540612086a560a5a08390538532813282a1a3219540a265a0659053a62195408530a475a2659053615260527532405153215210 box27773_9_gram40_run0_eq (box27773_9_gram40_run32_eq)

def box27773_9_gram40 : Tree 12 := .close 51 0x216561a2a281a6b9a9b6a1656182a6219650a940954096baa9b686a5a065905361828532813282a1a621a9509650a45096409540612086a560a5a08390538532813282a1a3219540a265a0659053a62195408530a475a2659053615260527532405153215210
private theorem box27773_9_gram40_checked : box27773_9_gram40.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram40_run (by decide +kernel)

private def box27773_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram39_right.bind (run row27773Orientation.signs 16 0x605252616051612061a560a5a083a382a18282a1a621a321a265a62161525210))).map Grid.toRows)
private def box27773_9_gram41_run0 : Option (Grid 12) := box27773_9_gram41_run0Rows.map Grid.ofRows
private theorem box27773_9_gram41_run0_eq : (box27773_9_gram39_right.bind (run row27773Orientation.signs 16 0x605252616051612061a560a5a083a382a18282a1a621a321a265a62161525210)) = box27773_9_gram41_run0 := by decide +kernel

private theorem box27773_9_gram41_run : box27773_9_gram39_right.bind (run row27773Orientation.signs 16 0x605252616051612061a560a5a083a382a18282a1a621a321a265a62161525210) = box27773_9_gram41_run0 :=
  box27773_9_gram41_run0_eq

def box27773_9_gram41 : Tree 12 := .close 16 0x605252616051612061a560a5a083a382a18282a1a621a321a265a62161525210
private theorem box27773_9_gram41_checked : box27773_9_gram41.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram41_run (by decide +kernel)

def box27773_9_gram39 : Tree 12 := .split 3 0xa28181328271 0 5 (95623480826857) box27773_9_gram40 box27773_9_gram41
private theorem box27773_9_gram39_checked : box27773_9_gram39.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram39_run box27773_9_gram39_left_eq box27773_9_gram39_right_eq box27773_9_gram40_checked box27773_9_gram41_checked

def box27773_9_gram33 : Tree 12 := .split 21 0x813271326132823173212130321021303210637280322130321021303210a28776428271823121303210 0 5 (73718392573747) box27773_9_gram34 box27773_9_gram39
theorem box27773_9_gram33_checked : box27773_9_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram33_run box27773_9_gram33_left_eq box27773_9_gram33_right_eq box27773_9_gram34_checked box27773_9_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

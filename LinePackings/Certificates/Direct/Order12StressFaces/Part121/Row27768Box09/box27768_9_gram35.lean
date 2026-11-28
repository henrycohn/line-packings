module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09.Bounds

/-! # Gram checks for row 27768 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram1_right.bind (run row27768Orientation.signs 9 0x213032107321213032102130321021303210))).map Grid.toRows)
private def box27768_9_gram35_run0 : Option (Grid 12) := box27768_9_gram35_run0Rows.map Grid.ofRows
private theorem box27768_9_gram35_run0_eq : (box27768_9_gram1_right.bind (run row27768Orientation.signs 9 0x213032107321213032102130321021303210)) = box27768_9_gram35_run0 := by decide +kernel

private theorem box27768_9_gram35_run : box27768_9_gram1_right.bind (run row27768Orientation.signs 9 0x213032107321213032102130321021303210) = box27768_9_gram35_run0 :=
  box27768_9_gram35_run0_eq

private def box27768_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram35_run0 0 0 0 5 (73718392573747) false).map Grid.toRows)
private def box27768_9_gram35_left : Option (Grid 12) := box27768_9_gram35_leftRows.map Grid.ofRows
private theorem box27768_9_gram35_left_eq : splitChild? row27768Orientation.signs box27768_9_gram35_run0 0 0 0 5 (73718392573747) false = box27768_9_gram35_left := by decide +kernel

private def box27768_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram35_run0 0 0 0 5 (73718392573747) true).map Grid.toRows)
private def box27768_9_gram35_right : Option (Grid 12) := box27768_9_gram35_rightRows.map Grid.ofRows
private theorem box27768_9_gram35_right_eq : splitChild? row27768Orientation.signs box27768_9_gram35_run0 0 0 0 5 (73718392573747) true = box27768_9_gram35_right := by decide +kernel

private def box27768_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram35_left.bind (run row27768Orientation.signs 32 0xa2717321b264715482739053753287a1732163219540a28771548273905363727532732195407394974242314031435092534031435095409053615243514251532195405210))).map Grid.toRows)
private def box27768_9_gram36_run0 : Option (Grid 12) := box27768_9_gram36_run0Rows.map Grid.ofRows
private theorem box27768_9_gram36_run0_eq : (box27768_9_gram35_left.bind (run row27768Orientation.signs 32 0xa2717321b264715482739053753287a1732163219540a28771548273905363727532732195407394974242314031435092534031435095409053615243514251532195405210)) = box27768_9_gram36_run0 := by decide +kernel

private def box27768_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram36_run0.bind (run row27768Orientation.signs 3 0xa2717321b264))).map Grid.toRows)
private def box27768_9_gram36_run32 : Option (Grid 12) := box27768_9_gram36_run32Rows.map Grid.ofRows
private theorem box27768_9_gram36_run32_eq : (box27768_9_gram36_run0.bind (run row27768Orientation.signs 3 0xa2717321b264)) = box27768_9_gram36_run32 := by decide +kernel

private theorem box27768_9_gram36_run : box27768_9_gram35_left.bind (run row27768Orientation.signs 35 0xa2717321b264715482739053753287a1732163219540a28771548273905363727532732195407394974242314031435092534031435095409053615243514251532195405210) = box27768_9_gram36_run32 :=
  run_from_eq row27768Orientation.signs 32 3 0xa2717321b264715482739053753287a1732163219540a28771548273905363727532732195407394974242314031435092534031435095409053615243514251532195405210 box27768_9_gram36_run0_eq (box27768_9_gram36_run32_eq)

private def box27768_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram36_run32 0 0 0 5 (51813304320637) false).map Grid.toRows)
private def box27768_9_gram36_left : Option (Grid 12) := box27768_9_gram36_leftRows.map Grid.ofRows
private theorem box27768_9_gram36_left_eq : splitChild? row27768Orientation.signs box27768_9_gram36_run32 0 0 0 5 (51813304320637) false = box27768_9_gram36_left := by decide +kernel

private def box27768_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram36_run32 0 0 0 5 (51813304320637) true).map Grid.toRows)
private def box27768_9_gram36_right : Option (Grid 12) := box27768_9_gram36_rightRows.map Grid.ofRows
private theorem box27768_9_gram36_right_eq : splitChild? row27768Orientation.signs box27768_9_gram36_run32 0 0 0 5 (51813304320637) true = box27768_9_gram36_right := by decide +kernel

private def box27768_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram36_left.bind (run row27768Orientation.signs 32 0x8263638263727321823086b980b996b898b698a582a5b06471548593a983b0838673905363726072b362b062a952a352635276327532803287a1a271534185217321b49096504350925096409540632082a5b495b065b2647154705485938093a9839053b592b06263526052983275324251405153414031a32150214350925095405210))).map Grid.toRows)
private def box27768_9_gram37_run0 : Option (Grid 12) := box27768_9_gram37_run0Rows.map Grid.ofRows
private theorem box27768_9_gram37_run0_eq : (box27768_9_gram36_left.bind (run row27768Orientation.signs 32 0x8263638263727321823086b980b996b898b698a582a5b06471548593a983b0838673905363726072b362b062a952a352635276327532803287a1a271534185217321b49096504350925096409540632082a5b495b065b2647154705485938093a9839053b592b06263526052983275324251405153414031a32150214350925095405210)) = box27768_9_gram37_run0 := by decide +kernel

private def box27768_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram37_run0.bind (run row27768Orientation.signs 32 0x8263638263727321823086b980b996b898b698a582a5b06471548593a983b0838673905363726072b362b062a952a352635276327532803287a1a271534185217321b490))).map Grid.toRows)
private def box27768_9_gram37_run32 : Option (Grid 12) := box27768_9_gram37_run32Rows.map Grid.ofRows
private theorem box27768_9_gram37_run32_eq : (box27768_9_gram37_run0.bind (run row27768Orientation.signs 32 0x8263638263727321823086b980b996b898b698a582a5b06471548593a983b0838673905363726072b362b062a952a352635276327532803287a1a271534185217321b490)) = box27768_9_gram37_run32 := by decide +kernel

private def box27768_9_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram37_run32.bind (run row27768Orientation.signs 2 0x82636382))).map Grid.toRows)
private def box27768_9_gram37_run64 : Option (Grid 12) := box27768_9_gram37_run64Rows.map Grid.ofRows
private theorem box27768_9_gram37_run64_eq : (box27768_9_gram37_run32.bind (run row27768Orientation.signs 2 0x82636382)) = box27768_9_gram37_run64 := by decide +kernel

private theorem box27768_9_gram37_run : box27768_9_gram36_left.bind (run row27768Orientation.signs 66 0x8263638263727321823086b980b996b898b698a582a5b06471548593a983b0838673905363726072b362b062a952a352635276327532803287a1a271534185217321b49096504350925096409540632082a5b495b065b2647154705485938093a9839053b592b06263526052983275324251405153414031a32150214350925095405210) = box27768_9_gram37_run64 :=
  run_from_eq row27768Orientation.signs 32 34 0x8263638263727321823086b980b996b898b698a582a5b06471548593a983b0838673905363726072b362b062a952a352635276327532803287a1a271534185217321b49096504350925096409540632082a5b495b065b2647154705485938093a9839053b592b06263526052983275324251405153414031a32150214350925095405210 box27768_9_gram37_run0_eq (run_from_eq row27768Orientation.signs 32 2 0x8263638263727321823086b980b996b898b698a582a5b06471548593a983b0838673905363726072b362b062a952a352635276327532803287a1a271534185217321b490 box27768_9_gram37_run32_eq (box27768_9_gram37_run64_eq))

def box27768_9_gram37 : Tree 12 := .close 66 0x8263638263727321823086b980b996b898b698a582a5b06471548593a983b0838673905363726072b362b062a952a352635276327532803287a1a271534185217321b49096504350925096409540632082a5b495b065b2647154705485938093a9839053b592b06263526052983275324251405153414031a32150214350925095405210
private theorem box27768_9_gram37_checked : box27768_9_gram37.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram37_run (by decide +kernel)

private def box27768_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram36_right.bind (run row27768Orientation.signs 8 0x90539540b264b0838032405142314350))).map Grid.toRows)
private def box27768_9_gram38_run0 : Option (Grid 12) := box27768_9_gram38_run0Rows.map Grid.ofRows
private theorem box27768_9_gram38_run0_eq : (box27768_9_gram36_right.bind (run row27768Orientation.signs 8 0x90539540b264b0838032405142314350)) = box27768_9_gram38_run0 := by decide +kernel

private theorem box27768_9_gram38_run : box27768_9_gram36_right.bind (run row27768Orientation.signs 8 0x90539540b264b0838032405142314350) = box27768_9_gram38_run0 :=
  box27768_9_gram38_run0_eq

private def box27768_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram38_run0 0 0 0 5 (62765848447192) false).map Grid.toRows)
private def box27768_9_gram38_left : Option (Grid 12) := box27768_9_gram38_leftRows.map Grid.ofRows
private theorem box27768_9_gram38_left_eq : splitChild? row27768Orientation.signs box27768_9_gram38_run0 0 0 0 5 (62765848447192) false = box27768_9_gram38_left := by decide +kernel

private def box27768_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram38_run0 0 0 0 5 (62765848447192) true).map Grid.toRows)
private def box27768_9_gram38_right : Option (Grid 12) := box27768_9_gram38_rightRows.map Grid.ofRows
private theorem box27768_9_gram38_right_eq : splitChild? row27768Orientation.signs box27768_9_gram38_run0 0 0 0 5 (62765848447192) true = box27768_9_gram38_right := by decide +kernel

private def box27768_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram38_left.bind (run row27768Orientation.signs 32 0x92b6b286b276826596b486b4b284b7648593867382737632843287a17321b49096506350213086b9638798b6b08471548193b0838673827390536072b362b0626052b3429832763275328432803287a17321b490965063509250325091509540521086b982b9b29471547054849381938093b083827390536072b06298327532803287a1827142317321b490965043509250915095402130b2647154705481939053b492b06263526052983275324051423173214350925032509150954053105210))).map Grid.toRows)
private def box27768_9_gram39_run0 : Option (Grid 12) := box27768_9_gram39_run0Rows.map Grid.ofRows
private theorem box27768_9_gram39_run0_eq : (box27768_9_gram38_left.bind (run row27768Orientation.signs 32 0x92b6b286b276826596b486b4b284b7648593867382737632843287a17321b49096506350213086b9638798b6b08471548193b0838673827390536072b362b0626052b3429832763275328432803287a17321b490965063509250325091509540521086b982b9b29471547054849381938093b083827390536072b06298327532803287a1827142317321b490965043509250915095402130b2647154705481939053b492b06263526052983275324051423173214350925032509150954053105210)) = box27768_9_gram39_run0 := by decide +kernel

private def box27768_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram39_run0.bind (run row27768Orientation.signs 32 0x92b6b286b276826596b486b4b284b7648593867382737632843287a17321b49096506350213086b9638798b6b08471548193b0838673827390536072b362b0626052b3429832763275328432803287a17321b490965063509250325091509540521086b982b9b29471547054849381938093b083827390536072b062983275328032))).map Grid.toRows)
private def box27768_9_gram39_run32 : Option (Grid 12) := box27768_9_gram39_run32Rows.map Grid.ofRows
private theorem box27768_9_gram39_run32_eq : (box27768_9_gram39_run0.bind (run row27768Orientation.signs 32 0x92b6b286b276826596b486b4b284b7648593867382737632843287a17321b49096506350213086b9638798b6b08471548193b0838673827390536072b362b0626052b3429832763275328432803287a17321b490965063509250325091509540521086b982b9b29471547054849381938093b083827390536072b062983275328032)) = box27768_9_gram39_run32 := by decide +kernel

private def box27768_9_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram39_run32.bind (run row27768Orientation.signs 32 0x92b6b286b276826596b486b4b284b7648593867382737632843287a17321b49096506350213086b9638798b6b08471548193b0838673827390536072b362b0626052))).map Grid.toRows)
private def box27768_9_gram39_run64 : Option (Grid 12) := box27768_9_gram39_run64Rows.map Grid.ofRows
private theorem box27768_9_gram39_run64_eq : (box27768_9_gram39_run32.bind (run row27768Orientation.signs 32 0x92b6b286b276826596b486b4b284b7648593867382737632843287a17321b49096506350213086b9638798b6b08471548193b0838673827390536072b362b0626052)) = box27768_9_gram39_run64 := by decide +kernel

private def box27768_9_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram39_run64.bind (run row27768Orientation.signs 1 0x92b6))).map Grid.toRows)
private def box27768_9_gram39_run96 : Option (Grid 12) := box27768_9_gram39_run96Rows.map Grid.ofRows
private theorem box27768_9_gram39_run96_eq : (box27768_9_gram39_run64.bind (run row27768Orientation.signs 1 0x92b6)) = box27768_9_gram39_run96 := by decide +kernel

private theorem box27768_9_gram39_run : box27768_9_gram38_left.bind (run row27768Orientation.signs 97 0x92b6b286b276826596b486b4b284b7648593867382737632843287a17321b49096506350213086b9638798b6b08471548193b0838673827390536072b362b0626052b3429832763275328432803287a17321b490965063509250325091509540521086b982b9b29471547054849381938093b083827390536072b06298327532803287a1827142317321b490965043509250915095402130b2647154705481939053b492b06263526052983275324051423173214350925032509150954053105210) = box27768_9_gram39_run96 :=
  run_from_eq row27768Orientation.signs 32 65 0x92b6b286b276826596b486b4b284b7648593867382737632843287a17321b49096506350213086b9638798b6b08471548193b0838673827390536072b362b0626052b3429832763275328432803287a17321b490965063509250325091509540521086b982b9b29471547054849381938093b083827390536072b06298327532803287a1827142317321b490965043509250915095402130b2647154705481939053b492b06263526052983275324051423173214350925032509150954053105210 box27768_9_gram39_run0_eq (run_from_eq row27768Orientation.signs 32 33 0x92b6b286b276826596b486b4b284b7648593867382737632843287a17321b49096506350213086b9638798b6b08471548193b0838673827390536072b362b0626052b3429832763275328432803287a17321b490965063509250325091509540521086b982b9b29471547054849381938093b083827390536072b062983275328032 box27768_9_gram39_run32_eq (run_from_eq row27768Orientation.signs 32 1 0x92b6b286b276826596b486b4b284b7648593867382737632843287a17321b49096506350213086b9638798b6b08471548193b0838673827390536072b362b0626052 box27768_9_gram39_run64_eq (box27768_9_gram39_run96_eq)))

def box27768_9_gram39 : Tree 12 := .close 97 0x92b6b286b276826596b486b4b284b7648593867382737632843287a17321b49096506350213086b9638798b6b08471548193b0838673827390536072b362b0626052b3429832763275328432803287a17321b490965063509250325091509540521086b982b9b29471547054849381938093b083827390536072b06298327532803287a1827142317321b490965043509250915095402130b2647154705481939053b492b06263526052983275324051423173214350925032509150954053105210
private theorem box27768_9_gram39_checked : box27768_9_gram39.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram39_run (by decide +kernel)

private def box27768_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram38_right.bind (run row27768Orientation.signs 30 0x82b998b6b29696b4b2948673827392539832763287a182717321b49096509540715481939053b0626352605298327532425140519250915053105210))).map Grid.toRows)
private def box27768_9_gram40_run0 : Option (Grid 12) := box27768_9_gram40_run0Rows.map Grid.ofRows
private theorem box27768_9_gram40_run0_eq : (box27768_9_gram38_right.bind (run row27768Orientation.signs 30 0x82b998b6b29696b4b2948673827392539832763287a182717321b49096509540715481939053b0626352605298327532425140519250915053105210)) = box27768_9_gram40_run0 := by decide +kernel

private theorem box27768_9_gram40_run : box27768_9_gram38_right.bind (run row27768Orientation.signs 30 0x82b998b6b29696b4b2948673827392539832763287a182717321b49096509540715481939053b0626352605298327532425140519250915053105210) = box27768_9_gram40_run0 :=
  box27768_9_gram40_run0_eq

def box27768_9_gram40 : Tree 12 := .close 30 0x82b998b6b29696b4b2948673827392539832763287a182717321b49096509540715481939053b0626352605298327532425140519250915053105210
private theorem box27768_9_gram40_checked : box27768_9_gram40.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram40_run (by decide +kernel)

def box27768_9_gram38 : Tree 12 := .split 8 0x90539540b264b0838032405142314350 0 5 (62765848447192) box27768_9_gram39 box27768_9_gram40
private theorem box27768_9_gram38_checked : box27768_9_gram38.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram38_run box27768_9_gram38_left_eq box27768_9_gram38_right_eq box27768_9_gram39_checked box27768_9_gram40_checked

def box27768_9_gram36 : Tree 12 := .split 35 0xa2717321b264715482739053753287a1732163219540a28771548273905363727532732195407394974242314031435092534031435095409053615243514251532195405210 0 5 (51813304320637) box27768_9_gram37 box27768_9_gram38
private theorem box27768_9_gram36_checked : box27768_9_gram36.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram36_run box27768_9_gram36_left_eq box27768_9_gram36_right_eq box27768_9_gram37_checked box27768_9_gram38_checked

private def box27768_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram35_right.bind (run row27768Orientation.signs 13 0x63727321732070949753753273a1a321a271a251405153215210))).map Grid.toRows)
private def box27768_9_gram41_run0 : Option (Grid 12) := box27768_9_gram41_run0Rows.map Grid.ofRows
private theorem box27768_9_gram41_run0_eq : (box27768_9_gram35_right.bind (run row27768Orientation.signs 13 0x63727321732070949753753273a1a321a271a251405153215210)) = box27768_9_gram41_run0 := by decide +kernel

private theorem box27768_9_gram41_run : box27768_9_gram35_right.bind (run row27768Orientation.signs 13 0x63727321732070949753753273a1a321a271a251405153215210) = box27768_9_gram41_run0 :=
  box27768_9_gram41_run0_eq

private def box27768_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram41_run0 0 0 0 5 (95623480826857) false).map Grid.toRows)
private def box27768_9_gram41_left : Option (Grid 12) := box27768_9_gram41_leftRows.map Grid.ofRows
private theorem box27768_9_gram41_left_eq : splitChild? row27768Orientation.signs box27768_9_gram41_run0 0 0 0 5 (95623480826857) false = box27768_9_gram41_left := by decide +kernel

private def box27768_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram41_run0 0 0 0 5 (95623480826857) true).map Grid.toRows)
private def box27768_9_gram41_right : Option (Grid 12) := box27768_9_gram41_rightRows.map Grid.ofRows
private theorem box27768_9_gram41_right_eq : splitChild? row27768Orientation.signs box27768_9_gram41_run0 0 0 0 5 (95623480826857) true = box27768_9_gram41_right := by decide +kernel

private def box27768_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram41_left.bind (run row27768Orientation.signs 32 0xb08382739053803287a18271732195407194827397539053753287a17321915096409540915471549053753273219540b264715490536052604275324051423153214350954053105210))).map Grid.toRows)
private def box27768_9_gram42_run0 : Option (Grid 12) := box27768_9_gram42_run0Rows.map Grid.ofRows
private theorem box27768_9_gram42_run0_eq : (box27768_9_gram41_left.bind (run row27768Orientation.signs 32 0xb08382739053803287a18271732195407194827397539053753287a17321915096409540915471549053753273219540b264715490536052604275324051423153214350954053105210)) = box27768_9_gram42_run0 := by decide +kernel

private def box27768_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram42_run0.bind (run row27768Orientation.signs 5 0xb08382739053803287a1))).map Grid.toRows)
private def box27768_9_gram42_run32 : Option (Grid 12) := box27768_9_gram42_run32Rows.map Grid.ofRows
private theorem box27768_9_gram42_run32_eq : (box27768_9_gram42_run0.bind (run row27768Orientation.signs 5 0xb08382739053803287a1)) = box27768_9_gram42_run32 := by decide +kernel

private theorem box27768_9_gram42_run : box27768_9_gram41_left.bind (run row27768Orientation.signs 37 0xb08382739053803287a18271732195407194827397539053753287a17321915096409540915471549053753273219540b264715490536052604275324051423153214350954053105210) = box27768_9_gram42_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0xb08382739053803287a18271732195407194827397539053753287a17321915096409540915471549053753273219540b264715490536052604275324051423153214350954053105210 box27768_9_gram42_run0_eq (box27768_9_gram42_run32_eq)

private def box27768_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram42_run32 0 0 0 5 (84670936700302) false).map Grid.toRows)
private def box27768_9_gram42_left : Option (Grid 12) := box27768_9_gram42_leftRows.map Grid.ofRows
private theorem box27768_9_gram42_left_eq : splitChild? row27768Orientation.signs box27768_9_gram42_run32 0 0 0 5 (84670936700302) false = box27768_9_gram42_left := by decide +kernel

private def box27768_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram42_run32 0 0 0 5 (84670936700302) true).map Grid.toRows)
private def box27768_9_gram42_right : Option (Grid 12) := box27768_9_gram42_rightRows.map Grid.ofRows
private theorem box27768_9_gram42_right_eq : splitChild? row27768Orientation.signs box27768_9_gram42_run32 0 0 0 5 (84670936700302) true = box27768_9_gram42_right := by decide +kernel

private def box27768_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram42_left.bind (run row27768Orientation.signs 32 0xb29898b682b6b29696b4b2838673827392537642b342983287a182717321b4909650645063504350954086b998b6b496b296b2647154867392539053b062635260527642604298327532405142319650645043509250954053105210))).map Grid.toRows)
private def box27768_9_gram43_run0 : Option (Grid 12) := box27768_9_gram43_run0Rows.map Grid.ofRows
private theorem box27768_9_gram43_run0_eq : (box27768_9_gram42_left.bind (run row27768Orientation.signs 32 0xb29898b682b6b29696b4b2838673827392537642b342983287a182717321b4909650645063504350954086b998b6b496b296b2647154867392539053b062635260527642604298327532405142319650645043509250954053105210)) = box27768_9_gram43_run0 := by decide +kernel

private def box27768_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram43_run0.bind (run row27768Orientation.signs 14 0xb29898b682b6b29696b4b2838673827392537642b342983287a18271))).map Grid.toRows)
private def box27768_9_gram43_run32 : Option (Grid 12) := box27768_9_gram43_run32Rows.map Grid.ofRows
private theorem box27768_9_gram43_run32_eq : (box27768_9_gram43_run0.bind (run row27768Orientation.signs 14 0xb29898b682b6b29696b4b2838673827392537642b342983287a18271)) = box27768_9_gram43_run32 := by decide +kernel

private theorem box27768_9_gram43_run : box27768_9_gram42_left.bind (run row27768Orientation.signs 46 0xb29898b682b6b29696b4b2838673827392537642b342983287a182717321b4909650645063504350954086b998b6b496b296b2647154867392539053b062635260527642604298327532405142319650645043509250954053105210) = box27768_9_gram43_run32 :=
  run_from_eq row27768Orientation.signs 32 14 0xb29898b682b6b29696b4b2838673827392537642b342983287a182717321b4909650645063504350954086b998b6b496b296b2647154867392539053b062635260527642604298327532405142319650645043509250954053105210 box27768_9_gram43_run0_eq (box27768_9_gram43_run32_eq)

def box27768_9_gram43 : Tree 12 := .close 46 0xb29898b682b6b29696b4b2838673827392537642b342983287a182717321b4909650645063504350954086b998b6b496b296b2647154867392539053b062635260527642604298327532405142319650645043509250954053105210
private theorem box27768_9_gram43_checked : box27768_9_gram43.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram43_run (by decide +kernel)

private def box27768_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram42_right.bind (run row27768Orientation.signs 32 0xb29898b682b6b29696b482739253b243b342983287a1867182717321b49096506450435061509540b49671949154975392539053b062605276426042753242514051423196504350915053105210))).map Grid.toRows)
private def box27768_9_gram44_run0 : Option (Grid 12) := box27768_9_gram44_run0Rows.map Grid.ofRows
private theorem box27768_9_gram44_run0_eq : (box27768_9_gram42_right.bind (run row27768Orientation.signs 32 0xb29898b682b6b29696b482739253b243b342983287a1867182717321b49096506450435061509540b49671949154975392539053b062605276426042753242514051423196504350915053105210)) = box27768_9_gram44_run0 := by decide +kernel

private def box27768_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram44_run0.bind (run row27768Orientation.signs 7 0xb29898b682b6b29696b482739253))).map Grid.toRows)
private def box27768_9_gram44_run32 : Option (Grid 12) := box27768_9_gram44_run32Rows.map Grid.ofRows
private theorem box27768_9_gram44_run32_eq : (box27768_9_gram44_run0.bind (run row27768Orientation.signs 7 0xb29898b682b6b29696b482739253)) = box27768_9_gram44_run32 := by decide +kernel

private theorem box27768_9_gram44_run : box27768_9_gram42_right.bind (run row27768Orientation.signs 39 0xb29898b682b6b29696b482739253b243b342983287a1867182717321b49096506450435061509540b49671949154975392539053b062605276426042753242514051423196504350915053105210) = box27768_9_gram44_run32 :=
  run_from_eq row27768Orientation.signs 32 7 0xb29898b682b6b29696b482739253b243b342983287a1867182717321b49096506450435061509540b49671949154975392539053b062605276426042753242514051423196504350915053105210 box27768_9_gram44_run0_eq (box27768_9_gram44_run32_eq)

def box27768_9_gram44 : Tree 12 := .close 39 0xb29898b682b6b29696b482739253b243b342983287a1867182717321b49096506450435061509540b49671949154975392539053b062605276426042753242514051423196504350915053105210
private theorem box27768_9_gram44_checked : box27768_9_gram44.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram44_run (by decide +kernel)

def box27768_9_gram42 : Tree 12 := .split 37 0xb08382739053803287a18271732195407194827397539053753287a17321915096409540915471549053753273219540b264715490536052604275324051423153214350954053105210 0 5 (84670936700302) box27768_9_gram43 box27768_9_gram44
private theorem box27768_9_gram42_checked : box27768_9_gram42.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram42_run box27768_9_gram42_left_eq box27768_9_gram42_right_eq box27768_9_gram43_checked box27768_9_gram44_checked

private def box27768_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram41_right.bind (run row27768Orientation.signs 15 0x827375a17321715487a175a1715490536052764275324251405153105210))).map Grid.toRows)
private def box27768_9_gram45_run0 : Option (Grid 12) := box27768_9_gram45_run0Rows.map Grid.ofRows
private theorem box27768_9_gram45_run0_eq : (box27768_9_gram41_right.bind (run row27768Orientation.signs 15 0x827375a17321715487a175a1715490536052764275324251405153105210)) = box27768_9_gram45_run0 := by decide +kernel

private theorem box27768_9_gram45_run : box27768_9_gram41_right.bind (run row27768Orientation.signs 15 0x827375a17321715487a175a1715490536052764275324251405153105210) = box27768_9_gram45_run0 :=
  box27768_9_gram45_run0_eq

private def box27768_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram45_run0 0 0 0 5 (106576024953412) false).map Grid.toRows)
private def box27768_9_gram45_left : Option (Grid 12) := box27768_9_gram45_leftRows.map Grid.ofRows
private theorem box27768_9_gram45_left_eq : splitChild? row27768Orientation.signs box27768_9_gram45_run0 0 0 0 5 (106576024953412) false = box27768_9_gram45_left := by decide +kernel

private def box27768_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram45_run0 0 0 0 5 (106576024953412) true).map Grid.toRows)
private def box27768_9_gram45_right : Option (Grid 12) := box27768_9_gram45_rightRows.map Grid.ofRows
private theorem box27768_9_gram45_right_eq : splitChild? row27768Orientation.signs box27768_9_gram45_run0 0 0 0 5 (106576024953412) true = box27768_9_gram45_right := by decide +kernel

private def box27768_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram45_left.bind (run row27768Orientation.signs 24 0x536263b9b39898b698328671965061509640954071549253905360527642604275324051423164504350954053105210))).map Grid.toRows)
private def box27768_9_gram46_run0 : Option (Grid 12) := box27768_9_gram46_run0Rows.map Grid.ofRows
private theorem box27768_9_gram46_run0_eq : (box27768_9_gram45_left.bind (run row27768Orientation.signs 24 0x536263b9b39898b698328671965061509640954071549253905360527642604275324051423164504350954053105210)) = box27768_9_gram46_run0 := by decide +kernel

private theorem box27768_9_gram46_run : box27768_9_gram45_left.bind (run row27768Orientation.signs 24 0x536263b9b39898b698328671965061509640954071549253905360527642604275324051423164504350954053105210) = box27768_9_gram46_run0 :=
  box27768_9_gram46_run0_eq

def box27768_9_gram46 : Tree 12 := .close 24 0x536263b9b39898b698328671965061509640954071549253905360527642604275324051423164504350954053105210
private theorem box27768_9_gram46_checked : box27768_9_gram46.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram46_run (by decide +kernel)

private def box27768_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram45_right.bind (run row27768Orientation.signs 27 0x1053536263b996b8b39898b6983282a18671a2517621965096409540a175715492539053615260526042753242514051954053105210))).map Grid.toRows)
private def box27768_9_gram47_run0 : Option (Grid 12) := box27768_9_gram47_run0Rows.map Grid.ofRows
private theorem box27768_9_gram47_run0_eq : (box27768_9_gram45_right.bind (run row27768Orientation.signs 27 0x1053536263b996b8b39898b6983282a18671a2517621965096409540a175715492539053615260526042753242514051954053105210)) = box27768_9_gram47_run0 := by decide +kernel

private theorem box27768_9_gram47_run : box27768_9_gram45_right.bind (run row27768Orientation.signs 27 0x1053536263b996b8b39898b6983282a18671a2517621965096409540a175715492539053615260526042753242514051954053105210) = box27768_9_gram47_run0 :=
  box27768_9_gram47_run0_eq

def box27768_9_gram47 : Tree 12 := .close 27 0x1053536263b996b8b39898b6983282a18671a2517621965096409540a175715492539053615260526042753242514051954053105210
private theorem box27768_9_gram47_checked : box27768_9_gram47.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram47_run (by decide +kernel)

def box27768_9_gram45 : Tree 12 := .split 15 0x827375a17321715487a175a1715490536052764275324251405153105210 0 5 (106576024953412) box27768_9_gram46 box27768_9_gram47
private theorem box27768_9_gram45_checked : box27768_9_gram45.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram45_run box27768_9_gram45_left_eq box27768_9_gram45_right_eq box27768_9_gram46_checked box27768_9_gram47_checked

def box27768_9_gram41 : Tree 12 := .split 13 0x63727321732070949753753273a1a321a271a251405153215210 0 5 (95623480826857) box27768_9_gram42 box27768_9_gram45
private theorem box27768_9_gram41_checked : box27768_9_gram41.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram41_run box27768_9_gram41_left_eq box27768_9_gram41_right_eq box27768_9_gram42_checked box27768_9_gram45_checked

def box27768_9_gram35 : Tree 12 := .split 9 0x213032107321213032102130321021303210 0 5 (73718392573747) box27768_9_gram36 box27768_9_gram41
theorem box27768_9_gram35_checked : box27768_9_gram35.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram35_run box27768_9_gram35_left_eq box27768_9_gram35_right_eq box27768_9_gram36_checked box27768_9_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

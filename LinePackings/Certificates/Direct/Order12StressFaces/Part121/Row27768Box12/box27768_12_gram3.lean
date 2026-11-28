module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.Bounds

/-! # Gram checks for row 27768 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram2_left.bind (run row27768Orientation.signs 18 0x905340315021435021509540732070549053403143517521532150214350325021505210))).map Grid.toRows)
private def box27768_12_gram3_run0 : Option (Grid 12) := box27768_12_gram3_run0Rows.map Grid.ofRows
private theorem box27768_12_gram3_run0_eq : (box27768_12_gram2_left.bind (run row27768Orientation.signs 18 0x905340315021435021509540732070549053403143517521532150214350325021505210)) = box27768_12_gram3_run0 := by decide +kernel

private theorem box27768_12_gram3_run : box27768_12_gram2_left.bind (run row27768Orientation.signs 18 0x905340315021435021509540732070549053403143517521532150214350325021505210) = box27768_12_gram3_run0 :=
  box27768_12_gram3_run0_eq

private def box27768_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram3_run0 0 0 0 5 (56559974196515) false).map Grid.toRows)
private def box27768_12_gram3_left : Option (Grid 12) := box27768_12_gram3_leftRows.map Grid.ofRows
private theorem box27768_12_gram3_left_eq : splitChild? row27768Orientation.signs box27768_12_gram3_run0 0 0 0 5 (56559974196515) false = box27768_12_gram3_left := by decide +kernel

private def box27768_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram3_run0 0 0 0 5 (56559974196515) true).map Grid.toRows)
private def box27768_12_gram3_right : Option (Grid 12) := box27768_12_gram3_rightRows.map Grid.ofRows
private theorem box27768_12_gram3_right_eq : splitChild? row27768Orientation.signs box27768_12_gram3_run0 0 0 0 5 (56559974196515) true = box27768_12_gram3_right := by decide +kernel

private def box27768_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram3_left.bind (run row27768Orientation.signs 32 0xb783b792b3626352974287a1425173216321532192504250325021509540b296a175b264715461549653925390536472637264526352734275324351425140517321532150213250215095405210))).map Grid.toRows)
private def box27768_12_gram4_run0 : Option (Grid 12) := box27768_12_gram4_run0Rows.map Grid.ofRows
private theorem box27768_12_gram4_run0_eq : (box27768_12_gram3_left.bind (run row27768Orientation.signs 32 0xb783b792b3626352974287a1425173216321532192504250325021509540b296a175b264715461549653925390536472637264526352734275324351425140517321532150213250215095405210)) = box27768_12_gram4_run0 := by decide +kernel

private def box27768_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram4_run0.bind (run row27768Orientation.signs 7 0xb783b792b3626352974287a14251))).map Grid.toRows)
private def box27768_12_gram4_run32 : Option (Grid 12) := box27768_12_gram4_run32Rows.map Grid.ofRows
private theorem box27768_12_gram4_run32_eq : (box27768_12_gram4_run0.bind (run row27768Orientation.signs 7 0xb783b792b3626352974287a14251)) = box27768_12_gram4_run32 := by decide +kernel

private theorem box27768_12_gram4_run : box27768_12_gram3_left.bind (run row27768Orientation.signs 39 0xb783b792b3626352974287a1425173216321532192504250325021509540b296a175b264715461549653925390536472637264526352734275324351425140517321532150213250215095405210) = box27768_12_gram4_run32 :=
  run_from_eq row27768Orientation.signs 32 7 0xb783b792b3626352974287a1425173216321532192504250325021509540b296a175b264715461549653925390536472637264526352734275324351425140517321532150213250215095405210 box27768_12_gram4_run0_eq (box27768_12_gram4_run32_eq)

def box27768_12_gram4 : Tree 12 := .close 39 0xb783b792b3626352974287a1425173216321532192504250325021509540b296a175b264715461549653925390536472637264526352734275324351425140517321532150213250215095405210
private theorem box27768_12_gram4_checked : box27768_12_gram4.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box27768_12_gram4_run (by decide +kernel)

private def box27768_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram3_right.bind (run row27768Orientation.signs 28 0x715482736372753287a173217154b4927532732195407320b2647054a953a253925390536352605276427532405142317521325021509540))).map Grid.toRows)
private def box27768_12_gram5_run0 : Option (Grid 12) := box27768_12_gram5_run0Rows.map Grid.ofRows
private theorem box27768_12_gram5_run0_eq : (box27768_12_gram3_right.bind (run row27768Orientation.signs 28 0x715482736372753287a173217154b4927532732195407320b2647054a953a253925390536352605276427532405142317521325021509540)) = box27768_12_gram5_run0 := by decide +kernel

private theorem box27768_12_gram5_run : box27768_12_gram3_right.bind (run row27768Orientation.signs 28 0x715482736372753287a173217154b4927532732195407320b2647054a953a253925390536352605276427532405142317521325021509540) = box27768_12_gram5_run0 :=
  box27768_12_gram5_run0_eq

private def box27768_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram5_run0 0 0 1 2 (75651424463176) false).map Grid.toRows)
private def box27768_12_gram5_left : Option (Grid 12) := box27768_12_gram5_leftRows.map Grid.ofRows
private theorem box27768_12_gram5_left_eq : splitChild? row27768Orientation.signs box27768_12_gram5_run0 0 0 1 2 (75651424463176) false = box27768_12_gram5_left := by decide +kernel

private def box27768_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram5_run0 0 0 1 2 (75651424463176) true).map Grid.toRows)
private def box27768_12_gram5_right : Option (Grid 12) := box27768_12_gram5_rightRows.map Grid.ofRows
private theorem box27768_12_gram5_right_eq : splitChild? row27768Orientation.signs box27768_12_gram5_run0 0 0 1 2 (75651424463176) true = box27768_12_gram5_right := by decide +kernel

private def box27768_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram5_left.bind (run row27768Orientation.signs 28 0x92b8b29898b682b698a582a5b28582a3b5938593a9838673965392536372b362a952a352635298327632a27182718521a321732153215210))).map Grid.toRows)
private def box27768_12_gram6_run0 : Option (Grid 12) := box27768_12_gram6_run0Rows.map Grid.ofRows
private theorem box27768_12_gram6_run0_eq : (box27768_12_gram5_left.bind (run row27768Orientation.signs 28 0x92b8b29898b682b698a582a5b28582a3b5938593a9838673965392536372b362a952a352635298327632a27182718521a321732153215210)) = box27768_12_gram6_run0 := by decide +kernel

private theorem box27768_12_gram6_run : box27768_12_gram5_left.bind (run row27768Orientation.signs 28 0x92b8b29898b682b698a582a5b28582a3b5938593a9838673965392536372b362a952a352635298327632a27182718521a321732153215210) = box27768_12_gram6_run0 :=
  box27768_12_gram6_run0_eq

def box27768_12_gram6 : Tree 12 := .close 28 0x92b8b29898b682b698a582a5b28582a3b5938593a9838673965392536372b362a952a352635298327632a27182718521a321732153215210
private theorem box27768_12_gram6_checked : box27768_12_gram6.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27768_12_gram6_run (by decide +kernel)

private def box27768_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram5_right.bind (run row27768Orientation.signs 32 0xb285b59385938193b0838273b362b0629832803287a1b59082b9b285b59385938193b0838273b362b062983287a182b9b285b593859381938273983287a1b5908193b0838273b362b0629832803287a182b98193827363726072983287a1a2717321954071547054819380938273925390539832753287a173219540913071548273925391539053753273215321))).map Grid.toRows)
private def box27768_12_gram7_run0 : Option (Grid 12) := box27768_12_gram7_run0Rows.map Grid.ofRows
private theorem box27768_12_gram7_run0_eq : (box27768_12_gram5_right.bind (run row27768Orientation.signs 32 0xb285b59385938193b0838273b362b0629832803287a1b59082b9b285b59385938193b0838273b362b062983287a182b9b285b593859381938273983287a1b5908193b0838273b362b0629832803287a182b98193827363726072983287a1a2717321954071547054819380938273925390539832753287a173219540913071548273925391539053753273215321)) = box27768_12_gram7_run0 := by decide +kernel

private def box27768_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram7_run0.bind (run row27768Orientation.signs 32 0xb285b59385938193b0838273b362b0629832803287a1b59082b9b285b59385938193b0838273b362b062983287a182b9b285b593859381938273983287a1b5908193b0838273b362b06298328032))).map Grid.toRows)
private def box27768_12_gram7_run32 : Option (Grid 12) := box27768_12_gram7_run32Rows.map Grid.ofRows
private theorem box27768_12_gram7_run32_eq : (box27768_12_gram7_run0.bind (run row27768Orientation.signs 32 0xb285b59385938193b0838273b362b0629832803287a1b59082b9b285b59385938193b0838273b362b062983287a182b9b285b593859381938273983287a1b5908193b0838273b362b06298328032)) = box27768_12_gram7_run32 := by decide +kernel

private def box27768_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram7_run32.bind (run row27768Orientation.signs 7 0xb285b59385938193b0838273b362))).map Grid.toRows)
private def box27768_12_gram7_run64 : Option (Grid 12) := box27768_12_gram7_run64Rows.map Grid.ofRows
private theorem box27768_12_gram7_run64_eq : (box27768_12_gram7_run32.bind (run row27768Orientation.signs 7 0xb285b59385938193b0838273b362)) = box27768_12_gram7_run64 := by decide +kernel

private theorem box27768_12_gram7_run : box27768_12_gram5_right.bind (run row27768Orientation.signs 71 0xb285b59385938193b0838273b362b0629832803287a1b59082b9b285b59385938193b0838273b362b062983287a182b9b285b593859381938273983287a1b5908193b0838273b362b0629832803287a182b98193827363726072983287a1a2717321954071547054819380938273925390539832753287a173219540913071548273925391539053753273215321) = box27768_12_gram7_run64 :=
  run_from_eq row27768Orientation.signs 32 39 0xb285b59385938193b0838273b362b0629832803287a1b59082b9b285b59385938193b0838273b362b062983287a182b9b285b593859381938273983287a1b5908193b0838273b362b0629832803287a182b98193827363726072983287a1a2717321954071547054819380938273925390539832753287a173219540913071548273925391539053753273215321 box27768_12_gram7_run0_eq (run_from_eq row27768Orientation.signs 32 7 0xb285b59385938193b0838273b362b0629832803287a1b59082b9b285b59385938193b0838273b362b062983287a182b9b285b593859381938273983287a1b5908193b0838273b362b06298328032 box27768_12_gram7_run32_eq (box27768_12_gram7_run64_eq))

private def box27768_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram7_run64 0 0 0 5 (65848537404000) false).map Grid.toRows)
private def box27768_12_gram7_left : Option (Grid 12) := box27768_12_gram7_leftRows.map Grid.ofRows
private theorem box27768_12_gram7_left_eq : splitChild? row27768Orientation.signs box27768_12_gram7_run64 0 0 0 5 (65848537404000) false = box27768_12_gram7_left := by decide +kernel

private def box27768_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram7_run64 0 0 0 5 (65848537404000) true).map Grid.toRows)
private def box27768_12_gram7_right : Option (Grid 12) := box27768_12_gram7_rightRows.map Grid.ofRows
private theorem box27768_12_gram7_right_eq : splitChild? row27768Orientation.signs box27768_12_gram7_run64 0 0 0 5 (65848537404000) true = box27768_12_gram7_right := by decide +kernel

private def box27768_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram7_left.bind (run row27768Orientation.signs 32 0x86b484938673647263727632843287a142317321b490435086b982a5b084b0647154859384939053647263726352a15260529832753284328032405142317321b490965043509250325095405210))).map Grid.toRows)
private def box27768_12_gram8_run0 : Option (Grid 12) := box27768_12_gram8_run0Rows.map Grid.ofRows
private theorem box27768_12_gram8_run0_eq : (box27768_12_gram7_left.bind (run row27768Orientation.signs 32 0x86b484938673647263727632843287a142317321b490435086b982a5b084b0647154859384939053647263726352a15260529832753284328032405142317321b490965043509250325095405210)) = box27768_12_gram8_run0 := by decide +kernel

private def box27768_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram8_run0.bind (run row27768Orientation.signs 7 0x86b4849386736472637276328432))).map Grid.toRows)
private def box27768_12_gram8_run32 : Option (Grid 12) := box27768_12_gram8_run32Rows.map Grid.ofRows
private theorem box27768_12_gram8_run32_eq : (box27768_12_gram8_run0.bind (run row27768Orientation.signs 7 0x86b4849386736472637276328432)) = box27768_12_gram8_run32 := by decide +kernel

private theorem box27768_12_gram8_run : box27768_12_gram7_left.bind (run row27768Orientation.signs 39 0x86b484938673647263727632843287a142317321b490435086b982a5b084b0647154859384939053647263726352a15260529832753284328032405142317321b490965043509250325095405210) = box27768_12_gram8_run32 :=
  run_from_eq row27768Orientation.signs 32 7 0x86b484938673647263727632843287a142317321b490435086b982a5b084b0647154859384939053647263726352a15260529832753284328032405142317321b490965043509250325095405210 box27768_12_gram8_run0_eq (box27768_12_gram8_run32_eq)

def box27768_12_gram8 : Tree 12 := .close 39 0x86b484938673647263727632843287a142317321b490435086b982a5b084b0647154859384939053647263726352a15260529832753284328032405142317321b490965043509250325095405210
private theorem box27768_12_gram8_checked : box27768_12_gram8.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27768_12_gram8_run (by decide +kernel)

private def box27768_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram7_right.bind (run row27768Orientation.signs 32 0xb87686b4b764b7838673b3627632843287a1b28182717321b490b19063506387b084b06471548493b1938193905360729832763275328432803287a1827142317321b490435092509150954086b982b996b4715470548193b083925390536372b362b0626352605298327532803287a140517321b490965092503250915095405310))).map Grid.toRows)
private def box27768_12_gram9_run0 : Option (Grid 12) := box27768_12_gram9_run0Rows.map Grid.ofRows
private theorem box27768_12_gram9_run0_eq : (box27768_12_gram7_right.bind (run row27768Orientation.signs 32 0xb87686b4b764b7838673b3627632843287a1b28182717321b490b19063506387b084b06471548493b1938193905360729832763275328432803287a1827142317321b490435092509150954086b982b996b4715470548193b083925390536372b362b0626352605298327532803287a140517321b490965092503250915095405310)) = box27768_12_gram9_run0 := by decide +kernel

private def box27768_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram9_run0.bind (run row27768Orientation.signs 32 0xb87686b4b764b7838673b3627632843287a1b28182717321b490b19063506387b084b06471548493b1938193905360729832763275328432803287a1827142317321))).map Grid.toRows)
private def box27768_12_gram9_run32 : Option (Grid 12) := box27768_12_gram9_run32Rows.map Grid.ofRows
private theorem box27768_12_gram9_run32_eq : (box27768_12_gram9_run0.bind (run row27768Orientation.signs 32 0xb87686b4b764b7838673b3627632843287a1b28182717321b490b19063506387b084b06471548493b1938193905360729832763275328432803287a1827142317321)) = box27768_12_gram9_run32 := by decide +kernel

private def box27768_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram9_run32.bind (run row27768Orientation.signs 1 0xb876))).map Grid.toRows)
private def box27768_12_gram9_run64 : Option (Grid 12) := box27768_12_gram9_run64Rows.map Grid.ofRows
private theorem box27768_12_gram9_run64_eq : (box27768_12_gram9_run32.bind (run row27768Orientation.signs 1 0xb876)) = box27768_12_gram9_run64 := by decide +kernel

private theorem box27768_12_gram9_run : box27768_12_gram7_right.bind (run row27768Orientation.signs 65 0xb87686b4b764b7838673b3627632843287a1b28182717321b490b19063506387b084b06471548493b1938193905360729832763275328432803287a1827142317321b490435092509150954086b982b996b4715470548193b083925390536372b362b0626352605298327532803287a140517321b490965092503250915095405310) = box27768_12_gram9_run64 :=
  run_from_eq row27768Orientation.signs 32 33 0xb87686b4b764b7838673b3627632843287a1b28182717321b490b19063506387b084b06471548493b1938193905360729832763275328432803287a1827142317321b490435092509150954086b982b996b4715470548193b083925390536372b362b0626352605298327532803287a140517321b490965092503250915095405310 box27768_12_gram9_run0_eq (run_from_eq row27768Orientation.signs 32 1 0xb87686b4b764b7838673b3627632843287a1b28182717321b490b19063506387b084b06471548493b1938193905360729832763275328432803287a1827142317321 box27768_12_gram9_run32_eq (box27768_12_gram9_run64_eq))

def box27768_12_gram9 : Tree 12 := .close 65 0xb87686b4b764b7838673b3627632843287a1b28182717321b490b19063506387b084b06471548493b1938193905360729832763275328432803287a1827142317321b490435092509150954086b982b996b4715470548193b083925390536372b362b0626352605298327532803287a140517321b490965092503250915095405310
private theorem box27768_12_gram9_checked : box27768_12_gram9.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27768_12_gram9_run (by decide +kernel)

def box27768_12_gram7 : Tree 12 := .split 71 0xb285b59385938193b0838273b362b0629832803287a1b59082b9b285b59385938193b0838273b362b062983287a182b9b285b593859381938273983287a1b5908193b0838273b362b0629832803287a182b98193827363726072983287a1a2717321954071547054819380938273925390539832753287a173219540913071548273925391539053753273215321 0 5 (65848537404000) box27768_12_gram8 box27768_12_gram9
private theorem box27768_12_gram7_checked : box27768_12_gram7.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27768_12_gram7_run box27768_12_gram7_left_eq box27768_12_gram7_right_eq box27768_12_gram8_checked box27768_12_gram9_checked

def box27768_12_gram5 : Tree 12 := .split 28 0x715482736372753287a173217154b4927532732195407320b2647054a953a253925390536352605276427532405142317521325021509540 1 2 (75651424463176) box27768_12_gram6 box27768_12_gram7
private theorem box27768_12_gram5_checked : box27768_12_gram5.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27768_12_gram5_run box27768_12_gram5_left_eq box27768_12_gram5_right_eq box27768_12_gram6_checked box27768_12_gram7_checked

def box27768_12_gram3 : Tree 12 := .split 18 0x905340315021435021509540732070549053403143517521532150214350325021505210 0 5 (56559974196515) box27768_12_gram4 box27768_12_gram5
theorem box27768_12_gram3_checked : box27768_12_gram3.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27768_12_gram3_run box27768_12_gram3_left_eq box27768_12_gram3_right_eq box27768_12_gram4_checked box27768_12_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

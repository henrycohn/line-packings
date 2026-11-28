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
private def box27768_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram6_right.bind (run row27768Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27768_9_gram16_run0 : Option (Grid 12) := box27768_9_gram16_run0Rows.map Grid.ofRows
private theorem box27768_9_gram16_run0_eq : (box27768_9_gram6_right.bind (run row27768Orientation.signs 1 0x3210)) = box27768_9_gram16_run0 := by decide +kernel

private theorem box27768_9_gram16_run : box27768_9_gram6_right.bind (run row27768Orientation.signs 1 0x3210) = box27768_9_gram16_run0 :=
  box27768_9_gram16_run0_eq

private def box27768_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram16_run0 0 0 0 5 (95040150798000) false).map Grid.toRows)
private def box27768_9_gram16_left : Option (Grid 12) := box27768_9_gram16_leftRows.map Grid.ofRows
private theorem box27768_9_gram16_left_eq : splitChild? row27768Orientation.signs box27768_9_gram16_run0 0 0 0 5 (95040150798000) false = box27768_9_gram16_left := by decide +kernel

private def box27768_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram16_run0 0 0 0 5 (95040150798000) true).map Grid.toRows)
private def box27768_9_gram16_right : Option (Grid 12) := box27768_9_gram16_rightRows.map Grid.ofRows
private theorem box27768_9_gram16_right_eq : splitChild? row27768Orientation.signs box27768_9_gram16_run0 0 0 0 5 (95040150798000) true = box27768_9_gram16_right := by decide +kernel

private def box27768_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram16_left.bind (run row27768Orientation.signs 7 0x73944350b2644051423143505310))).map Grid.toRows)
private def box27768_9_gram17_run0 : Option (Grid 12) := box27768_9_gram17_run0Rows.map Grid.ofRows
private theorem box27768_9_gram17_run0_eq : (box27768_9_gram16_left.bind (run row27768Orientation.signs 7 0x73944350b2644051423143505310)) = box27768_9_gram17_run0 := by decide +kernel

private theorem box27768_9_gram17_run : box27768_9_gram16_left.bind (run row27768Orientation.signs 7 0x73944350b2644051423143505310) = box27768_9_gram17_run0 :=
  box27768_9_gram17_run0_eq

private def box27768_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram17_run0 0 0 1 2 (72079053406000) false).map Grid.toRows)
private def box27768_9_gram17_left : Option (Grid 12) := box27768_9_gram17_leftRows.map Grid.ofRows
private theorem box27768_9_gram17_left_eq : splitChild? row27768Orientation.signs box27768_9_gram17_run0 0 0 1 2 (72079053406000) false = box27768_9_gram17_left := by decide +kernel

private def box27768_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram17_run0 0 0 1 2 (72079053406000) true).map Grid.toRows)
private def box27768_9_gram17_right : Option (Grid 12) := box27768_9_gram17_rightRows.map Grid.ofRows
private theorem box27768_9_gram17_right_eq : splitChild? row27768Orientation.signs box27768_9_gram17_run0 0 0 1 2 (72079053406000) true = box27768_9_gram17_right := by decide +kernel

private def box27768_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram17_left.bind (run row27768Orientation.signs 32 0x8021b490b08398328271802181939832827191549053b49263726072b06287a1a2717021954071548193925390536072983275328271732170219540b3a891547154a983925390539832753282a1a3217321954082a7b264705492539153905373a2635276426042a27142517521532152103210))).map Grid.toRows)
private def box27768_9_gram18_run0 : Option (Grid 12) := box27768_9_gram18_run0Rows.map Grid.ofRows
private theorem box27768_9_gram18_run0_eq : (box27768_9_gram17_left.bind (run row27768Orientation.signs 32 0x8021b490b08398328271802181939832827191549053b49263726072b06287a1a2717021954071548193925390536072983275328271732170219540b3a891547154a983925390539832753282a1a3217321954082a7b264705492539153905373a2635276426042a27142517521532152103210)) = box27768_9_gram18_run0 := by decide +kernel

private def box27768_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram18_run0.bind (run row27768Orientation.signs 26 0x8021b490b08398328271802181939832827191549053b49263726072b06287a1a271702195407154819392539053607298327532))).map Grid.toRows)
private def box27768_9_gram18_run32 : Option (Grid 12) := box27768_9_gram18_run32Rows.map Grid.ofRows
private theorem box27768_9_gram18_run32_eq : (box27768_9_gram18_run0.bind (run row27768Orientation.signs 26 0x8021b490b08398328271802181939832827191549053b49263726072b06287a1a271702195407154819392539053607298327532)) = box27768_9_gram18_run32 := by decide +kernel

private theorem box27768_9_gram18_run : box27768_9_gram17_left.bind (run row27768Orientation.signs 58 0x8021b490b08398328271802181939832827191549053b49263726072b06287a1a2717021954071548193925390536072983275328271732170219540b3a891547154a983925390539832753282a1a3217321954082a7b264705492539153905373a2635276426042a27142517521532152103210) = box27768_9_gram18_run32 :=
  run_from_eq row27768Orientation.signs 32 26 0x8021b490b08398328271802181939832827191549053b49263726072b06287a1a2717021954071548193925390536072983275328271732170219540b3a891547154a983925390539832753282a1a3217321954082a7b264705492539153905373a2635276426042a27142517521532152103210 box27768_9_gram18_run0_eq (box27768_9_gram18_run32_eq)

private def box27768_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram18_run32 0 0 0 5 (83795941657016) false).map Grid.toRows)
private def box27768_9_gram18_left : Option (Grid 12) := box27768_9_gram18_leftRows.map Grid.ofRows
private theorem box27768_9_gram18_left_eq : splitChild? row27768Orientation.signs box27768_9_gram18_run32 0 0 0 5 (83795941657016) false = box27768_9_gram18_left := by decide +kernel

private def box27768_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram18_run32 0 0 0 5 (83795941657016) true).map Grid.toRows)
private def box27768_9_gram18_right : Option (Grid 12) := box27768_9_gram18_rightRows.map Grid.ofRows
private theorem box27768_9_gram18_right_eq : splitChild? row27768Orientation.signs box27768_9_gram18_run32 0 0 0 5 (83795941657016) true = box27768_9_gram18_right := by decide +kernel

private def box27768_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram18_left.bind (run row27768Orientation.signs 32 0xb4636372b3627632b28182717321b490435063b996b8b3a882b698a5b365b165b264b0647154b5938593b1938193a983867396539053ba9264726372b362a952a3526352615260527632753240514231a32173215321435092503250915095405210))).map Grid.toRows)
private def box27768_9_gram19_run0 : Option (Grid 12) := box27768_9_gram19_run0Rows.map Grid.ofRows
private theorem box27768_9_gram19_run0_eq : (box27768_9_gram18_left.bind (run row27768Orientation.signs 32 0xb4636372b3627632b28182717321b490435063b996b8b3a882b698a5b365b165b264b0647154b5938593b1938193a983867396539053ba9264726372b362a952a3526352615260527632753240514231a32173215321435092503250915095405210)) = box27768_9_gram19_run0 := by decide +kernel

private def box27768_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram19_run0.bind (run row27768Orientation.signs 17 0xb4636372b3627632b28182717321b490435063b996b8b3a882b698a5b365b165b264))).map Grid.toRows)
private def box27768_9_gram19_run32 : Option (Grid 12) := box27768_9_gram19_run32Rows.map Grid.ofRows
private theorem box27768_9_gram19_run32_eq : (box27768_9_gram19_run0.bind (run row27768Orientation.signs 17 0xb4636372b3627632b28182717321b490435063b996b8b3a882b698a5b365b165b264)) = box27768_9_gram19_run32 := by decide +kernel

private theorem box27768_9_gram19_run : box27768_9_gram18_left.bind (run row27768Orientation.signs 49 0xb4636372b3627632b28182717321b490435063b996b8b3a882b698a5b365b165b264b0647154b5938593b1938193a983867396539053ba9264726372b362a952a3526352615260527632753240514231a32173215321435092503250915095405210) = box27768_9_gram19_run32 :=
  run_from_eq row27768Orientation.signs 32 17 0xb4636372b3627632b28182717321b490435063b996b8b3a882b698a5b365b165b264b0647154b5938593b1938193a983867396539053ba9264726372b362a952a3526352615260527632753240514231a32173215321435092503250915095405210 box27768_9_gram19_run0_eq (box27768_9_gram19_run32_eq)

def box27768_9_gram19 : Tree 12 := .close 49 0xb4636372b3627632b28182717321b490435063b996b8b3a882b698a5b365b165b264b0647154b5938593b1938193a983867396539053ba9264726372b362a952a3526352615260527632753240514231a32173215321435092503250915095405210
private theorem box27768_9_gram19_checked : box27768_9_gram19.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram19_run (by decide +kernel)

private def box27768_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram18_right.bind (run row27768Orientation.signs 32 0xb084b0648493605363828472863287a182718021b49086b996b8638798b682b6b28596b4b084b0647154b59385938193b08386739053605363726072b36276327532843287a1827173218021b4909650954086b9b3a8638782b696b491548193b0839053b062983276328271a32180217021b49096509250954086b9638796b491547154905363726072b06298327632753287a1827173217021b4909650435092508640954086b996b4b26471548493819390536472b0626052753284324051423196504350915095405310))).map Grid.toRows)
private def box27768_9_gram20_run0 : Option (Grid 12) := box27768_9_gram20_run0Rows.map Grid.ofRows
private theorem box27768_9_gram20_run0_eq : (box27768_9_gram18_right.bind (run row27768Orientation.signs 32 0xb084b0648493605363828472863287a182718021b49086b996b8638798b682b6b28596b4b084b0647154b59385938193b08386739053605363726072b36276327532843287a1827173218021b4909650954086b9b3a8638782b696b491548193b0839053b062983276328271a32180217021b49096509250954086b9638796b491547154905363726072b06298327632753287a1827173217021b4909650435092508640954086b996b4b26471548493819390536472b0626052753284324051423196504350915095405310)) = box27768_9_gram20_run0 := by decide +kernel

private def box27768_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram20_run0.bind (run row27768Orientation.signs 32 0xb084b0648493605363828472863287a182718021b49086b996b8638798b682b6b28596b4b084b0647154b59385938193b08386739053605363726072b36276327532843287a1827173218021b4909650954086b9b3a8638782b696b491548193b0839053b062983276328271a32180217021b49096509250954086b9638796b491547154905363726072b062))).map Grid.toRows)
private def box27768_9_gram20_run32 : Option (Grid 12) := box27768_9_gram20_run32Rows.map Grid.ofRows
private theorem box27768_9_gram20_run32_eq : (box27768_9_gram20_run0.bind (run row27768Orientation.signs 32 0xb084b0648493605363828472863287a182718021b49086b996b8638798b682b6b28596b4b084b0647154b59385938193b08386739053605363726072b36276327532843287a1827173218021b4909650954086b9b3a8638782b696b491548193b0839053b062983276328271a32180217021b49096509250954086b9638796b491547154905363726072b062)) = box27768_9_gram20_run32 := by decide +kernel

private def box27768_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram20_run32.bind (run row27768Orientation.signs 32 0xb084b0648493605363828472863287a182718021b49086b996b8638798b682b6b28596b4b084b0647154b59385938193b08386739053605363726072b36276327532843287a1827173218021))).map Grid.toRows)
private def box27768_9_gram20_run64 : Option (Grid 12) := box27768_9_gram20_run64Rows.map Grid.ofRows
private theorem box27768_9_gram20_run64_eq : (box27768_9_gram20_run32.bind (run row27768Orientation.signs 32 0xb084b0648493605363828472863287a182718021b49086b996b8638798b682b6b28596b4b084b0647154b59385938193b08386739053605363726072b36276327532843287a1827173218021)) = box27768_9_gram20_run64 := by decide +kernel

private def box27768_9_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram20_run64.bind (run row27768Orientation.signs 6 0xb084b0648493605363828472))).map Grid.toRows)
private def box27768_9_gram20_run96 : Option (Grid 12) := box27768_9_gram20_run96Rows.map Grid.ofRows
private theorem box27768_9_gram20_run96_eq : (box27768_9_gram20_run64.bind (run row27768Orientation.signs 6 0xb084b0648493605363828472)) = box27768_9_gram20_run96 := by decide +kernel

private theorem box27768_9_gram20_run : box27768_9_gram18_right.bind (run row27768Orientation.signs 102 0xb084b0648493605363828472863287a182718021b49086b996b8638798b682b6b28596b4b084b0647154b59385938193b08386739053605363726072b36276327532843287a1827173218021b4909650954086b9b3a8638782b696b491548193b0839053b062983276328271a32180217021b49096509250954086b9638796b491547154905363726072b06298327632753287a1827173217021b4909650435092508640954086b996b4b26471548493819390536472b0626052753284324051423196504350915095405310) = box27768_9_gram20_run96 :=
  run_from_eq row27768Orientation.signs 32 70 0xb084b0648493605363828472863287a182718021b49086b996b8638798b682b6b28596b4b084b0647154b59385938193b08386739053605363726072b36276327532843287a1827173218021b4909650954086b9b3a8638782b696b491548193b0839053b062983276328271a32180217021b49096509250954086b9638796b491547154905363726072b06298327632753287a1827173217021b4909650435092508640954086b996b4b26471548493819390536472b0626052753284324051423196504350915095405310 box27768_9_gram20_run0_eq (run_from_eq row27768Orientation.signs 32 38 0xb084b0648493605363828472863287a182718021b49086b996b8638798b682b6b28596b4b084b0647154b59385938193b08386739053605363726072b36276327532843287a1827173218021b4909650954086b9b3a8638782b696b491548193b0839053b062983276328271a32180217021b49096509250954086b9638796b491547154905363726072b062 box27768_9_gram20_run32_eq (run_from_eq row27768Orientation.signs 32 6 0xb084b0648493605363828472863287a182718021b49086b996b8638798b682b6b28596b4b084b0647154b59385938193b08386739053605363726072b36276327532843287a1827173218021 box27768_9_gram20_run64_eq (box27768_9_gram20_run96_eq)))

def box27768_9_gram20 : Tree 12 := .close 102 0xb084b0648493605363828472863287a182718021b49086b996b8638798b682b6b28596b4b084b0647154b59385938193b08386739053605363726072b36276327532843287a1827173218021b4909650954086b9b3a8638782b696b491548193b0839053b062983276328271a32180217021b49096509250954086b9638796b491547154905363726072b06298327632753287a1827173217021b4909650435092508640954086b996b4b26471548493819390536472b0626052753284324051423196504350915095405310
private theorem box27768_9_gram20_checked : box27768_9_gram20.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram20_run (by decide +kernel)

def box27768_9_gram18 : Tree 12 := .split 58 0x8021b490b08398328271802181939832827191549053b49263726072b06287a1a2717021954071548193925390536072983275328271732170219540b3a891547154a983925390539832753282a1a3217321954082a7b264705492539153905373a2635276426042a27142517521532152103210 0 5 (83795941657016) box27768_9_gram19 box27768_9_gram20
private theorem box27768_9_gram18_checked : box27768_9_gram18.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram18_run box27768_9_gram18_left_eq box27768_9_gram18_right_eq box27768_9_gram19_checked box27768_9_gram20_checked

private def box27768_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram17_right.bind (run row27768Orientation.signs 27 0x91547154b083827390536372753280328271732195409053954082a77354905373a276427532a271a351a25142517521532152103210))).map Grid.toRows)
private def box27768_9_gram21_run0 : Option (Grid 12) := box27768_9_gram21_run0Rows.map Grid.ofRows
private theorem box27768_9_gram21_run0_eq : (box27768_9_gram17_right.bind (run row27768Orientation.signs 27 0x91547154b083827390536372753280328271732195409053954082a77354905373a276427532a271a351a25142517521532152103210)) = box27768_9_gram21_run0 := by decide +kernel

private theorem box27768_9_gram21_run : box27768_9_gram17_right.bind (run row27768Orientation.signs 27 0x91547154b083827390536372753280328271732195409053954082a77354905373a276427532a271a351a25142517521532152103210) = box27768_9_gram21_run0 :=
  box27768_9_gram21_run0_eq

private def box27768_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram21_run0 0 0 0 5 (83795941657016) false).map Grid.toRows)
private def box27768_9_gram21_left : Option (Grid 12) := box27768_9_gram21_leftRows.map Grid.ofRows
private theorem box27768_9_gram21_left_eq : splitChild? row27768Orientation.signs box27768_9_gram21_run0 0 0 0 5 (83795941657016) false = box27768_9_gram21_left := by decide +kernel

private def box27768_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram21_run0 0 0 0 5 (83795941657016) true).map Grid.toRows)
private def box27768_9_gram21_right : Option (Grid 12) := box27768_9_gram21_rightRows.map Grid.ofRows
private theorem box27768_9_gram21_right_eq : splitChild? row27768Orientation.signs box27768_9_gram21_run0 0 0 0 5 (83795941657016) true = box27768_9_gram21_right := by decide +kernel

private def box27768_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram21_left.bind (run row27768Orientation.signs 32 0x638263727681615086b982b996b8638798b696b46084819386736072983276328432803287a182717321b490965063509250954086b982b963879154715470548193b083867392539053b4926072b062983276327532803287a1827173219650635092509150964095407154705484938193905360729832753287a1827173214350925091509540b264715470548193905363526042983275324051423173214350925032509150954053105210))).map Grid.toRows)
private def box27768_9_gram22_run0 : Option (Grid 12) := box27768_9_gram22_run0Rows.map Grid.ofRows
private theorem box27768_9_gram22_run0_eq : (box27768_9_gram21_left.bind (run row27768Orientation.signs 32 0x638263727681615086b982b996b8638798b696b46084819386736072983276328432803287a182717321b490965063509250954086b982b963879154715470548193b083867392539053b4926072b062983276327532803287a1827173219650635092509150964095407154705484938193905360729832753287a1827173214350925091509540b264715470548193905363526042983275324051423173214350925032509150954053105210)) = box27768_9_gram22_run0 := by decide +kernel

private def box27768_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram22_run0.bind (run row27768Orientation.signs 32 0x638263727681615086b982b996b8638798b696b46084819386736072983276328432803287a182717321b490965063509250954086b982b963879154715470548193b083867392539053b4926072b062983276327532803287a18271732196506350925091509640954071547054))).map Grid.toRows)
private def box27768_9_gram22_run32 : Option (Grid 12) := box27768_9_gram22_run32Rows.map Grid.ofRows
private theorem box27768_9_gram22_run32_eq : (box27768_9_gram22_run0.bind (run row27768Orientation.signs 32 0x638263727681615086b982b996b8638798b696b46084819386736072983276328432803287a182717321b490965063509250954086b982b963879154715470548193b083867392539053b4926072b062983276327532803287a18271732196506350925091509640954071547054)) = box27768_9_gram22_run32 := by decide +kernel

private def box27768_9_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram22_run32.bind (run row27768Orientation.signs 23 0x638263727681615086b982b996b8638798b696b46084819386736072983276328432803287a182717321b4909650))).map Grid.toRows)
private def box27768_9_gram22_run64 : Option (Grid 12) := box27768_9_gram22_run64Rows.map Grid.ofRows
private theorem box27768_9_gram22_run64_eq : (box27768_9_gram22_run32.bind (run row27768Orientation.signs 23 0x638263727681615086b982b996b8638798b696b46084819386736072983276328432803287a182717321b4909650)) = box27768_9_gram22_run64 := by decide +kernel

private theorem box27768_9_gram22_run : box27768_9_gram21_left.bind (run row27768Orientation.signs 87 0x638263727681615086b982b996b8638798b696b46084819386736072983276328432803287a182717321b490965063509250954086b982b963879154715470548193b083867392539053b4926072b062983276327532803287a1827173219650635092509150964095407154705484938193905360729832753287a1827173214350925091509540b264715470548193905363526042983275324051423173214350925032509150954053105210) = box27768_9_gram22_run64 :=
  run_from_eq row27768Orientation.signs 32 55 0x638263727681615086b982b996b8638798b696b46084819386736072983276328432803287a182717321b490965063509250954086b982b963879154715470548193b083867392539053b4926072b062983276327532803287a1827173219650635092509150964095407154705484938193905360729832753287a1827173214350925091509540b264715470548193905363526042983275324051423173214350925032509150954053105210 box27768_9_gram22_run0_eq (run_from_eq row27768Orientation.signs 32 23 0x638263727681615086b982b996b8638798b696b46084819386736072983276328432803287a182717321b490965063509250954086b982b963879154715470548193b083867392539053b4926072b062983276327532803287a18271732196506350925091509640954071547054 box27768_9_gram22_run32_eq (box27768_9_gram22_run64_eq))

def box27768_9_gram22 : Tree 12 := .close 87 0x638263727681615086b982b996b8638798b696b46084819386736072983276328432803287a182717321b490965063509250954086b982b963879154715470548193b083867392539053b4926072b062983276327532803287a1827173219650635092509150964095407154705484938193905360729832753287a1827173214350925091509540b264715470548193905363526042983275324051423173214350925032509150954053105210
private theorem box27768_9_gram22_checked : box27768_9_gram22.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram22_run (by decide +kernel)

private def box27768_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram21_right.bind (run row27768Orientation.signs 32 0x862186b982b998b6b29696b4b26481938673827392539832763287a182a1a2717321b490965064506350925095409154715481939053b492b06261526052604298327532425140514231435092509150954053105210))).map Grid.toRows)
private def box27768_9_gram23_run0 : Option (Grid 12) := box27768_9_gram23_run0Rows.map Grid.ofRows
private theorem box27768_9_gram23_run0_eq : (box27768_9_gram21_right.bind (run row27768Orientation.signs 32 0x862186b982b998b6b29696b4b26481938673827392539832763287a182a1a2717321b490965064506350925095409154715481939053b492b06261526052604298327532425140514231435092509150954053105210)) = box27768_9_gram23_run0 := by decide +kernel

private def box27768_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram23_run0.bind (run row27768Orientation.signs 11 0x862186b982b998b6b29696b4b2648193867382739253))).map Grid.toRows)
private def box27768_9_gram23_run32 : Option (Grid 12) := box27768_9_gram23_run32Rows.map Grid.ofRows
private theorem box27768_9_gram23_run32_eq : (box27768_9_gram23_run0.bind (run row27768Orientation.signs 11 0x862186b982b998b6b29696b4b2648193867382739253)) = box27768_9_gram23_run32 := by decide +kernel

private theorem box27768_9_gram23_run : box27768_9_gram21_right.bind (run row27768Orientation.signs 43 0x862186b982b998b6b29696b4b26481938673827392539832763287a182a1a2717321b490965064506350925095409154715481939053b492b06261526052604298327532425140514231435092509150954053105210) = box27768_9_gram23_run32 :=
  run_from_eq row27768Orientation.signs 32 11 0x862186b982b998b6b29696b4b26481938673827392539832763287a182a1a2717321b490965064506350925095409154715481939053b492b06261526052604298327532425140514231435092509150954053105210 box27768_9_gram23_run0_eq (box27768_9_gram23_run32_eq)

def box27768_9_gram23 : Tree 12 := .close 43 0x862186b982b998b6b29696b4b26481938673827392539832763287a182a1a2717321b490965064506350925095409154715481939053b492b06261526052604298327532425140514231435092509150954053105210
private theorem box27768_9_gram23_checked : box27768_9_gram23.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram23_run (by decide +kernel)

def box27768_9_gram21 : Tree 12 := .split 27 0x91547154b083827390536372753280328271732195409053954082a77354905373a276427532a271a351a25142517521532152103210 0 5 (83795941657016) box27768_9_gram22 box27768_9_gram23
private theorem box27768_9_gram21_checked : box27768_9_gram21.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram21_run box27768_9_gram21_left_eq box27768_9_gram21_right_eq box27768_9_gram22_checked box27768_9_gram23_checked

def box27768_9_gram17 : Tree 12 := .split 7 0x73944350b2644051423143505310 1 2 (72079053406000) box27768_9_gram18 box27768_9_gram21
private theorem box27768_9_gram17_checked : box27768_9_gram17.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram17_run box27768_9_gram17_left_eq box27768_9_gram17_right_eq box27768_9_gram18_checked box27768_9_gram21_checked

private def box27768_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram16_right.bind (run row27768Orientation.signs 14 0x9053637273219540735473a2a321435082a7a271a251405153105210))).map Grid.toRows)
private def box27768_9_gram24_run0 : Option (Grid 12) := box27768_9_gram24_run0Rows.map Grid.ofRows
private theorem box27768_9_gram24_run0_eq : (box27768_9_gram16_right.bind (run row27768Orientation.signs 14 0x9053637273219540735473a2a321435082a7a271a251405153105210)) = box27768_9_gram24_run0 := by decide +kernel

private theorem box27768_9_gram24_run : box27768_9_gram16_right.bind (run row27768Orientation.signs 14 0x9053637273219540735473a2a321435082a7a271a251405153105210) = box27768_9_gram24_run0 :=
  box27768_9_gram24_run0_eq

private def box27768_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram24_run0 0 0 1 2 (72079053406000) false).map Grid.toRows)
private def box27768_9_gram24_left : Option (Grid 12) := box27768_9_gram24_leftRows.map Grid.ofRows
private theorem box27768_9_gram24_left_eq : splitChild? row27768Orientation.signs box27768_9_gram24_run0 0 0 1 2 (72079053406000) false = box27768_9_gram24_left := by decide +kernel

private def box27768_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram24_run0 0 0 1 2 (72079053406000) true).map Grid.toRows)
private def box27768_9_gram24_right : Option (Grid 12) := box27768_9_gram24_rightRows.map Grid.ofRows
private theorem box27768_9_gram24_right_eq : splitChild? row27768Orientation.signs box27768_9_gram24_run0 0 0 1 2 (72079053406000) true = box27768_9_gram24_right := by decide +kernel

private def box27768_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram24_left.bind (run row27768Orientation.signs 8 0x60727021637276427032a27173213210))).map Grid.toRows)
private def box27768_9_gram25_run0 : Option (Grid 12) := box27768_9_gram25_run0Rows.map Grid.ofRows
private theorem box27768_9_gram25_run0_eq : (box27768_9_gram24_left.bind (run row27768Orientation.signs 8 0x60727021637276427032a27173213210)) = box27768_9_gram25_run0 := by decide +kernel

private theorem box27768_9_gram25_run : box27768_9_gram24_left.bind (run row27768Orientation.signs 8 0x60727021637276427032a27173213210) = box27768_9_gram25_run0 :=
  box27768_9_gram25_run0_eq

private def box27768_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram25_run0 0 0 0 5 (106284359938984) false).map Grid.toRows)
private def box27768_9_gram25_left : Option (Grid 12) := box27768_9_gram25_leftRows.map Grid.ofRows
private theorem box27768_9_gram25_left_eq : splitChild? row27768Orientation.signs box27768_9_gram25_run0 0 0 0 5 (106284359938984) false = box27768_9_gram25_left := by decide +kernel

private def box27768_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram25_run0 0 0 0 5 (106284359938984) true).map Grid.toRows)
private def box27768_9_gram25_right : Option (Grid 12) := box27768_9_gram25_rightRows.map Grid.ofRows
private theorem box27768_9_gram25_right_eq : splitChild? row27768Orientation.signs box27768_9_gram25_run0 0 0 0 5 (106284359938984) true = box27768_9_gram25_right := by decide +kernel

private def box27768_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram25_left.bind (run row27768Orientation.signs 32 0x87a195409154819390539832827192509540915481939053954091549053983287a1827192509640954071549053753273219540b26471549053635261526052753240514231635043509150954053105210))).map Grid.toRows)
private def box27768_9_gram26_run0 : Option (Grid 12) := box27768_9_gram26_run0Rows.map Grid.ofRows
private theorem box27768_9_gram26_run0_eq : (box27768_9_gram25_left.bind (run row27768Orientation.signs 32 0x87a195409154819390539832827192509540915481939053954091549053983287a1827192509640954071549053753273219540b26471549053635261526052753240514231635043509150954053105210)) = box27768_9_gram26_run0 := by decide +kernel

private def box27768_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram26_run0.bind (run row27768Orientation.signs 9 0x87a195409154819390539832827192509540))).map Grid.toRows)
private def box27768_9_gram26_run32 : Option (Grid 12) := box27768_9_gram26_run32Rows.map Grid.ofRows
private theorem box27768_9_gram26_run32_eq : (box27768_9_gram26_run0.bind (run row27768Orientation.signs 9 0x87a195409154819390539832827192509540)) = box27768_9_gram26_run32 := by decide +kernel

private theorem box27768_9_gram26_run : box27768_9_gram25_left.bind (run row27768Orientation.signs 41 0x87a195409154819390539832827192509540915481939053954091549053983287a1827192509640954071549053753273219540b26471549053635261526052753240514231635043509150954053105210) = box27768_9_gram26_run32 :=
  run_from_eq row27768Orientation.signs 32 9 0x87a195409154819390539832827192509540915481939053954091549053983287a1827192509640954071549053753273219540b26471549053635261526052753240514231635043509150954053105210 box27768_9_gram26_run0_eq (box27768_9_gram26_run32_eq)

private def box27768_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram26_run32 0 0 1 2 (63952112315319) false).map Grid.toRows)
private def box27768_9_gram26_left : Option (Grid 12) := box27768_9_gram26_leftRows.map Grid.ofRows
private theorem box27768_9_gram26_left_eq : splitChild? row27768Orientation.signs box27768_9_gram26_run32 0 0 1 2 (63952112315319) false = box27768_9_gram26_left := by decide +kernel

private def box27768_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram26_run32 0 0 1 2 (63952112315319) true).map Grid.toRows)
private def box27768_9_gram26_right : Option (Grid 12) := box27768_9_gram26_rightRows.map Grid.ofRows
private theorem box27768_9_gram26_right_eq : splitChild? row27768Orientation.signs box27768_9_gram26_run32 0 0 1 2 (63952112315319) true = box27768_9_gram26_right := by decide +kernel

private def box27768_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram26_left.bind (run row27768Orientation.signs 32 0xb28686a5b265b5938593b28385a2b362b281a2718271a62186b996b8b3a898b682b6b264715486739653b16263526152983276327532a271827142519231a32173216321532152103210))).map Grid.toRows)
private def box27768_9_gram27_run0 : Option (Grid 12) := box27768_9_gram27_run0Rows.map Grid.ofRows
private theorem box27768_9_gram27_run0_eq : (box27768_9_gram26_left.bind (run row27768Orientation.signs 32 0xb28686a5b265b5938593b28385a2b362b281a2718271a62186b996b8b3a898b682b6b264715486739653b16263526152983276327532a271827142519231a32173216321532152103210)) = box27768_9_gram27_run0 := by decide +kernel

private def box27768_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram27_run0.bind (run row27768Orientation.signs 5 0xb28686a5b265b5938593))).map Grid.toRows)
private def box27768_9_gram27_run32 : Option (Grid 12) := box27768_9_gram27_run32Rows.map Grid.ofRows
private theorem box27768_9_gram27_run32_eq : (box27768_9_gram27_run0.bind (run row27768Orientation.signs 5 0xb28686a5b265b5938593)) = box27768_9_gram27_run32 := by decide +kernel

private theorem box27768_9_gram27_run : box27768_9_gram26_left.bind (run row27768Orientation.signs 37 0xb28686a5b265b5938593b28385a2b362b281a2718271a62186b996b8b3a898b682b6b264715486739653b16263526152983276327532a271827142519231a32173216321532152103210) = box27768_9_gram27_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0xb28686a5b265b5938593b28385a2b362b281a2718271a62186b996b8b3a898b682b6b264715486739653b16263526152983276327532a271827142519231a32173216321532152103210 box27768_9_gram27_run0_eq (box27768_9_gram27_run32_eq)

def box27768_9_gram27 : Tree 12 := .close 37 0xb28686a5b265b5938593b28385a2b362b281a2718271a62186b996b8b3a898b682b6b264715486739653b16263526152983276327532a271827142519231a32173216321532152103210
private theorem box27768_9_gram27_checked : box27768_9_gram27.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram27_run (by decide +kernel)

private def box27768_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram26_right.bind (run row27768Orientation.signs 19 0x862186b982b996b898b681938673965392536352615298327632827173215321925052103210))).map Grid.toRows)
private def box27768_9_gram28_run0 : Option (Grid 12) := box27768_9_gram28_run0Rows.map Grid.ofRows
private theorem box27768_9_gram28_run0_eq : (box27768_9_gram26_right.bind (run row27768Orientation.signs 19 0x862186b982b996b898b681938673965392536352615298327632827173215321925052103210)) = box27768_9_gram28_run0 := by decide +kernel

private theorem box27768_9_gram28_run : box27768_9_gram26_right.bind (run row27768Orientation.signs 19 0x862186b982b996b898b681938673965392536352615298327632827173215321925052103210) = box27768_9_gram28_run0 :=
  box27768_9_gram28_run0_eq

def box27768_9_gram28 : Tree 12 := .close 19 0x862186b982b996b898b681938673965392536352615298327632827173215321925052103210
private theorem box27768_9_gram28_checked : box27768_9_gram28.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram28_run (by decide +kernel)

def box27768_9_gram26 : Tree 12 := .split 41 0x87a195409154819390539832827192509540915481939053954091549053983287a1827192509640954071549053753273219540b26471549053635261526052753240514231635043509150954053105210 1 2 (63952112315319) box27768_9_gram27 box27768_9_gram28
private theorem box27768_9_gram26_checked : box27768_9_gram26.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram26_run box27768_9_gram26_left_eq box27768_9_gram26_right_eq box27768_9_gram27_checked box27768_9_gram28_checked

private def box27768_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram25_right.bind (run row27768Orientation.signs 19 0x90539640954082b6905386717621435091509540b26490536152605242514051954053105210))).map Grid.toRows)
private def box27768_9_gram29_run0 : Option (Grid 12) := box27768_9_gram29_run0Rows.map Grid.ofRows
private theorem box27768_9_gram29_run0_eq : (box27768_9_gram25_right.bind (run row27768Orientation.signs 19 0x90539640954082b6905386717621435091509540b26490536152605242514051954053105210)) = box27768_9_gram29_run0 := by decide +kernel

private theorem box27768_9_gram29_run : box27768_9_gram25_right.bind (run row27768Orientation.signs 19 0x90539640954082b6905386717621435091509540b26490536152605242514051954053105210) = box27768_9_gram29_run0 :=
  box27768_9_gram29_run0_eq

private def box27768_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram29_run0 0 0 1 2 (63952112315319) false).map Grid.toRows)
private def box27768_9_gram29_left : Option (Grid 12) := box27768_9_gram29_leftRows.map Grid.ofRows
private theorem box27768_9_gram29_left_eq : splitChild? row27768Orientation.signs box27768_9_gram29_run0 0 0 1 2 (63952112315319) false = box27768_9_gram29_left := by decide +kernel

private def box27768_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram29_run0 0 0 1 2 (63952112315319) true).map Grid.toRows)
private def box27768_9_gram29_right : Option (Grid 12) := box27768_9_gram29_rightRows.map Grid.ofRows
private theorem box27768_9_gram29_right_eq : splitChild? row27768Orientation.signs box27768_9_gram29_run0 0 0 1 2 (63952112315319) true = box27768_9_gram29_right := by decide +kernel

private def box27768_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram29_left.bind (run row27768Orientation.signs 30 0x63b996b8b39898b686a5859398328271a6219650964086b998b67154867392536352615260529832753282a1a2717621732153219650925052103210))).map Grid.toRows)
private def box27768_9_gram30_run0 : Option (Grid 12) := box27768_9_gram30_run0Rows.map Grid.ofRows
private theorem box27768_9_gram30_run0_eq : (box27768_9_gram29_left.bind (run row27768Orientation.signs 30 0x63b996b8b39898b686a5859398328271a6219650964086b998b67154867392536352615260529832753282a1a2717621732153219650925052103210)) = box27768_9_gram30_run0 := by decide +kernel

private theorem box27768_9_gram30_run : box27768_9_gram29_left.bind (run row27768Orientation.signs 30 0x63b996b8b39898b686a5859398328271a6219650964086b998b67154867392536352615260529832753282a1a2717621732153219650925052103210) = box27768_9_gram30_run0 :=
  box27768_9_gram30_run0_eq

def box27768_9_gram30 : Tree 12 := .close 30 0x63b996b8b39898b686a5859398328271a6219650964086b998b67154867392536352615260529832753282a1a2717621732153219650925052103210
private theorem box27768_9_gram30_checked : box27768_9_gram30.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram30_run (by decide +kernel)

private def box27768_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram29_right.bind (run row27768Orientation.signs 32 0xb19881b7b18798b687b6b786b17696b4b764b1938193b783b342983287a1867182717621b49096506450b3a898b6b2647154b08386739253b492b0626352615260527642734260427532803282a1a2714251a321732196509250954052103210))).map Grid.toRows)
private def box27768_9_gram31_run0 : Option (Grid 12) := box27768_9_gram31_run0Rows.map Grid.ofRows
private theorem box27768_9_gram31_run0_eq : (box27768_9_gram29_right.bind (run row27768Orientation.signs 32 0xb19881b7b18798b687b6b786b17696b4b764b1938193b783b342983287a1867182717621b49096506450b3a898b6b2647154b08386739253b492b0626352615260527642734260427532803282a1a2714251a321732196509250954052103210)) = box27768_9_gram31_run0 := by decide +kernel

private def box27768_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram31_run0.bind (run row27768Orientation.signs 16 0xb19881b7b18798b687b6b786b17696b4b764b1938193b783b342983287a18671))).map Grid.toRows)
private def box27768_9_gram31_run32 : Option (Grid 12) := box27768_9_gram31_run32Rows.map Grid.ofRows
private theorem box27768_9_gram31_run32_eq : (box27768_9_gram31_run0.bind (run row27768Orientation.signs 16 0xb19881b7b18798b687b6b786b17696b4b764b1938193b783b342983287a18671)) = box27768_9_gram31_run32 := by decide +kernel

private theorem box27768_9_gram31_run : box27768_9_gram29_right.bind (run row27768Orientation.signs 48 0xb19881b7b18798b687b6b786b17696b4b764b1938193b783b342983287a1867182717621b49096506450b3a898b6b2647154b08386739253b492b0626352615260527642734260427532803282a1a2714251a321732196509250954052103210) = box27768_9_gram31_run32 :=
  run_from_eq row27768Orientation.signs 32 16 0xb19881b7b18798b687b6b786b17696b4b764b1938193b783b342983287a1867182717621b49096506450b3a898b6b2647154b08386739253b492b0626352615260527642734260427532803282a1a2714251a321732196509250954052103210 box27768_9_gram31_run0_eq (box27768_9_gram31_run32_eq)

def box27768_9_gram31 : Tree 12 := .close 48 0xb19881b7b18798b687b6b786b17696b4b764b1938193b783b342983287a1867182717621b49096506450b3a898b6b2647154b08386739253b492b0626352615260527642734260427532803282a1a2714251a321732196509250954052103210
private theorem box27768_9_gram31_checked : box27768_9_gram31.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram31_run (by decide +kernel)

def box27768_9_gram29 : Tree 12 := .split 19 0x90539640954082b6905386717621435091509540b26490536152605242514051954053105210 1 2 (63952112315319) box27768_9_gram30 box27768_9_gram31
private theorem box27768_9_gram29_checked : box27768_9_gram29.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram29_run box27768_9_gram29_left_eq box27768_9_gram29_right_eq box27768_9_gram30_checked box27768_9_gram31_checked

def box27768_9_gram25 : Tree 12 := .split 8 0x60727021637276427032a27173213210 0 5 (106284359938984) box27768_9_gram26 box27768_9_gram29
private theorem box27768_9_gram25_checked : box27768_9_gram25.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram25_run box27768_9_gram25_left_eq box27768_9_gram25_right_eq box27768_9_gram26_checked box27768_9_gram29_checked

private def box27768_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram24_right.bind (run row27768Orientation.signs 6 0x827376424251732152103210))).map Grid.toRows)
private def box27768_9_gram32_run0 : Option (Grid 12) := box27768_9_gram32_run0Rows.map Grid.ofRows
private theorem box27768_9_gram32_run0_eq : (box27768_9_gram24_right.bind (run row27768Orientation.signs 6 0x827376424251732152103210)) = box27768_9_gram32_run0 := by decide +kernel

private theorem box27768_9_gram32_run : box27768_9_gram24_right.bind (run row27768Orientation.signs 6 0x827376424251732152103210) = box27768_9_gram32_run0 :=
  box27768_9_gram32_run0_eq

private def box27768_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram32_run0 0 0 0 5 (106284359938984) false).map Grid.toRows)
private def box27768_9_gram32_left : Option (Grid 12) := box27768_9_gram32_leftRows.map Grid.ofRows
private theorem box27768_9_gram32_left_eq : splitChild? row27768Orientation.signs box27768_9_gram32_run0 0 0 0 5 (106284359938984) false = box27768_9_gram32_left := by decide +kernel

private def box27768_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram32_run0 0 0 0 5 (106284359938984) true).map Grid.toRows)
private def box27768_9_gram32_right : Option (Grid 12) := box27768_9_gram32_rightRows.map Grid.ofRows
private theorem box27768_9_gram32_right_eq : splitChild? row27768Orientation.signs box27768_9_gram32_run0 0 0 0 5 (106284359938984) true = box27768_9_gram32_right := by decide +kernel

private def box27768_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram32_left.bind (run row27768Orientation.signs 32 0x32a882b6b265b593b2838273b3428621a3217321b490954086b998b682b6b496b296b08392539053b062983280328671a27182719650435096409540b26471549253905361526052764260427532405142314350954053105210))).map Grid.toRows)
private def box27768_9_gram33_run0 : Option (Grid 12) := box27768_9_gram33_run0Rows.map Grid.ofRows
private theorem box27768_9_gram33_run0_eq : (box27768_9_gram32_left.bind (run row27768Orientation.signs 32 0x32a882b6b265b593b2838273b3428621a3217321b490954086b998b682b6b496b296b08392539053b062983280328671a27182719650435096409540b26471549253905361526052764260427532405142314350954053105210)) = box27768_9_gram33_run0 := by decide +kernel

private def box27768_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram33_run0.bind (run row27768Orientation.signs 13 0x32a882b6b265b593b2838273b3428621a3217321b490954086b9))).map Grid.toRows)
private def box27768_9_gram33_run32 : Option (Grid 12) := box27768_9_gram33_run32Rows.map Grid.ofRows
private theorem box27768_9_gram33_run32_eq : (box27768_9_gram33_run0.bind (run row27768Orientation.signs 13 0x32a882b6b265b593b2838273b3428621a3217321b490954086b9)) = box27768_9_gram33_run32 := by decide +kernel

private theorem box27768_9_gram33_run : box27768_9_gram32_left.bind (run row27768Orientation.signs 45 0x32a882b6b265b593b2838273b3428621a3217321b490954086b998b682b6b496b296b08392539053b062983280328671a27182719650435096409540b26471549253905361526052764260427532405142314350954053105210) = box27768_9_gram33_run32 :=
  run_from_eq row27768Orientation.signs 32 13 0x32a882b6b265b593b2838273b3428621a3217321b490954086b998b682b6b496b296b08392539053b062983280328671a27182719650435096409540b26471549253905361526052764260427532405142314350954053105210 box27768_9_gram33_run0_eq (box27768_9_gram33_run32_eq)

def box27768_9_gram33 : Tree 12 := .close 45 0x32a882b6b265b593b2838273b3428621a3217321b490954086b998b682b6b496b296b08392539053b062983280328671a27182719650435096409540b26471549253905361526052764260427532405142314350954053105210
private theorem box27768_9_gram33_checked : box27768_9_gram33.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram33_run (by decide +kernel)

private def box27768_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram32_right.bind (run row27768Orientation.signs 32 0x536263b996b8b39898b686737632965086b963b996b8b39898b690539832862196509640954086b998b682b6b29692539053983296509640954086b998b6925390539832867176219650635096409540b2649253905361526052604242514051954053105210))).map Grid.toRows)
private def box27768_9_gram34_run0 : Option (Grid 12) := box27768_9_gram34_run0Rows.map Grid.ofRows
private theorem box27768_9_gram34_run0_eq : (box27768_9_gram32_right.bind (run row27768Orientation.signs 32 0x536263b996b8b39898b686737632965086b963b996b8b39898b690539832862196509640954086b998b682b6b29692539053983296509640954086b998b6925390539832867176219650635096409540b2649253905361526052604242514051954053105210)) = box27768_9_gram34_run0 := by decide +kernel

private def box27768_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram34_run0.bind (run row27768Orientation.signs 19 0x536263b996b8b39898b686737632965086b963b996b8b39898b6905398328621965096409540))).map Grid.toRows)
private def box27768_9_gram34_run32 : Option (Grid 12) := box27768_9_gram34_run32Rows.map Grid.ofRows
private theorem box27768_9_gram34_run32_eq : (box27768_9_gram34_run0.bind (run row27768Orientation.signs 19 0x536263b996b8b39898b686737632965086b963b996b8b39898b6905398328621965096409540)) = box27768_9_gram34_run32 := by decide +kernel

private theorem box27768_9_gram34_run : box27768_9_gram32_right.bind (run row27768Orientation.signs 51 0x536263b996b8b39898b686737632965086b963b996b8b39898b690539832862196509640954086b998b682b6b29692539053983296509640954086b998b6925390539832867176219650635096409540b2649253905361526052604242514051954053105210) = box27768_9_gram34_run32 :=
  run_from_eq row27768Orientation.signs 32 19 0x536263b996b8b39898b686737632965086b963b996b8b39898b690539832862196509640954086b998b682b6b29692539053983296509640954086b998b6925390539832867176219650635096409540b2649253905361526052604242514051954053105210 box27768_9_gram34_run0_eq (box27768_9_gram34_run32_eq)

def box27768_9_gram34 : Tree 12 := .close 51 0x536263b996b8b39898b686737632965086b963b996b8b39898b690539832862196509640954086b998b682b6b29692539053983296509640954086b998b6925390539832867176219650635096409540b2649253905361526052604242514051954053105210
private theorem box27768_9_gram34_checked : box27768_9_gram34.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram34_run (by decide +kernel)

def box27768_9_gram32 : Tree 12 := .split 6 0x827376424251732152103210 0 5 (106284359938984) box27768_9_gram33 box27768_9_gram34
private theorem box27768_9_gram32_checked : box27768_9_gram32.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram32_run box27768_9_gram32_left_eq box27768_9_gram32_right_eq box27768_9_gram33_checked box27768_9_gram34_checked

def box27768_9_gram24 : Tree 12 := .split 14 0x9053637273219540735473a2a321435082a7a271a251405153105210 1 2 (72079053406000) box27768_9_gram25 box27768_9_gram32
private theorem box27768_9_gram24_checked : box27768_9_gram24.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram24_run box27768_9_gram24_left_eq box27768_9_gram24_right_eq box27768_9_gram25_checked box27768_9_gram32_checked

def box27768_9_gram16 : Tree 12 := .split 1 0x3210 0 5 (95040150798000) box27768_9_gram17 box27768_9_gram24
theorem box27768_9_gram16_checked : box27768_9_gram16.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram16_run box27768_9_gram16_left_eq box27768_9_gram16_right_eq box27768_9_gram17_checked box27768_9_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

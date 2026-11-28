module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds

/-! # Gram checks for row 27773 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram1_right.bind (run row27773Orientation.signs 22 0x81327132827182317321502121303210213032108032213032102130321021303210a2878231213063203210))).map Grid.toRows)
private def box27773_12_gram45_run0 : Option (Grid 12) := box27773_12_gram45_run0Rows.map Grid.ofRows
private theorem box27773_12_gram45_run0_eq : (box27773_12_gram1_right.bind (run row27773Orientation.signs 22 0x81327132827182317321502121303210213032108032213032102130321021303210a2878231213063203210)) = box27773_12_gram45_run0 := by decide +kernel

private theorem box27773_12_gram45_run : box27773_12_gram1_right.bind (run row27773Orientation.signs 22 0x81327132827182317321502121303210213032108032213032102130321021303210a2878231213063203210) = box27773_12_gram45_run0 :=
  box27773_12_gram45_run0_eq

private def box27773_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram45_run0 0 0 0 5 (76693953494030) false).map Grid.toRows)
private def box27773_12_gram45_left : Option (Grid 12) := box27773_12_gram45_leftRows.map Grid.ofRows
private theorem box27773_12_gram45_left_eq : splitChild? row27773Orientation.signs box27773_12_gram45_run0 0 0 0 5 (76693953494030) false = box27773_12_gram45_left := by decide +kernel

private def box27773_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram45_run0 0 0 0 5 (76693953494030) true).map Grid.toRows)
private def box27773_12_gram45_right : Option (Grid 12) := box27773_12_gram45_rightRows.map Grid.ofRows
private theorem box27773_12_gram45_right_eq : splitChild? row27773Orientation.signs box27773_12_gram45_run0 0 0 0 5 (76693953494030) true = box27773_12_gram45_right := by decide +kernel

private def box27773_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram45_left.bind (run row27773Orientation.signs 32 0xa083a321a021a2b69053a3524031a62143509540a2b6b264a08390536042827180314031a621437281326132a2818271423143509540a28381328271a673905363727632813282714031a32143509540a475905363724372a3526352615275328132a781a2818271425153215210))).map Grid.toRows)
private def box27773_12_gram46_run0 : Option (Grid 12) := box27773_12_gram46_run0Rows.map Grid.ofRows
private theorem box27773_12_gram46_run0_eq : (box27773_12_gram45_left.bind (run row27773Orientation.signs 32 0xa083a321a021a2b69053a3524031a62143509540a2b6b264a08390536042827180314031a621437281326132a2818271423143509540a28381328271a673905363727632813282714031a32143509540a475905363724372a3526352615275328132a781a2818271425153215210)) = box27773_12_gram46_run0 := by decide +kernel

private def box27773_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram46_run0.bind (run row27773Orientation.signs 23 0xa083a321a021a2b69053a3524031a62143509540a2b6b264a08390536042827180314031a621437281326132a281))).map Grid.toRows)
private def box27773_12_gram46_run32 : Option (Grid 12) := box27773_12_gram46_run32Rows.map Grid.ofRows
private theorem box27773_12_gram46_run32_eq : (box27773_12_gram46_run0.bind (run row27773Orientation.signs 23 0xa083a321a021a2b69053a3524031a62143509540a2b6b264a08390536042827180314031a621437281326132a281)) = box27773_12_gram46_run32 := by decide +kernel

private theorem box27773_12_gram46_run : box27773_12_gram45_left.bind (run row27773Orientation.signs 55 0xa083a321a021a2b69053a3524031a62143509540a2b6b264a08390536042827180314031a621437281326132a2818271423143509540a28381328271a673905363727632813282714031a32143509540a475905363724372a3526352615275328132a781a2818271425153215210) = box27773_12_gram46_run32 :=
  run_from_eq row27773Orientation.signs 32 23 0xa083a321a021a2b69053a3524031a62143509540a2b6b264a08390536042827180314031a621437281326132a2818271423143509540a28381328271a673905363727632813282714031a32143509540a475905363724372a3526352615275328132a781a2818271425153215210 box27773_12_gram46_run0_eq (box27773_12_gram46_run32_eq)

private def box27773_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram46_run32 0 0 0 5 (55230138382443) false).map Grid.toRows)
private def box27773_12_gram46_left : Option (Grid 12) := box27773_12_gram46_leftRows.map Grid.ofRows
private theorem box27773_12_gram46_left_eq : splitChild? row27773Orientation.signs box27773_12_gram46_run32 0 0 0 5 (55230138382443) false = box27773_12_gram46_left := by decide +kernel

private def box27773_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram46_run32 0 0 0 5 (55230138382443) true).map Grid.toRows)
private def box27773_12_gram46_right : Option (Grid 12) := box27773_12_gram46_rightRows.map Grid.ofRows
private theorem box27773_12_gram46_right_eq : splitChild? row27773Orientation.signs box27773_12_gram46_run32 0 0 0 5 (55230138382443) true = box27773_12_gram46_right := by decide +kernel

private def box27773_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram46_left.bind (run row27773Orientation.signs 32 0x86baa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5a265b1657154b593b493b193a083975391539053605363724372b362a352635260527632853275324251a0514051a341534140315021a450635043509150954085305210))).map Grid.toRows)
private def box27773_12_gram47_run0 : Option (Grid 12) := box27773_12_gram47_run0Rows.map Grid.ofRows
private theorem box27773_12_gram47_run0_eq : (box27773_12_gram46_left.bind (run row27773Orientation.signs 32 0x86baa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5a265b1657154b593b493b193a083975391539053605363724372b362a352635260527632853275324251a0514051a341534140315021a450635043509150954085305210)) = box27773_12_gram47_run0 := by decide +kernel

private def box27773_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram47_run0.bind (run row27773Orientation.signs 32 0x86baa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5a265b165))).map Grid.toRows)
private def box27773_12_gram47_run32 : Option (Grid 12) := box27773_12_gram47_run32Rows.map Grid.ofRows
private theorem box27773_12_gram47_run32_eq : (box27773_12_gram47_run0.bind (run row27773Orientation.signs 32 0x86baa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5a265b165)) = box27773_12_gram47_run32 := by decide +kernel

private def box27773_12_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram47_run32.bind (run row27773Orientation.signs 7 0x86baa6b996b8a9b6b8a586a5a684))).map Grid.toRows)
private def box27773_12_gram47_run64 : Option (Grid 12) := box27773_12_gram47_run64Rows.map Grid.ofRows
private theorem box27773_12_gram47_run64_eq : (box27773_12_gram47_run32.bind (run row27773Orientation.signs 7 0x86baa6b996b8a9b6b8a586a5a684)) = box27773_12_gram47_run64 := by decide +kernel

private theorem box27773_12_gram47_run : box27773_12_gram46_left.bind (run row27773Orientation.signs 71 0x86baa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5a265b1657154b593b493b193a083975391539053605363724372b362a352635260527632853275324251a0514051a341534140315021a450635043509150954085305210) = box27773_12_gram47_run64 :=
  run_from_eq row27773Orientation.signs 32 39 0x86baa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5a265b1657154b593b493b193a083975391539053605363724372b362a352635260527632853275324251a0514051a341534140315021a450635043509150954085305210 box27773_12_gram47_run0_eq (run_from_eq row27773Orientation.signs 32 7 0x86baa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5a265b165 box27773_12_gram47_run32_eq (box27773_12_gram47_run64_eq))

def box27773_12_gram47 : Tree 12 := .close 71 0x86baa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5a265b1657154b593b493b193a083975391539053605363724372b362a352635260527632853275324251a0514051a341534140315021a450635043509150954085305210
private theorem box27773_12_gram47_checked : box27773_12_gram47.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram47_run (by decide +kernel)

private def box27773_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram46_right.bind (run row27773Orientation.signs 10 0xa2b6b032a621a2b6b26490534051423143509540))).map Grid.toRows)
private def box27773_12_gram48_run0 : Option (Grid 12) := box27773_12_gram48_run0Rows.map Grid.ofRows
private theorem box27773_12_gram48_run0_eq : (box27773_12_gram46_right.bind (run row27773Orientation.signs 10 0xa2b6b032a621a2b6b26490534051423143509540)) = box27773_12_gram48_run0 := by decide +kernel

private theorem box27773_12_gram48_run : box27773_12_gram46_right.bind (run row27773Orientation.signs 10 0xa2b6b032a621a2b6b26490534051423143509540) = box27773_12_gram48_run0 :=
  box27773_12_gram48_run0_eq

private def box27773_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram48_run0 0 0 0 5 (65962045938236) false).map Grid.toRows)
private def box27773_12_gram48_left : Option (Grid 12) := box27773_12_gram48_leftRows.map Grid.ofRows
private theorem box27773_12_gram48_left_eq : splitChild? row27773Orientation.signs box27773_12_gram48_run0 0 0 0 5 (65962045938236) false = box27773_12_gram48_left := by decide +kernel

private def box27773_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram48_run0 0 0 0 5 (65962045938236) true).map Grid.toRows)
private def box27773_12_gram48_right : Option (Grid 12) := box27773_12_gram48_rightRows.map Grid.ofRows
private theorem box27773_12_gram48_right_eq : splitChild? row27773Orientation.signs box27773_12_gram48_run0 0 0 0 5 (65962045938236) true = box27773_12_gram48_right := by decide +kernel

private def box27773_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram48_left.bind (run row27773Orientation.signs 32 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a45063503250a6b9a9b652b6847686a5b2a560a5b065a065b593a083905386726072b362a352b0527632b2a1a281a3418231a950a6509650a4506350325095405210a2b660a5a685a165a065a684b2647054b593b193a0839053867263726072b362a352615276328532753281326132a2818271a3418431823142317321a4504350915095402130a2b6b37686a5a065b2647054a08390536053b7926372a3526352853275328132a281405197318231423143509250325091509540853053105210))).map Grid.toRows)
private def box27773_12_gram49_run0 : Option (Grid 12) := box27773_12_gram49_run0Rows.map Grid.ofRows
private theorem box27773_12_gram49_run0_eq : (box27773_12_gram48_left.bind (run row27773Orientation.signs 32 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a45063503250a6b9a9b652b6847686a5b2a560a5b065a065b593a083905386726072b362a352b0527632b2a1a281a3418231a950a6509650a4506350325095405210a2b660a5a685a165a065a684b2647054b593b193a0839053867263726072b362a352615276328532753281326132a2818271a3418431823142317321a4504350915095402130a2b6b37686a5a065b2647054a08390536053b7926372a3526352853275328132a281405197318231423143509250325091509540853053105210)) = box27773_12_gram49_run0 := by decide +kernel

private def box27773_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram49_run0.bind (run row27773Orientation.signs 32 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a45063503250a6b9a9b652b6847686a5b2a560a5b065a065b593a083905386726072b362a352b0527632b2a1a281a3418231a950a6509650a4506350325095405210a2b660a5a685a165a065a684b2647054b593b193a0839053867263726072b362a352615276328532753281326132a2818271a3418431823142317321a4504350))).map Grid.toRows)
private def box27773_12_gram49_run32 : Option (Grid 12) := box27773_12_gram49_run32Rows.map Grid.ofRows
private theorem box27773_12_gram49_run32_eq : (box27773_12_gram49_run0.bind (run row27773Orientation.signs 32 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a45063503250a6b9a9b652b6847686a5b2a560a5b065a065b593a083905386726072b362a352b0527632b2a1a281a3418231a950a6509650a4506350325095405210a2b660a5a685a165a065a684b2647054b593b193a0839053867263726072b362a352615276328532753281326132a2818271a3418431823142317321a4504350)) = box27773_12_gram49_run32 := by decide +kernel

private def box27773_12_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram49_run32.bind (run row27773Orientation.signs 32 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a45063503250a6b9a9b652b6847686a5b2a560a5b065a065b593a083905386726072b362a352b0527632b2a1a281a3418231a950a6509650a4506350325095405210))).map Grid.toRows)
private def box27773_12_gram49_run64 : Option (Grid 12) := box27773_12_gram49_run64Rows.map Grid.ofRows
private theorem box27773_12_gram49_run64_eq : (box27773_12_gram49_run32.bind (run row27773Orientation.signs 32 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a45063503250a6b9a9b652b6847686a5b2a560a5b065a065b593a083905386726072b362a352b0527632b2a1a281a3418231a950a6509650a4506350325095405210)) = box27773_12_gram49_run64 := by decide +kernel

private def box27773_12_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram49_run64.bind (run row27773Orientation.signs 15 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a450))).map Grid.toRows)
private def box27773_12_gram49_run96 : Option (Grid 12) := box27773_12_gram49_run96Rows.map Grid.ofRows
private theorem box27773_12_gram49_run96_eq : (box27773_12_gram49_run64.bind (run row27773Orientation.signs 15 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a450)) = box27773_12_gram49_run96 := by decide +kernel

private theorem box27773_12_gram49_run : box27773_12_gram48_left.bind (run row27773Orientation.signs 111 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a45063503250a6b9a9b652b6847686a5b2a560a5b065a065b593a083905386726072b362a352b0527632b2a1a281a3418231a950a6509650a4506350325095405210a2b660a5a685a165a065a684b2647054b593b193a0839053867263726072b362a352615276328532753281326132a2818271a3418431823142317321a4504350915095402130a2b6b37686a5a065b2647054a08390536053b7926372a3526352853275328132a281405197318231423143509250325091509540853053105210) = box27773_12_gram49_run96 :=
  run_from_eq row27773Orientation.signs 32 79 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a45063503250a6b9a9b652b6847686a5b2a560a5b065a065b593a083905386726072b362a352b0527632b2a1a281a3418231a950a6509650a4506350325095405210a2b660a5a685a165a065a684b2647054b593b193a0839053867263726072b362a352615276328532753281326132a2818271a3418431823142317321a4504350915095402130a2b6b37686a5a065b2647054a08390536053b7926372a3526352853275328132a281405197318231423143509250325091509540853053105210 box27773_12_gram49_run0_eq (run_from_eq row27773Orientation.signs 32 47 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a45063503250a6b9a9b652b6847686a5b2a560a5b065a065b593a083905386726072b362a352b0527632b2a1a281a3418231a950a6509650a4506350325095405210a2b660a5a685a165a065a684b2647054b593b193a0839053867263726072b362a352615276328532753281326132a2818271a3418431823142317321a4504350 box27773_12_gram49_run32_eq (run_from_eq row27773Orientation.signs 32 15 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a45063503250a6b9a9b652b6847686a5b2a560a5b065a065b593a083905386726072b362a352b0527632b2a1a281a3418231a950a6509650a4506350325095405210 box27773_12_gram49_run64_eq (box27773_12_gram49_run96_eq)))

def box27773_12_gram49 : Tree 12 := .close 111 0x21a8a2b6b276a165a6b4a684b764867261527632843182317321b490a45063503250a6b9a9b652b6847686a5b2a560a5b065a065b593a083905386726072b362a352b0527632b2a1a281a3418231a950a6509650a4506350325095405210a2b660a5a685a165a065a684b2647054b593b193a0839053867263726072b362a352615276328532753281326132a2818271a3418431823142317321a4504350915095402130a2b6b37686a5a065b2647054a08390536053b7926372a3526352853275328132a281405197318231423143509250325091509540853053105210
private theorem box27773_12_gram49_checked : box27773_12_gram49.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram49_run (by decide +kernel)

private def box27773_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram48_right.bind (run row27773Orientation.signs 32 0x52b6b5a6b2a6b296b2a596b4b593b362b2a1a281b490a6509650645063509540a6b9a9b6b29660a5a16596b4b194a083925390536182a352b052a621a321b590b490b190a950965064509150954086a5a265a065b264a0839053b492b062a352635261526052604285324251405192509540853053105210))).map Grid.toRows)
private def box27773_12_gram50_run0 : Option (Grid 12) := box27773_12_gram50_run0Rows.map Grid.ofRows
private theorem box27773_12_gram50_run0_eq : (box27773_12_gram48_right.bind (run row27773Orientation.signs 32 0x52b6b5a6b2a6b296b2a596b4b593b362b2a1a281b490a6509650645063509540a6b9a9b6b29660a5a16596b4b194a083925390536182a352b052a621a321b590b490b190a950965064509150954086a5a265a065b264a0839053b492b062a352635261526052604285324251405192509540853053105210)) = box27773_12_gram50_run0 := by decide +kernel

private def box27773_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram50_run0.bind (run row27773Orientation.signs 28 0x52b6b5a6b2a6b296b2a596b4b593b362b2a1a281b490a6509650645063509540a6b9a9b6b29660a5a16596b4b194a083925390536182a352))).map Grid.toRows)
private def box27773_12_gram50_run32 : Option (Grid 12) := box27773_12_gram50_run32Rows.map Grid.ofRows
private theorem box27773_12_gram50_run32_eq : (box27773_12_gram50_run0.bind (run row27773Orientation.signs 28 0x52b6b5a6b2a6b296b2a596b4b593b362b2a1a281b490a6509650645063509540a6b9a9b6b29660a5a16596b4b194a083925390536182a352)) = box27773_12_gram50_run32 := by decide +kernel

private theorem box27773_12_gram50_run : box27773_12_gram48_right.bind (run row27773Orientation.signs 60 0x52b6b5a6b2a6b296b2a596b4b593b362b2a1a281b490a6509650645063509540a6b9a9b6b29660a5a16596b4b194a083925390536182a352b052a621a321b590b490b190a950965064509150954086a5a265a065b264a0839053b492b062a352635261526052604285324251405192509540853053105210) = box27773_12_gram50_run32 :=
  run_from_eq row27773Orientation.signs 32 28 0x52b6b5a6b2a6b296b2a596b4b593b362b2a1a281b490a6509650645063509540a6b9a9b6b29660a5a16596b4b194a083925390536182a352b052a621a321b590b490b190a950965064509150954086a5a265a065b264a0839053b492b062a352635261526052604285324251405192509540853053105210 box27773_12_gram50_run0_eq (box27773_12_gram50_run32_eq)

def box27773_12_gram50 : Tree 12 := .close 60 0x52b6b5a6b2a6b296b2a596b4b593b362b2a1a281b490a6509650645063509540a6b9a9b6b29660a5a16596b4b194a083925390536182a352b052a621a321b590b490b190a950965064509150954086a5a265a065b264a0839053b492b062a352635261526052604285324251405192509540853053105210
private theorem box27773_12_gram50_checked : box27773_12_gram50.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram50_run (by decide +kernel)

def box27773_12_gram48 : Tree 12 := .split 10 0xa2b6b032a621a2b6b26490534051423143509540 0 5 (65962045938236) box27773_12_gram49 box27773_12_gram50
private theorem box27773_12_gram48_checked : box27773_12_gram48.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram48_run box27773_12_gram48_left_eq box27773_12_gram48_right_eq box27773_12_gram49_checked box27773_12_gram50_checked

def box27773_12_gram46 : Tree 12 := .split 55 0xa083a321a021a2b69053a3524031a62143509540a2b6b264a08390536042827180314031a621437281326132a2818271423143509540a28381328271a673905363727632813282714031a32143509540a475905363724372a3526352615275328132a781a2818271425153215210 0 5 (55230138382443) box27773_12_gram47 box27773_12_gram48
private theorem box27773_12_gram46_checked : box27773_12_gram46.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram46_run box27773_12_gram46_left_eq box27773_12_gram46_right_eq box27773_12_gram47_checked box27773_12_gram48_checked

private def box27773_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram45_right.bind (run row27773Orientation.signs 11 0x8132a781a28182719873975375328132827142515210))).map Grid.toRows)
private def box27773_12_gram51_run0 : Option (Grid 12) := box27773_12_gram51_run0Rows.map Grid.ofRows
private theorem box27773_12_gram51_run0_eq : (box27773_12_gram45_right.bind (run row27773Orientation.signs 11 0x8132a781a28182719873975375328132827142515210)) = box27773_12_gram51_run0 := by decide +kernel

private theorem box27773_12_gram51_run : box27773_12_gram45_right.bind (run row27773Orientation.signs 11 0x8132a781a28182719873975375328132827142515210) = box27773_12_gram51_run0 :=
  box27773_12_gram51_run0_eq

private def box27773_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram51_run0 0 0 0 5 (98157768605617) false).map Grid.toRows)
private def box27773_12_gram51_left : Option (Grid 12) := box27773_12_gram51_leftRows.map Grid.ofRows
private theorem box27773_12_gram51_left_eq : splitChild? row27773Orientation.signs box27773_12_gram51_run0 0 0 0 5 (98157768605617) false = box27773_12_gram51_left := by decide +kernel

private def box27773_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram51_run0 0 0 0 5 (98157768605617) true).map Grid.toRows)
private def box27773_12_gram51_right : Option (Grid 12) := box27773_12_gram51_rightRows.map Grid.ofRows
private theorem box27773_12_gram51_right_eq : splitChild? row27773Orientation.signs box27773_12_gram51_run0 0 0 0 5 (98157768605617) true = box27773_12_gram51_right := by decide +kernel

private def box27773_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram51_left.bind (run row27773Orientation.signs 13 0x9053a3219540a265b032a621b264905361524231532143505210))).map Grid.toRows)
private def box27773_12_gram52_run0 : Option (Grid 12) := box27773_12_gram52_run0Rows.map Grid.ofRows
private theorem box27773_12_gram52_run0_eq : (box27773_12_gram51_left.bind (run row27773Orientation.signs 13 0x9053a3219540a265b032a621b264905361524231532143505210)) = box27773_12_gram52_run0 := by decide +kernel

private theorem box27773_12_gram52_run : box27773_12_gram51_left.bind (run row27773Orientation.signs 13 0x9053a3219540a265b032a621b264905361524231532143505210) = box27773_12_gram52_run0 :=
  box27773_12_gram52_run0_eq

private def box27773_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram52_run0 0 0 0 5 (87425861049823) false).map Grid.toRows)
private def box27773_12_gram52_left : Option (Grid 12) := box27773_12_gram52_leftRows.map Grid.ofRows
private theorem box27773_12_gram52_left_eq : splitChild? row27773Orientation.signs box27773_12_gram52_run0 0 0 0 5 (87425861049823) false = box27773_12_gram52_left := by decide +kernel

private def box27773_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram52_run0 0 0 0 5 (87425861049823) true).map Grid.toRows)
private def box27773_12_gram52_right : Option (Grid 12) := box27773_12_gram52_rightRows.map Grid.ofRows
private theorem box27773_12_gram52_right_eq : splitChild? row27773Orientation.signs box27773_12_gram52_run0 0 0 0 5 (87425861049823) true = box27773_12_gram52_right := by decide +kernel

private def box27773_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram52_left.bind (run row27773Orientation.signs 32 0x98b6b8a5b5939853b362b342853282a18621b490965063504350a150615096409540b486847686a560a5a265a065b264a08386539053b062a3526352605263426042853240518431423143509540853053105210))).map Grid.toRows)
private def box27773_12_gram53_run0 : Option (Grid 12) := box27773_12_gram53_run0Rows.map Grid.ofRows
private theorem box27773_12_gram53_run0_eq : (box27773_12_gram52_left.bind (run row27773Orientation.signs 32 0x98b6b8a5b5939853b362b342853282a18621b490965063504350a150615096409540b486847686a560a5a265a065b264a08386539053b062a3526352605263426042853240518431423143509540853053105210)) = box27773_12_gram53_run0 := by decide +kernel

private def box27773_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram53_run0.bind (run row27773Orientation.signs 10 0x98b6b8a5b5939853b362b342853282a18621b490))).map Grid.toRows)
private def box27773_12_gram53_run32 : Option (Grid 12) := box27773_12_gram53_run32Rows.map Grid.ofRows
private theorem box27773_12_gram53_run32_eq : (box27773_12_gram53_run0.bind (run row27773Orientation.signs 10 0x98b6b8a5b5939853b362b342853282a18621b490)) = box27773_12_gram53_run32 := by decide +kernel

private theorem box27773_12_gram53_run : box27773_12_gram52_left.bind (run row27773Orientation.signs 42 0x98b6b8a5b5939853b362b342853282a18621b490965063504350a150615096409540b486847686a560a5a265a065b264a08386539053b062a3526352605263426042853240518431423143509540853053105210) = box27773_12_gram53_run32 :=
  run_from_eq row27773Orientation.signs 32 10 0x98b6b8a5b5939853b362b342853282a18621b490965063504350a150615096409540b486847686a560a5a265a065b264a08386539053b062a3526352605263426042853240518431423143509540853053105210 box27773_12_gram53_run0_eq (box27773_12_gram53_run32_eq)

def box27773_12_gram53 : Tree 12 := .close 42 0x98b6b8a5b5939853b362b342853282a18621b490965063504350a150615096409540b486847686a560a5a265a065b264a08386539053b062a3526352605263426042853240518431423143509540853053105210
private theorem box27773_12_gram53_checked : box27773_12_gram53.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram53_run (by decide +kernel)

private def box27773_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram52_right.bind (run row27773Orientation.signs 13 0xa083a382a35282a1a281a150a265a065a083a352605253105210))).map Grid.toRows)
private def box27773_12_gram54_run0 : Option (Grid 12) := box27773_12_gram54_run0Rows.map Grid.ofRows
private theorem box27773_12_gram54_run0_eq : (box27773_12_gram52_right.bind (run row27773Orientation.signs 13 0xa083a382a35282a1a281a150a265a065a083a352605253105210)) = box27773_12_gram54_run0 := by decide +kernel

private theorem box27773_12_gram54_run : box27773_12_gram52_right.bind (run row27773Orientation.signs 13 0xa083a382a35282a1a281a150a265a065a083a352605253105210) = box27773_12_gram54_run0 :=
  box27773_12_gram54_run0_eq

def box27773_12_gram54 : Tree 12 := .close 13 0xa083a382a35282a1a281a150a265a065a083a352605253105210
private theorem box27773_12_gram54_checked : box27773_12_gram54.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram54_run (by decide +kernel)

def box27773_12_gram52 : Tree 12 := .split 13 0x9053a3219540a265b032a621b264905361524231532143505210 0 5 (87425861049823) box27773_12_gram53 box27773_12_gram54
private theorem box27773_12_gram52_checked : box27773_12_gram52.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram52_run box27773_12_gram52_left_eq box27773_12_gram52_right_eq box27773_12_gram53_checked box27773_12_gram54_checked

private def box27773_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram51_right.bind (run row27773Orientation.signs 3 0x615240515210))).map Grid.toRows)
private def box27773_12_gram55_run0 : Option (Grid 12) := box27773_12_gram55_run0Rows.map Grid.ofRows
private theorem box27773_12_gram55_run0_eq : (box27773_12_gram51_right.bind (run row27773Orientation.signs 3 0x615240515210)) = box27773_12_gram55_run0 := by decide +kernel

private theorem box27773_12_gram55_run : box27773_12_gram51_right.bind (run row27773Orientation.signs 3 0x615240515210) = box27773_12_gram55_run0 :=
  box27773_12_gram55_run0_eq

private def box27773_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram55_run0 0 0 0 5 (108889676161410) false).map Grid.toRows)
private def box27773_12_gram55_left : Option (Grid 12) := box27773_12_gram55_leftRows.map Grid.ofRows
private theorem box27773_12_gram55_left_eq : splitChild? row27773Orientation.signs box27773_12_gram55_run0 0 0 0 5 (108889676161410) false = box27773_12_gram55_left := by decide +kernel

private def box27773_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram55_run0 0 0 0 5 (108889676161410) true).map Grid.toRows)
private def box27773_12_gram55_right : Option (Grid 12) := box27773_12_gram55_rightRows.map Grid.ofRows
private theorem box27773_12_gram55_right_eq : splitChild? row27773Orientation.signs box27773_12_gram55_run0 0 0 0 5 (108889676161410) true = box27773_12_gram55_right := by decide +kernel

private def box27773_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram55_left.bind (run row27773Orientation.signs 17 0xa083a382a35282a1a28182315210321021a8a175a265a06560527532a62153105210))).map Grid.toRows)
private def box27773_12_gram56_run0 : Option (Grid 12) := box27773_12_gram56_run0Rows.map Grid.ofRows
private theorem box27773_12_gram56_run0_eq : (box27773_12_gram55_left.bind (run row27773Orientation.signs 17 0xa083a382a35282a1a28182315210321021a8a175a265a06560527532a62153105210)) = box27773_12_gram56_run0 := by decide +kernel

private theorem box27773_12_gram56_run : box27773_12_gram55_left.bind (run row27773Orientation.signs 17 0xa083a382a35282a1a28182315210321021a8a175a265a06560527532a62153105210) = box27773_12_gram56_run0 :=
  box27773_12_gram56_run0_eq

def box27773_12_gram56 : Tree 12 := .close 17 0xa083a382a35282a1a28182315210321021a8a175a265a06560527532a62153105210
private theorem box27773_12_gram56_checked : box27773_12_gram56.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram56_run (by decide +kernel)

private def box27773_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram55_right.bind (run row27773Orientation.signs 23 0x6520528686a560a5a083a382853282a1a6218621a32186a5a175a2657543615260527532a6214350853053105210))).map Grid.toRows)
private def box27773_12_gram57_run0 : Option (Grid 12) := box27773_12_gram57_run0Rows.map Grid.ofRows
private theorem box27773_12_gram57_run0_eq : (box27773_12_gram55_right.bind (run row27773Orientation.signs 23 0x6520528686a560a5a083a382853282a1a6218621a32186a5a175a2657543615260527532a6214350853053105210)) = box27773_12_gram57_run0 := by decide +kernel

private theorem box27773_12_gram57_run : box27773_12_gram55_right.bind (run row27773Orientation.signs 23 0x6520528686a560a5a083a382853282a1a6218621a32186a5a175a2657543615260527532a6214350853053105210) = box27773_12_gram57_run0 :=
  box27773_12_gram57_run0_eq

def box27773_12_gram57 : Tree 12 := .close 23 0x6520528686a560a5a083a382853282a1a6218621a32186a5a175a2657543615260527532a6214350853053105210
private theorem box27773_12_gram57_checked : box27773_12_gram57.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram57_run (by decide +kernel)

def box27773_12_gram55 : Tree 12 := .split 3 0x615240515210 0 5 (108889676161410) box27773_12_gram56 box27773_12_gram57
private theorem box27773_12_gram55_checked : box27773_12_gram55.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram55_run box27773_12_gram55_left_eq box27773_12_gram55_right_eq box27773_12_gram56_checked box27773_12_gram57_checked

def box27773_12_gram51 : Tree 12 := .split 11 0x8132a781a28182719873975375328132827142515210 0 5 (98157768605617) box27773_12_gram52 box27773_12_gram55
private theorem box27773_12_gram51_checked : box27773_12_gram51.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram51_run box27773_12_gram51_left_eq box27773_12_gram51_right_eq box27773_12_gram52_checked box27773_12_gram55_checked

def box27773_12_gram45 : Tree 12 := .split 22 0x81327132827182317321502121303210213032108032213032102130321021303210a2878231213063203210 0 5 (76693953494030) box27773_12_gram46 box27773_12_gram51
theorem box27773_12_gram45_checked : box27773_12_gram45.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram45_run box27773_12_gram45_left_eq box27773_12_gram45_right_eq box27773_12_gram46_checked box27773_12_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

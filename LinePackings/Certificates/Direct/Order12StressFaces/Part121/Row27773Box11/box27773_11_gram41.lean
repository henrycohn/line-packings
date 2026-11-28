module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.Bounds

/-! # Gram checks for row 27773 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram1_right.bind (run row27773Orientation.signs 20 0x8132713282718231732121303210802121303210a28382312130321021303210a371732121303210))).map Grid.toRows)
private def box27773_11_gram41_run0 : Option (Grid 12) := box27773_11_gram41_run0Rows.map Grid.ofRows
private theorem box27773_11_gram41_run0_eq : (box27773_11_gram1_right.bind (run row27773Orientation.signs 20 0x8132713282718231732121303210802121303210a28382312130321021303210a371732121303210)) = box27773_11_gram41_run0 := by decide +kernel

private theorem box27773_11_gram41_run : box27773_11_gram1_right.bind (run row27773Orientation.signs 20 0x8132713282718231732121303210802121303210a28382312130321021303210a371732121303210) = box27773_11_gram41_run0 :=
  box27773_11_gram41_run0_eq

private def box27773_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram41_run0 0 0 0 5 (75701416390515) false).map Grid.toRows)
private def box27773_11_gram41_left : Option (Grid 12) := box27773_11_gram41_leftRows.map Grid.ofRows
private theorem box27773_11_gram41_left_eq : splitChild? row27773Orientation.signs box27773_11_gram41_run0 0 0 0 5 (75701416390515) false = box27773_11_gram41_left := by decide +kernel

private def box27773_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram41_run0 0 0 0 5 (75701416390515) true).map Grid.toRows)
private def box27773_11_gram41_right : Option (Grid 12) := box27773_11_gram41_rightRows.map Grid.ofRows
private theorem box27773_11_gram41_right_eq : splitChild? row27773Orientation.signs box27773_11_gram41_run0 0 0 0 5 (75701416390515) true = box27773_11_gram41_right := by decide +kernel

private def box27773_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram41_left.bind (run row27773Orientation.signs 32 0x40314350a283a08390536132a281827180314031a67363724372a35276328132a2818271a32143509540a475b264a28390536372a3526352615275328132a781a28182714251a05153215210))).map Grid.toRows)
private def box27773_11_gram42_run0 : Option (Grid 12) := box27773_11_gram42_run0Rows.map Grid.ofRows
private theorem box27773_11_gram42_run0_eq : (box27773_11_gram41_left.bind (run row27773Orientation.signs 32 0x40314350a283a08390536132a281827180314031a67363724372a35276328132a2818271a32143509540a475b264a28390536372a3526352615275328132a781a28182714251a05153215210)) = box27773_11_gram42_run0 := by decide +kernel

private def box27773_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram42_run0.bind (run row27773Orientation.signs 6 0x40314350a283a08390536132))).map Grid.toRows)
private def box27773_11_gram42_run32 : Option (Grid 12) := box27773_11_gram42_run32Rows.map Grid.ofRows
private theorem box27773_11_gram42_run32_eq : (box27773_11_gram42_run0.bind (run row27773Orientation.signs 6 0x40314350a283a08390536132)) = box27773_11_gram42_run32 := by decide +kernel

private theorem box27773_11_gram42_run : box27773_11_gram41_left.bind (run row27773Orientation.signs 38 0x40314350a283a08390536132a281827180314031a67363724372a35276328132a2818271a32143509540a475b264a28390536372a3526352615275328132a781a28182714251a05153215210) = box27773_11_gram42_run32 :=
  run_from_eq row27773Orientation.signs 32 6 0x40314350a283a08390536132a281827180314031a67363724372a35276328132a2818271a32143509540a475b264a28390536372a3526352615275328132a781a28182714251a05153215210 box27773_11_gram42_run0_eq (box27773_11_gram42_run32_eq)

private def box27773_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram42_run32 0 0 0 5 (54090823849655) false).map Grid.toRows)
private def box27773_11_gram42_left : Option (Grid 12) := box27773_11_gram42_leftRows.map Grid.ofRows
private theorem box27773_11_gram42_left_eq : splitChild? row27773Orientation.signs box27773_11_gram42_run32 0 0 0 5 (54090823849655) false = box27773_11_gram42_left := by decide +kernel

private def box27773_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram42_run32 0 0 0 5 (54090823849655) true).map Grid.toRows)
private def box27773_11_gram42_right : Option (Grid 12) := box27773_11_gram42_rightRows.map Grid.ofRows
private theorem box27773_11_gram42_right_eq : splitChild? row27773Orientation.signs box27773_11_gram42_run32 0 0 0 5 (54090823849655) true = box27773_11_gram42_right := by decide +kernel

private def box27773_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram42_left.bind (run row27773Orientation.signs 32 0xa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5b495a265b1657154b593b193a083a6739753915390534372b362a35263526052853275324251a0514051a341534140315021a45043509150954085305210))).map Grid.toRows)
private def box27773_11_gram43_run0 : Option (Grid 12) := box27773_11_gram43_run0Rows.map Grid.ofRows
private theorem box27773_11_gram43_run0_eq : (box27773_11_gram42_left.bind (run row27773Orientation.signs 32 0xa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5b495a265b1657154b593b193a083a6739753915390534372b362a35263526052853275324251a0514051a341534140315021a45043509150954085305210)) = box27773_11_gram43_run0 := by decide +kernel

private def box27773_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram43_run0.bind (run row27773Orientation.signs 32 0xa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5))).map Grid.toRows)
private def box27773_11_gram43_run32 : Option (Grid 12) := box27773_11_gram43_run32Rows.map Grid.ofRows
private theorem box27773_11_gram43_run32_eq : (box27773_11_gram43_run0.bind (run row27773Orientation.signs 32 0xa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5)) = box27773_11_gram43_run32 := by decide +kernel

private def box27773_11_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram43_run32.bind (run row27773Orientation.signs 3 0xa6b996b8a9b6))).map Grid.toRows)
private def box27773_11_gram43_run64 : Option (Grid 12) := box27773_11_gram43_run64Rows.map Grid.ofRows
private theorem box27773_11_gram43_run64_eq : (box27773_11_gram43_run32.bind (run row27773Orientation.signs 3 0xa6b996b8a9b6)) = box27773_11_gram43_run64 := by decide +kernel

private theorem box27773_11_gram43_run : box27773_11_gram42_left.bind (run row27773Orientation.signs 67 0xa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5b495a265b1657154b593b193a083a6739753915390534372b362a35263526052853275324251a0514051a341534140315021a45043509150954085305210) = box27773_11_gram43_run64 :=
  run_from_eq row27773Orientation.signs 32 35 0xa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5b495a265b1657154b593b193a083a6739753915390534372b362a35263526052853275324251a0514051a341534140315021a45043509150954085305210 box27773_11_gram43_run0_eq (run_from_eq row27773Orientation.signs 32 3 0xa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5 box27773_11_gram43_run32_eq (box27773_11_gram43_run64_eq))

def box27773_11_gram43 : Tree 12 := .close 67 0xa6b996b8a9b6b8a586a5a684b574b893b59398539653b79286726372b36298526352763285327532b7a1a78184718271534184317321a9509650a450435092509540853086a5b2a5b495a265b1657154b593b193a083a6739753915390534372b362a35263526052853275324251a0514051a341534140315021a45043509150954085305210
private theorem box27773_11_gram43_checked : box27773_11_gram43.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram43_run (by decide +kernel)

private def box27773_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram42_right.bind (run row27773Orientation.signs 15 0xa2b697539053a621a3219540a2b69053b032a6219540b264405142314350))).map Grid.toRows)
private def box27773_11_gram44_run0 : Option (Grid 12) := box27773_11_gram44_run0Rows.map Grid.ofRows
private theorem box27773_11_gram44_run0_eq : (box27773_11_gram42_right.bind (run row27773Orientation.signs 15 0xa2b697539053a621a3219540a2b69053b032a6219540b264405142314350)) = box27773_11_gram44_run0 := by decide +kernel

private theorem box27773_11_gram44_run : box27773_11_gram42_right.bind (run row27773Orientation.signs 15 0xa2b697539053a621a3219540a2b69053b032a6219540b264405142314350) = box27773_11_gram44_run0 :=
  box27773_11_gram44_run0_eq

private def box27773_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram44_run0 0 0 0 5 (64896120120085) false).map Grid.toRows)
private def box27773_11_gram44_left : Option (Grid 12) := box27773_11_gram44_leftRows.map Grid.ofRows
private theorem box27773_11_gram44_left_eq : splitChild? row27773Orientation.signs box27773_11_gram44_run0 0 0 0 5 (64896120120085) false = box27773_11_gram44_left := by decide +kernel

private def box27773_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram44_run0 0 0 0 5 (64896120120085) true).map Grid.toRows)
private def box27773_11_gram44_right : Option (Grid 12) := box27773_11_gram44_rightRows.map Grid.ofRows
private theorem box27773_11_gram44_right_eq : splitChild? row27773Orientation.signs box27773_11_gram44_run0 0 0 0 5 (64896120120085) true = box27773_11_gram44_right := by decide +kernel

private def box27773_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram44_left.bind (run row27773Orientation.signs 32 0xa283a26363a26372a362a3527632a281823173216350a2503250a150a6b9a0b9a9b652b6b2a560a5b06596b4b593a08390536372b362a352b0528132b490a950a65096506350325095405210a2b6b2a560a5b495b065a065a684b593a0839053867263726072b362a3527632a2818271a3418431a450435095402130a2b6b37686a560a5a065b2647054a08390536053b7926372a35263527632853275328132a28140518231423173214350925032509540853053105210))).map Grid.toRows)
private def box27773_11_gram45_run0 : Option (Grid 12) := box27773_11_gram45_run0Rows.map Grid.ofRows
private theorem box27773_11_gram45_run0_eq : (box27773_11_gram44_left.bind (run row27773Orientation.signs 32 0xa283a26363a26372a362a3527632a281823173216350a2503250a150a6b9a0b9a9b652b6b2a560a5b06596b4b593a08390536372b362a352b0528132b490a950a65096506350325095405210a2b6b2a560a5b495b065a065a684b593a0839053867263726072b362a3527632a2818271a3418431a450435095402130a2b6b37686a560a5a065b2647054a08390536053b7926372a35263527632853275328132a28140518231423173214350925032509540853053105210)) = box27773_11_gram45_run0 := by decide +kernel

private def box27773_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram45_run0.bind (run row27773Orientation.signs 32 0xa283a26363a26372a362a3527632a281823173216350a2503250a150a6b9a0b9a9b652b6b2a560a5b06596b4b593a08390536372b362a352b0528132b490a950a65096506350325095405210a2b6b2a560a5b495b065a065a684b593a0839053867263726072b362a3527632a2818271a3418431a4504350))).map Grid.toRows)
private def box27773_11_gram45_run32 : Option (Grid 12) := box27773_11_gram45_run32Rows.map Grid.ofRows
private theorem box27773_11_gram45_run32_eq : (box27773_11_gram45_run0.bind (run row27773Orientation.signs 32 0xa283a26363a26372a362a3527632a281823173216350a2503250a150a6b9a0b9a9b652b6b2a560a5b06596b4b593a08390536372b362a352b0528132b490a950a65096506350325095405210a2b6b2a560a5b495b065a065a684b593a0839053867263726072b362a3527632a2818271a3418431a4504350)) = box27773_11_gram45_run32 := by decide +kernel

private def box27773_11_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram45_run32.bind (run row27773Orientation.signs 28 0xa283a26363a26372a362a3527632a281823173216350a2503250a150a6b9a0b9a9b652b6b2a560a5b06596b4b593a08390536372b362a352))).map Grid.toRows)
private def box27773_11_gram45_run64 : Option (Grid 12) := box27773_11_gram45_run64Rows.map Grid.ofRows
private theorem box27773_11_gram45_run64_eq : (box27773_11_gram45_run32.bind (run row27773Orientation.signs 28 0xa283a26363a26372a362a3527632a281823173216350a2503250a150a6b9a0b9a9b652b6b2a560a5b06596b4b593a08390536372b362a352)) = box27773_11_gram45_run64 := by decide +kernel

private theorem box27773_11_gram45_run : box27773_11_gram44_left.bind (run row27773Orientation.signs 92 0xa283a26363a26372a362a3527632a281823173216350a2503250a150a6b9a0b9a9b652b6b2a560a5b06596b4b593a08390536372b362a352b0528132b490a950a65096506350325095405210a2b6b2a560a5b495b065a065a684b593a0839053867263726072b362a3527632a2818271a3418431a450435095402130a2b6b37686a560a5a065b2647054a08390536053b7926372a35263527632853275328132a28140518231423173214350925032509540853053105210) = box27773_11_gram45_run64 :=
  run_from_eq row27773Orientation.signs 32 60 0xa283a26363a26372a362a3527632a281823173216350a2503250a150a6b9a0b9a9b652b6b2a560a5b06596b4b593a08390536372b362a352b0528132b490a950a65096506350325095405210a2b6b2a560a5b495b065a065a684b593a0839053867263726072b362a3527632a2818271a3418431a450435095402130a2b6b37686a560a5a065b2647054a08390536053b7926372a35263527632853275328132a28140518231423173214350925032509540853053105210 box27773_11_gram45_run0_eq (run_from_eq row27773Orientation.signs 32 28 0xa283a26363a26372a362a3527632a281823173216350a2503250a150a6b9a0b9a9b652b6b2a560a5b06596b4b593a08390536372b362a352b0528132b490a950a65096506350325095405210a2b6b2a560a5b495b065a065a684b593a0839053867263726072b362a3527632a2818271a3418431a4504350 box27773_11_gram45_run32_eq (box27773_11_gram45_run64_eq))

def box27773_11_gram45 : Tree 12 := .close 92 0xa283a26363a26372a362a3527632a281823173216350a2503250a150a6b9a0b9a9b652b6b2a560a5b06596b4b593a08390536372b362a352b0528132b490a950a65096506350325095405210a2b6b2a560a5b495b065a065a684b593a0839053867263726072b362a3527632a2818271a3418431a450435095402130a2b6b37686a560a5a065b2647054a08390536053b7926372a35263527632853275328132a28140518231423173214350925032509540853053105210
private theorem box27773_11_gram45_checked : box27773_11_gram45.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram45_run (by decide +kernel)

private def box27773_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram44_right.bind (run row27773Orientation.signs 30 0x64a0a450a6b9a9b696b4a083a352a621a321b490a950965064506150954060a5a265a065a0839053b492b062a3526152605240519250954053105210))).map Grid.toRows)
private def box27773_11_gram46_run0 : Option (Grid 12) := box27773_11_gram46_run0Rows.map Grid.ofRows
private theorem box27773_11_gram46_run0_eq : (box27773_11_gram44_right.bind (run row27773Orientation.signs 30 0x64a0a450a6b9a9b696b4a083a352a621a321b490a950965064506150954060a5a265a065a0839053b492b062a3526152605240519250954053105210)) = box27773_11_gram46_run0 := by decide +kernel

private theorem box27773_11_gram46_run : box27773_11_gram44_right.bind (run row27773Orientation.signs 30 0x64a0a450a6b9a9b696b4a083a352a621a321b490a950965064506150954060a5a265a065a0839053b492b062a3526152605240519250954053105210) = box27773_11_gram46_run0 :=
  box27773_11_gram46_run0_eq

def box27773_11_gram46 : Tree 12 := .close 30 0x64a0a450a6b9a9b696b4a083a352a621a321b490a950965064506150954060a5a265a065a0839053b492b062a3526152605240519250954053105210
private theorem box27773_11_gram46_checked : box27773_11_gram46.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram46_run (by decide +kernel)

def box27773_11_gram44 : Tree 12 := .split 15 0xa2b697539053a621a3219540a2b69053b032a6219540b264405142314350 0 5 (64896120120085) box27773_11_gram45 box27773_11_gram46
private theorem box27773_11_gram44_checked : box27773_11_gram44.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram44_run box27773_11_gram44_left_eq box27773_11_gram44_right_eq box27773_11_gram45_checked box27773_11_gram46_checked

def box27773_11_gram42 : Tree 12 := .split 38 0x40314350a283a08390536132a281827180314031a67363724372a35276328132a2818271a32143509540a475b264a28390536372a3526352615275328132a781a28182714251a05153215210 0 5 (54090823849655) box27773_11_gram43 box27773_11_gram44
private theorem box27773_11_gram42_checked : box27773_11_gram42.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram42_run box27773_11_gram42_left_eq box27773_11_gram42_right_eq box27773_11_gram43_checked box27773_11_gram44_checked

private def box27773_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram41_right.bind (run row27773Orientation.signs 1 0xa281))).map Grid.toRows)
private def box27773_11_gram47_run0 : Option (Grid 12) := box27773_11_gram47_run0Rows.map Grid.ofRows
private theorem box27773_11_gram47_run0_eq : (box27773_11_gram41_right.bind (run row27773Orientation.signs 1 0xa281)) = box27773_11_gram47_run0 := by decide +kernel

private theorem box27773_11_gram47_run : box27773_11_gram41_right.bind (run row27773Orientation.signs 1 0xa281) = box27773_11_gram47_run0 :=
  box27773_11_gram47_run0_eq

private def box27773_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram47_run0 0 0 0 5 (97312008931374) false).map Grid.toRows)
private def box27773_11_gram47_left : Option (Grid 12) := box27773_11_gram47_leftRows.map Grid.ofRows
private theorem box27773_11_gram47_left_eq : splitChild? row27773Orientation.signs box27773_11_gram47_run0 0 0 0 5 (97312008931374) false = box27773_11_gram47_left := by decide +kernel

private def box27773_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram47_run0 0 0 0 5 (97312008931374) true).map Grid.toRows)
private def box27773_11_gram47_right : Option (Grid 12) := box27773_11_gram47_rightRows.map Grid.ofRows
private theorem box27773_11_gram47_right_eq : splitChild? row27773Orientation.signs box27773_11_gram47_run0 0 0 0 5 (97312008931374) true = box27773_11_gram47_right := by decide +kernel

private def box27773_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram47_left.bind (run row27773Orientation.signs 18 0x964060a5a0839053a621a3219540a265a0659053a6219540a26561526052405153105210))).map Grid.toRows)
private def box27773_11_gram48_run0 : Option (Grid 12) := box27773_11_gram48_run0Rows.map Grid.ofRows
private theorem box27773_11_gram48_run0_eq : (box27773_11_gram47_left.bind (run row27773Orientation.signs 18 0x964060a5a0839053a621a3219540a265a0659053a6219540a26561526052405153105210)) = box27773_11_gram48_run0 := by decide +kernel

private theorem box27773_11_gram48_run : box27773_11_gram47_left.bind (run row27773Orientation.signs 18 0x964060a5a0839053a621a3219540a265a0659053a6219540a26561526052405153105210) = box27773_11_gram48_run0 :=
  box27773_11_gram48_run0_eq

private def box27773_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram48_run0 0 0 0 5 (86506712660944) false).map Grid.toRows)
private def box27773_11_gram48_left : Option (Grid 12) := box27773_11_gram48_leftRows.map Grid.ofRows
private theorem box27773_11_gram48_left_eq : splitChild? row27773Orientation.signs box27773_11_gram48_run0 0 0 0 5 (86506712660944) false = box27773_11_gram48_left := by decide +kernel

private def box27773_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram48_run0 0 0 0 5 (86506712660944) true).map Grid.toRows)
private def box27773_11_gram48_right : Option (Grid 12) := box27773_11_gram48_rightRows.map Grid.ofRows
private theorem box27773_11_gram48_right_eq : splitChild? row27773Orientation.signs box27773_11_gram48_run0 0 0 0 5 (86506712660944) true = box27773_11_gram48_right := by decide +kernel

private def box27773_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram48_left.bind (run row27773Orientation.signs 19 0xa162a281a1506150a6b9a9b660a5a265a065a083a652a3526052a950a6509650954053105210))).map Grid.toRows)
private def box27773_11_gram49_run0 : Option (Grid 12) := box27773_11_gram49_run0Rows.map Grid.ofRows
private theorem box27773_11_gram49_run0_eq : (box27773_11_gram48_left.bind (run row27773Orientation.signs 19 0xa162a281a1506150a6b9a9b660a5a265a065a083a652a3526052a950a6509650954053105210)) = box27773_11_gram49_run0 := by decide +kernel

private theorem box27773_11_gram49_run : box27773_11_gram48_left.bind (run row27773Orientation.signs 19 0xa162a281a1506150a6b9a9b660a5a265a065a083a652a3526052a950a6509650954053105210) = box27773_11_gram49_run0 :=
  box27773_11_gram49_run0_eq

def box27773_11_gram49 : Tree 12 := .close 19 0xa162a281a1506150a6b9a9b660a5a265a065a083a652a3526052a950a6509650954053105210
private theorem box27773_11_gram49_checked : box27773_11_gram49.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram49_run (by decide +kernel)

private def box27773_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram48_right.bind (run row27773Orientation.signs 15 0xa182a16282a1a281a1506150612060a5a265a065a083a352605253105210))).map Grid.toRows)
private def box27773_11_gram50_run0 : Option (Grid 12) := box27773_11_gram50_run0Rows.map Grid.ofRows
private theorem box27773_11_gram50_run0_eq : (box27773_11_gram48_right.bind (run row27773Orientation.signs 15 0xa182a16282a1a281a1506150612060a5a265a065a083a352605253105210)) = box27773_11_gram50_run0 := by decide +kernel

private theorem box27773_11_gram50_run : box27773_11_gram48_right.bind (run row27773Orientation.signs 15 0xa182a16282a1a281a1506150612060a5a265a065a083a352605253105210) = box27773_11_gram50_run0 :=
  box27773_11_gram50_run0_eq

def box27773_11_gram50 : Tree 12 := .close 15 0xa182a16282a1a281a1506150612060a5a265a065a083a352605253105210
private theorem box27773_11_gram50_checked : box27773_11_gram50.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram50_run (by decide +kernel)

def box27773_11_gram48 : Tree 12 := .split 18 0x964060a5a0839053a621a3219540a265a0659053a6219540a26561526052405153105210 0 5 (86506712660944) box27773_11_gram49 box27773_11_gram50
private theorem box27773_11_gram48_checked : box27773_11_gram48.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram48_run box27773_11_gram48_left_eq box27773_11_gram48_right_eq box27773_11_gram49_checked box27773_11_gram50_checked

private def box27773_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram47_right.bind (run row27773Orientation.signs 20 0x60a5a083a732a621a321a38282a1a281813282a1a321a265a065a621615260526042425140515210))).map Grid.toRows)
private def box27773_11_gram51_run0 : Option (Grid 12) := box27773_11_gram51_run0Rows.map Grid.ofRows
private theorem box27773_11_gram51_run0_eq : (box27773_11_gram47_right.bind (run row27773Orientation.signs 20 0x60a5a083a732a621a321a38282a1a281813282a1a321a265a065a621615260526042425140515210)) = box27773_11_gram51_run0 := by decide +kernel

private theorem box27773_11_gram51_run : box27773_11_gram47_right.bind (run row27773Orientation.signs 20 0x60a5a083a732a621a321a38282a1a281813282a1a321a265a065a621615260526042425140515210) = box27773_11_gram51_run0 :=
  box27773_11_gram51_run0_eq

private def box27773_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram51_run0 0 0 0 5 (108117305201804) false).map Grid.toRows)
private def box27773_11_gram51_left : Option (Grid 12) := box27773_11_gram51_leftRows.map Grid.ofRows
private theorem box27773_11_gram51_left_eq : splitChild? row27773Orientation.signs box27773_11_gram51_run0 0 0 0 5 (108117305201804) false = box27773_11_gram51_left := by decide +kernel

private def box27773_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram51_run0 0 0 0 5 (108117305201804) true).map Grid.toRows)
private def box27773_11_gram51_right : Option (Grid 12) := box27773_11_gram51_rightRows.map Grid.ofRows
private theorem box27773_11_gram51_right_eq : splitChild? row27773Orientation.signs box27773_11_gram51_run0 0 0 0 5 (108117305201804) true = box27773_11_gram51_right := by decide +kernel

private def box27773_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram51_left.bind (run row27773Orientation.signs 8 0x21a8a175a2657532a781a15053105210))).map Grid.toRows)
private def box27773_11_gram52_run0 : Option (Grid 12) := box27773_11_gram52_run0Rows.map Grid.ofRows
private theorem box27773_11_gram52_run0_eq : (box27773_11_gram51_left.bind (run row27773Orientation.signs 8 0x21a8a175a2657532a781a15053105210)) = box27773_11_gram52_run0 := by decide +kernel

private theorem box27773_11_gram52_run : box27773_11_gram51_left.bind (run row27773Orientation.signs 8 0x21a8a175a2657532a781a15053105210) = box27773_11_gram52_run0 :=
  box27773_11_gram52_run0_eq

def box27773_11_gram52 : Tree 12 := .close 8 0x21a8a175a2657532a781a15053105210
private theorem box27773_11_gram52_checked : box27773_11_gram52.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram52_run (by decide +kernel)

private def box27773_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram51_right.bind (run row27773Orientation.signs 14 0x734070a8a06570949753905380536052853275324051435053105210))).map Grid.toRows)
private def box27773_11_gram53_run0 : Option (Grid 12) := box27773_11_gram53_run0Rows.map Grid.ofRows
private theorem box27773_11_gram53_run0_eq : (box27773_11_gram51_right.bind (run row27773Orientation.signs 14 0x734070a8a06570949753905380536052853275324051435053105210)) = box27773_11_gram53_run0 := by decide +kernel

private theorem box27773_11_gram53_run : box27773_11_gram51_right.bind (run row27773Orientation.signs 14 0x734070a8a06570949753905380536052853275324051435053105210) = box27773_11_gram53_run0 :=
  box27773_11_gram53_run0_eq

def box27773_11_gram53 : Tree 12 := .close 14 0x734070a8a06570949753905380536052853275324051435053105210
private theorem box27773_11_gram53_checked : box27773_11_gram53.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram53_run (by decide +kernel)

def box27773_11_gram51 : Tree 12 := .split 20 0x60a5a083a732a621a321a38282a1a281813282a1a321a265a065a621615260526042425140515210 0 5 (108117305201804) box27773_11_gram52 box27773_11_gram53
private theorem box27773_11_gram51_checked : box27773_11_gram51.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram51_run box27773_11_gram51_left_eq box27773_11_gram51_right_eq box27773_11_gram52_checked box27773_11_gram53_checked

def box27773_11_gram47 : Tree 12 := .split 1 0xa281 0 5 (97312008931374) box27773_11_gram48 box27773_11_gram51
private theorem box27773_11_gram47_checked : box27773_11_gram47.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram47_run box27773_11_gram47_left_eq box27773_11_gram47_right_eq box27773_11_gram48_checked box27773_11_gram51_checked

def box27773_11_gram41 : Tree 12 := .split 20 0x8132713282718231732121303210802121303210a28382312130321021303210a371732121303210 0 5 (75701416390515) box27773_11_gram42 box27773_11_gram47
theorem box27773_11_gram41_checked : box27773_11_gram41.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram41_run box27773_11_gram41_left_eq box27773_11_gram41_right_eq box27773_11_gram42_checked box27773_11_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

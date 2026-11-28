module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds

/-! # Gram checks for row 27773 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram1_right.bind (run row27773Orientation.signs 19 0x713282317321213032102130321081322130321021303210a287764280328271823121303210))).map Grid.toRows)
private def box27773_10_gram37_run0 : Option (Grid 12) := box27773_10_gram37_run0Rows.map Grid.ofRows
private theorem box27773_10_gram37_run0_eq : (box27773_10_gram1_right.bind (run row27773Orientation.signs 19 0x713282317321213032102130321081322130321021303210a287764280328271823121303210)) = box27773_10_gram37_run0 := by decide +kernel

private theorem box27773_10_gram37_run : box27773_10_gram1_right.bind (run row27773Orientation.signs 19 0x713282317321213032102130321081322130321021303210a287764280328271823121303210) = box27773_10_gram37_run0 :=
  box27773_10_gram37_run0_eq

private def box27773_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram37_run0 0 0 0 5 (74709560237102) false).map Grid.toRows)
private def box27773_10_gram37_left : Option (Grid 12) := box27773_10_gram37_leftRows.map Grid.ofRows
private theorem box27773_10_gram37_left_eq : splitChild? row27773Orientation.signs box27773_10_gram37_run0 0 0 0 5 (74709560237102) false = box27773_10_gram37_left := by decide +kernel

private def box27773_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram37_run0 0 0 0 5 (74709560237102) true).map Grid.toRows)
private def box27773_10_gram37_right : Option (Grid 12) := box27773_10_gram37_rightRows.map Grid.ofRows
private theorem box27773_10_gram37_right_eq : splitChild? row27773Orientation.signs box27773_10_gram37_run0 0 0 0 5 (74709560237102) true = box27773_10_gram37_right := by decide +kernel

private def box27773_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram37_left.bind (run row27773Orientation.signs 19 0xa673a352763261328031a475a265b264637243726352615275328132a781a281425153215210))).map Grid.toRows)
private def box27773_10_gram38_run0 : Option (Grid 12) := box27773_10_gram38_run0Rows.map Grid.ofRows
private theorem box27773_10_gram38_run0_eq : (box27773_10_gram37_left.bind (run row27773Orientation.signs 19 0xa673a352763261328031a475a265b264637243726352615275328132a781a281425153215210)) = box27773_10_gram38_run0 := by decide +kernel

private theorem box27773_10_gram38_run : box27773_10_gram37_left.bind (run row27773Orientation.signs 19 0xa673a352763261328031a475a265b264637243726352615275328132a781a281425153215210) = box27773_10_gram38_run0 :=
  box27773_10_gram38_run0_eq

private def box27773_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram38_run0 0 0 0 5 (52951875726874) false).map Grid.toRows)
private def box27773_10_gram38_left : Option (Grid 12) := box27773_10_gram38_leftRows.map Grid.ofRows
private theorem box27773_10_gram38_left_eq : splitChild? row27773Orientation.signs box27773_10_gram38_run0 0 0 0 5 (52951875726874) false = box27773_10_gram38_left := by decide +kernel

private def box27773_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram38_run0 0 0 0 5 (52951875726874) true).map Grid.toRows)
private def box27773_10_gram38_right : Option (Grid 12) := box27773_10_gram38_rightRows.map Grid.ofRows
private theorem box27773_10_gram38_right_eq : splitChild? row27773Orientation.signs box27773_10_gram38_run0 0 0 0 5 (52951875726874) true = box27773_10_gram38_right := by decide +kernel

private def box27773_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram38_left.bind (run row27773Orientation.signs 31 0x50b6b0a5b593b093a0836072b362a352b052a051534143509540a2b6b2a5a2657054b59390534372b36263527532425140514031a6215021435095405210))).map Grid.toRows)
private def box27773_10_gram39_run0 : Option (Grid 12) := box27773_10_gram39_run0Rows.map Grid.ofRows
private theorem box27773_10_gram39_run0_eq : (box27773_10_gram38_left.bind (run row27773Orientation.signs 31 0x50b6b0a5b593b093a0836072b362a352b052a051534143509540a2b6b2a5a2657054b59390534372b36263527532425140514031a6215021435095405210)) = box27773_10_gram39_run0 := by decide +kernel

private theorem box27773_10_gram39_run : box27773_10_gram38_left.bind (run row27773Orientation.signs 31 0x50b6b0a5b593b093a0836072b362a352b052a051534143509540a2b6b2a5a2657054b59390534372b36263527532425140514031a6215021435095405210) = box27773_10_gram39_run0 :=
  box27773_10_gram39_run0_eq

def box27773_10_gram39 : Tree 12 := .close 31 0x50b6b0a5b593b093a0836072b362a352b052a051534143509540a2b6b2a5a2657054b59390534372b36263527532425140514031a6215021435095405210
private theorem box27773_10_gram39_checked : box27773_10_gram39.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram39_run (by decide +kernel)

private def box27773_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram38_right.bind (run row27773Orientation.signs 14 0xa2b6a08397539053a621a3219540a2b69053a621b264423140314350))).map Grid.toRows)
private def box27773_10_gram40_run0 : Option (Grid 12) := box27773_10_gram40_run0Rows.map Grid.ofRows
private theorem box27773_10_gram40_run0_eq : (box27773_10_gram38_right.bind (run row27773Orientation.signs 14 0xa2b6a08397539053a621a3219540a2b69053a621b264423140314350)) = box27773_10_gram40_run0 := by decide +kernel

private theorem box27773_10_gram40_run : box27773_10_gram38_right.bind (run row27773Orientation.signs 14 0xa2b6a08397539053a621a3219540a2b69053a621b264423140314350) = box27773_10_gram40_run0 :=
  box27773_10_gram40_run0_eq

private def box27773_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram40_run0 0 0 0 5 (63830717981988) false).map Grid.toRows)
private def box27773_10_gram40_left : Option (Grid 12) := box27773_10_gram40_leftRows.map Grid.ofRows
private theorem box27773_10_gram40_left_eq : splitChild? row27773Orientation.signs box27773_10_gram40_run0 0 0 0 5 (63830717981988) false = box27773_10_gram40_left := by decide +kernel

private def box27773_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram40_run0 0 0 0 5 (63830717981988) true).map Grid.toRows)
private def box27773_10_gram40_right : Option (Grid 12) := box27773_10_gram40_rightRows.map Grid.ofRows
private theorem box27773_10_gram40_right_eq : splitChild? row27773Orientation.signs box27773_10_gram40_run0 0 0 0 5 (63830717981988) true = box27773_10_gram40_right := by decide +kernel

private def box27773_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram40_left.bind (run row27773Orientation.signs 32 0xa0b9b0a5b065b593a0839053b362a352b052a950635095405210a2b6b2a560a5a065a684b593a083905386726072b3627632a3418431a4506350435095402130a2b6b37686a560a5a065b2647054a08390536053b7926372a35263527532a2814051823142314350925032509540853053105210))).map Grid.toRows)
private def box27773_10_gram41_run0 : Option (Grid 12) := box27773_10_gram41_run0Rows.map Grid.ofRows
private theorem box27773_10_gram41_run0_eq : (box27773_10_gram40_left.bind (run row27773Orientation.signs 32 0xa0b9b0a5b065b593a0839053b362a352b052a950635095405210a2b6b2a560a5a065a684b593a083905386726072b3627632a3418431a4506350435095402130a2b6b37686a560a5a065b2647054a08390536053b7926372a35263527532a2814051823142314350925032509540853053105210)) = box27773_10_gram41_run0 := by decide +kernel

private def box27773_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram41_run0.bind (run row27773Orientation.signs 26 0xa0b9b0a5b065b593a0839053b362a352b052a950635095405210a2b6b2a560a5a065a684b593a083905386726072b3627632a341))).map Grid.toRows)
private def box27773_10_gram41_run32 : Option (Grid 12) := box27773_10_gram41_run32Rows.map Grid.ofRows
private theorem box27773_10_gram41_run32_eq : (box27773_10_gram41_run0.bind (run row27773Orientation.signs 26 0xa0b9b0a5b065b593a0839053b362a352b052a950635095405210a2b6b2a560a5a065a684b593a083905386726072b3627632a341)) = box27773_10_gram41_run32 := by decide +kernel

private theorem box27773_10_gram41_run : box27773_10_gram40_left.bind (run row27773Orientation.signs 58 0xa0b9b0a5b065b593a0839053b362a352b052a950635095405210a2b6b2a560a5a065a684b593a083905386726072b3627632a3418431a4506350435095402130a2b6b37686a560a5a065b2647054a08390536053b7926372a35263527532a2814051823142314350925032509540853053105210) = box27773_10_gram41_run32 :=
  run_from_eq row27773Orientation.signs 32 26 0xa0b9b0a5b065b593a0839053b362a352b052a950635095405210a2b6b2a560a5a065a684b593a083905386726072b3627632a3418431a4506350435095402130a2b6b37686a560a5a065b2647054a08390536053b7926372a35263527532a2814051823142314350925032509540853053105210 box27773_10_gram41_run0_eq (box27773_10_gram41_run32_eq)

def box27773_10_gram41 : Tree 12 := .close 58 0xa0b9b0a5b065b593a0839053b362a352b052a950635095405210a2b6b2a560a5a065a684b593a083905386726072b3627632a3418431a4506350435095402130a2b6b37686a560a5a065b2647054a08390536053b7926372a35263527532a2814051823142314350925032509540853053105210
private theorem box27773_10_gram41_checked : box27773_10_gram41.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram41_run (by decide +kernel)

private def box27773_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram40_right.bind (run row27773Orientation.signs 26 0x96baa6b9a9b696b4b490a950a65096506450a640954060a5a065b093a0839053b492b062a35260524051a4509250954053105210))).map Grid.toRows)
private def box27773_10_gram42_run0 : Option (Grid 12) := box27773_10_gram42_run0Rows.map Grid.ofRows
private theorem box27773_10_gram42_run0_eq : (box27773_10_gram40_right.bind (run row27773Orientation.signs 26 0x96baa6b9a9b696b4b490a950a65096506450a640954060a5a065b093a0839053b492b062a35260524051a4509250954053105210)) = box27773_10_gram42_run0 := by decide +kernel

private theorem box27773_10_gram42_run : box27773_10_gram40_right.bind (run row27773Orientation.signs 26 0x96baa6b9a9b696b4b490a950a65096506450a640954060a5a065b093a0839053b492b062a35260524051a4509250954053105210) = box27773_10_gram42_run0 :=
  box27773_10_gram42_run0_eq

def box27773_10_gram42 : Tree 12 := .close 26 0x96baa6b9a9b696b4b490a950a65096506450a640954060a5a065b093a0839053b492b062a35260524051a4509250954053105210
private theorem box27773_10_gram42_checked : box27773_10_gram42.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram42_run (by decide +kernel)

def box27773_10_gram40 : Tree 12 := .split 14 0xa2b6a08397539053a621a3219540a2b69053a621b264423140314350 0 5 (63830717981988) box27773_10_gram41 box27773_10_gram42
private theorem box27773_10_gram40_checked : box27773_10_gram40.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram40_run box27773_10_gram40_left_eq box27773_10_gram40_right_eq box27773_10_gram41_checked box27773_10_gram42_checked

def box27773_10_gram38 : Tree 12 := .split 19 0xa673a352763261328031a475a265b264637243726352615275328132a781a281425153215210 0 5 (52951875726874) box27773_10_gram39 box27773_10_gram40
private theorem box27773_10_gram38_checked : box27773_10_gram38.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram38_run box27773_10_gram38_left_eq box27773_10_gram38_right_eq box27773_10_gram39_checked box27773_10_gram40_checked

private def box27773_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram37_right.bind (run row27773Orientation.signs 8 0x80318132a28182718132827181328271))).map Grid.toRows)
private def box27773_10_gram43_run0 : Option (Grid 12) := box27773_10_gram43_run0Rows.map Grid.ofRows
private theorem box27773_10_gram43_run0_eq : (box27773_10_gram37_right.bind (run row27773Orientation.signs 8 0x80318132a28182718132827181328271)) = box27773_10_gram43_run0 := by decide +kernel

private theorem box27773_10_gram43_run : box27773_10_gram37_right.bind (run row27773Orientation.signs 8 0x80318132a28182718132827181328271) = box27773_10_gram43_run0 :=
  box27773_10_gram43_run0_eq

private def box27773_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram43_run0 0 0 0 5 (96467244747330) false).map Grid.toRows)
private def box27773_10_gram43_left : Option (Grid 12) := box27773_10_gram43_leftRows.map Grid.ofRows
private theorem box27773_10_gram43_left_eq : splitChild? row27773Orientation.signs box27773_10_gram43_run0 0 0 0 5 (96467244747330) false = box27773_10_gram43_left := by decide +kernel

private def box27773_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram43_run0 0 0 0 5 (96467244747330) true).map Grid.toRows)
private def box27773_10_gram43_right : Option (Grid 12) := box27773_10_gram43_rightRows.map Grid.ofRows
private theorem box27773_10_gram43_right_eq : splitChild? row27773Orientation.signs box27773_10_gram43_run0 0 0 0 5 (96467244747330) true = box27773_10_gram43_right := by decide +kernel

private def box27773_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram43_left.bind (run row27773Orientation.signs 16 0x964060a5a0839053a3219540a265a0659053a621a26561526052405153215210))).map Grid.toRows)
private def box27773_10_gram44_run0 : Option (Grid 12) := box27773_10_gram44_run0Rows.map Grid.ofRows
private theorem box27773_10_gram44_run0_eq : (box27773_10_gram43_left.bind (run row27773Orientation.signs 16 0x964060a5a0839053a3219540a265a0659053a621a26561526052405153215210)) = box27773_10_gram44_run0 := by decide +kernel

private theorem box27773_10_gram44_run : box27773_10_gram43_left.bind (run row27773Orientation.signs 16 0x964060a5a0839053a3219540a265a0659053a621a26561526052405153215210) = box27773_10_gram44_run0 :=
  box27773_10_gram44_run0_eq

private def box27773_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram44_run0 0 0 0 5 (85588402492216) false).map Grid.toRows)
private def box27773_10_gram44_left : Option (Grid 12) := box27773_10_gram44_leftRows.map Grid.ofRows
private theorem box27773_10_gram44_left_eq : splitChild? row27773Orientation.signs box27773_10_gram44_run0 0 0 0 5 (85588402492216) false = box27773_10_gram44_left := by decide +kernel

private def box27773_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram44_run0 0 0 0 5 (85588402492216) true).map Grid.toRows)
private def box27773_10_gram44_right : Option (Grid 12) := box27773_10_gram44_rightRows.map Grid.ofRows
private theorem box27773_10_gram44_right_eq : splitChild? row27773Orientation.signs box27773_10_gram44_run0 0 0 0 5 (85588402492216) true = box27773_10_gram44_right := by decide +kernel

private def box27773_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram44_left.bind (run row27773Orientation.signs 17 0xa640a6b9a9b660a5a083a652a35260524051a950a6509650a4506450954053105210))).map Grid.toRows)
private def box27773_10_gram45_run0 : Option (Grid 12) := box27773_10_gram45_run0Rows.map Grid.ofRows
private theorem box27773_10_gram45_run0_eq : (box27773_10_gram44_left.bind (run row27773Orientation.signs 17 0xa640a6b9a9b660a5a083a652a35260524051a950a6509650a4506450954053105210)) = box27773_10_gram45_run0 := by decide +kernel

private theorem box27773_10_gram45_run : box27773_10_gram44_left.bind (run row27773Orientation.signs 17 0xa640a6b9a9b660a5a083a652a35260524051a950a6509650a4506450954053105210) = box27773_10_gram45_run0 :=
  box27773_10_gram45_run0_eq

def box27773_10_gram45 : Tree 12 := .close 17 0xa640a6b9a9b660a5a083a652a35260524051a950a6509650a4506450954053105210
private theorem box27773_10_gram45_checked : box27773_10_gram45.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram45_run (by decide +kernel)

private def box27773_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram44_right.bind (run row27773Orientation.signs 12 0x8162615282a18231321021a886a5a2658532853053105210))).map Grid.toRows)
private def box27773_10_gram46_run0 : Option (Grid 12) := box27773_10_gram46_run0Rows.map Grid.ofRows
private theorem box27773_10_gram46_run0_eq : (box27773_10_gram44_right.bind (run row27773Orientation.signs 12 0x8162615282a18231321021a886a5a2658532853053105210)) = box27773_10_gram46_run0 := by decide +kernel

private theorem box27773_10_gram46_run : box27773_10_gram44_right.bind (run row27773Orientation.signs 12 0x8162615282a18231321021a886a5a2658532853053105210) = box27773_10_gram46_run0 :=
  box27773_10_gram46_run0_eq

def box27773_10_gram46 : Tree 12 := .close 12 0x8162615282a18231321021a886a5a2658532853053105210
private theorem box27773_10_gram46_checked : box27773_10_gram46.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram46_run (by decide +kernel)

def box27773_10_gram44 : Tree 12 := .split 16 0x964060a5a0839053a3219540a265a0659053a621a26561526052405153215210 0 5 (85588402492216) box27773_10_gram45 box27773_10_gram46
private theorem box27773_10_gram44_checked : box27773_10_gram44.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram44_run box27773_10_gram44_left_eq box27773_10_gram44_right_eq box27773_10_gram45_checked box27773_10_gram46_checked

private def box27773_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram43_right.bind (run row27773Orientation.signs 32 0xa0626052a632a28152618231a32163216150a1206120321063b921a8b37660a5a175a26596b4b794b764a0839753a382635260527532813282a1a781a281a32152a0b4906450964075a860a5a165a065b064a0839053a382b062a7327632813282a1a281a621b4a0a4506450615095406340612063ba60a5b2a3a0839053a382813282a1a621a321a265a065b032a6214350615260524051853053105210))).map Grid.toRows)
private def box27773_10_gram47_run0 : Option (Grid 12) := box27773_10_gram47_run0Rows.map Grid.ofRows
private theorem box27773_10_gram47_run0_eq : (box27773_10_gram43_right.bind (run row27773Orientation.signs 32 0xa0626052a632a28152618231a32163216150a1206120321063b921a8b37660a5a175a26596b4b794b764a0839753a382635260527532813282a1a781a281a32152a0b4906450964075a860a5a165a065b064a0839053a382b062a7327632813282a1a281a621b4a0a4506450615095406340612063ba60a5b2a3a0839053a382813282a1a621a321a265a065b032a6214350615260524051853053105210)) = box27773_10_gram47_run0 := by decide +kernel

private def box27773_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram47_run0.bind (run row27773Orientation.signs 32 0xa0626052a632a28152618231a32163216150a1206120321063b921a8b37660a5a175a26596b4b794b764a0839753a382635260527532813282a1a781a281a32152a0b4906450964075a860a5a165a065b064a0839053a382b062a7327632))).map Grid.toRows)
private def box27773_10_gram47_run32 : Option (Grid 12) := box27773_10_gram47_run32Rows.map Grid.ofRows
private theorem box27773_10_gram47_run32_eq : (box27773_10_gram47_run0.bind (run row27773Orientation.signs 32 0xa0626052a632a28152618231a32163216150a1206120321063b921a8b37660a5a175a26596b4b794b764a0839753a382635260527532813282a1a781a281a32152a0b4906450964075a860a5a165a065b064a0839053a382b062a7327632)) = box27773_10_gram47_run32 := by decide +kernel

private def box27773_10_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram47_run32.bind (run row27773Orientation.signs 15 0xa0626052a632a28152618231a32163216150a1206120321063b921a8b376))).map Grid.toRows)
private def box27773_10_gram47_run64 : Option (Grid 12) := box27773_10_gram47_run64Rows.map Grid.ofRows
private theorem box27773_10_gram47_run64_eq : (box27773_10_gram47_run32.bind (run row27773Orientation.signs 15 0xa0626052a632a28152618231a32163216150a1206120321063b921a8b376)) = box27773_10_gram47_run64 := by decide +kernel

private theorem box27773_10_gram47_run : box27773_10_gram43_right.bind (run row27773Orientation.signs 79 0xa0626052a632a28152618231a32163216150a1206120321063b921a8b37660a5a175a26596b4b794b764a0839753a382635260527532813282a1a781a281a32152a0b4906450964075a860a5a165a065b064a0839053a382b062a7327632813282a1a281a621b4a0a4506450615095406340612063ba60a5b2a3a0839053a382813282a1a621a321a265a065b032a6214350615260524051853053105210) = box27773_10_gram47_run64 :=
  run_from_eq row27773Orientation.signs 32 47 0xa0626052a632a28152618231a32163216150a1206120321063b921a8b37660a5a175a26596b4b794b764a0839753a382635260527532813282a1a781a281a32152a0b4906450964075a860a5a165a065b064a0839053a382b062a7327632813282a1a281a621b4a0a4506450615095406340612063ba60a5b2a3a0839053a382813282a1a621a321a265a065b032a6214350615260524051853053105210 box27773_10_gram47_run0_eq (run_from_eq row27773Orientation.signs 32 15 0xa0626052a632a28152618231a32163216150a1206120321063b921a8b37660a5a175a26596b4b794b764a0839753a382635260527532813282a1a781a281a32152a0b4906450964075a860a5a165a065b064a0839053a382b062a7327632 box27773_10_gram47_run32_eq (box27773_10_gram47_run64_eq))

def box27773_10_gram47 : Tree 12 := .close 79 0xa0626052a632a28152618231a32163216150a1206120321063b921a8b37660a5a175a26596b4b794b764a0839753a382635260527532813282a1a781a281a32152a0b4906450964075a860a5a165a065b064a0839053a382b062a7327632813282a1a281a621b4a0a4506450615095406340612063ba60a5b2a3a0839053a382813282a1a621a321a265a065b032a6214350615260524051853053105210
private theorem box27773_10_gram47_checked : box27773_10_gram47.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram47_run (by decide +kernel)

def box27773_10_gram43 : Tree 12 := .split 8 0x80318132a28182718132827181328271 0 5 (96467244747330) box27773_10_gram44 box27773_10_gram47
private theorem box27773_10_gram43_checked : box27773_10_gram43.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram43_run box27773_10_gram43_left_eq box27773_10_gram43_right_eq box27773_10_gram44_checked box27773_10_gram47_checked

def box27773_10_gram37 : Tree 12 := .split 19 0x713282317321213032102130321081322130321021303210a287764280328271823121303210 0 5 (74709560237102) box27773_10_gram38 box27773_10_gram43
theorem box27773_10_gram37_checked : box27773_10_gram37.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram37_run box27773_10_gram37_left_eq box27773_10_gram37_right_eq box27773_10_gram38_checked box27773_10_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

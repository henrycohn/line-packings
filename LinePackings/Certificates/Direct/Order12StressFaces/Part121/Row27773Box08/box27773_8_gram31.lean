module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.Bounds

/-! # Gram checks for row 27773 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram1_right.bind (run row27773Orientation.signs 32 0x60728132613270328271823173212130321063728132827121303210813282712130321081328231213032102130321021303210a28776428032827121303210))).map Grid.toRows)
private def box27773_8_gram31_run0 : Option (Grid 12) := box27773_8_gram31_run0Rows.map Grid.ofRows
private theorem box27773_8_gram31_run0_eq : (box27773_8_gram1_right.bind (run row27773Orientation.signs 32 0x60728132613270328271823173212130321063728132827121303210813282712130321081328231213032102130321021303210a28776428032827121303210)) = box27773_8_gram31_run0 := by decide +kernel

private theorem box27773_8_gram31_run : box27773_8_gram1_right.bind (run row27773Orientation.signs 32 0x60728132613270328271823173212130321063728132827121303210813282712130321081328231213032102130321021303210a28776428032827121303210) = box27773_8_gram31_run0 :=
  box27773_8_gram31_run0_eq

private def box27773_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram31_run0 0 0 0 5 (72727922300022) false).map Grid.toRows)
private def box27773_8_gram31_left : Option (Grid 12) := box27773_8_gram31_leftRows.map Grid.ofRows
private theorem box27773_8_gram31_left_eq : splitChild? row27773Orientation.signs box27773_8_gram31_run0 0 0 0 5 (72727922300022) false = box27773_8_gram31_left := by decide +kernel

private def box27773_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram31_run0 0 0 0 5 (72727922300022) true).map Grid.toRows)
private def box27773_8_gram31_right : Option (Grid 12) := box27773_8_gram31_rightRows.map Grid.ofRows
private theorem box27773_8_gram31_right_eq : splitChild? row27773Orientation.signs box27773_8_gram31_run0 0 0 0 5 (72727922300022) true = box27773_8_gram31_right := by decide +kernel

private def box27773_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram31_left.bind (run row27773Orientation.signs 32 0x80314031a621b264a67390534372604276328132a781a28182714231a32143509540a475a265715490534372a35263526152853275328132a281827153215210))).map Grid.toRows)
private def box27773_8_gram32_run0 : Option (Grid 12) := box27773_8_gram32_run0Rows.map Grid.ofRows
private theorem box27773_8_gram32_run0_eq : (box27773_8_gram31_left.bind (run row27773Orientation.signs 32 0x80314031a621b264a67390534372604276328132a781a28182714231a32143509540a475a265715490534372a35263526152853275328132a281827153215210)) = box27773_8_gram32_run0 := by decide +kernel

private theorem box27773_8_gram32_run : box27773_8_gram31_left.bind (run row27773Orientation.signs 32 0x80314031a621b264a67390534372604276328132a781a28182714231a32143509540a475a265715490534372a35263526152853275328132a281827153215210) = box27773_8_gram32_run0 :=
  box27773_8_gram32_run0_eq

private def box27773_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram32_run0 0 0 0 5 (50675121975325) false).map Grid.toRows)
private def box27773_8_gram32_left : Option (Grid 12) := box27773_8_gram32_leftRows.map Grid.ofRows
private theorem box27773_8_gram32_left_eq : splitChild? row27773Orientation.signs box27773_8_gram32_run0 0 0 0 5 (50675121975325) false = box27773_8_gram32_left := by decide +kernel

private def box27773_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram32_run0 0 0 0 5 (50675121975325) true).map Grid.toRows)
private def box27773_8_gram32_right : Option (Grid 12) := box27773_8_gram32_rightRows.map Grid.ofRows
private theorem box27773_8_gram32_right_eq : splitChild? row27773Orientation.signs box27773_8_gram32_run0 0 0 0 5 (50675121975325) true = box27773_8_gram32_right := by decide +kernel

private def box27773_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram32_left.bind (run row27773Orientation.signs 32 0xb0a5b065b574b764b593a0836072b362b062a35276327532b7a1a781a28153417321b49043509540a2b6b2a5b495a265b165a165b06571547054b593b193a67391539053b362b062a35263526152605276327532405153414031502163504350915095405210))).map Grid.toRows)
private def box27773_8_gram33_run0 : Option (Grid 12) := box27773_8_gram33_run0Rows.map Grid.ofRows
private theorem box27773_8_gram33_run0_eq : (box27773_8_gram32_left.bind (run row27773Orientation.signs 32 0xb0a5b065b574b764b593a0836072b362b062a35276327532b7a1a781a28153417321b49043509540a2b6b2a5b495a265b165a165b06571547054b593b193a67391539053b362b062a35263526152605276327532405153414031502163504350915095405210)) = box27773_8_gram33_run0 := by decide +kernel

private def box27773_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram33_run0.bind (run row27773Orientation.signs 19 0xb0a5b065b574b764b593a0836072b362b062a35276327532b7a1a781a28153417321b4904350))).map Grid.toRows)
private def box27773_8_gram33_run32 : Option (Grid 12) := box27773_8_gram33_run32Rows.map Grid.ofRows
private theorem box27773_8_gram33_run32_eq : (box27773_8_gram33_run0.bind (run row27773Orientation.signs 19 0xb0a5b065b574b764b593a0836072b362b062a35276327532b7a1a781a28153417321b4904350)) = box27773_8_gram33_run32 := by decide +kernel

private theorem box27773_8_gram33_run : box27773_8_gram32_left.bind (run row27773Orientation.signs 51 0xb0a5b065b574b764b593a0836072b362b062a35276327532b7a1a781a28153417321b49043509540a2b6b2a5b495a265b165a165b06571547054b593b193a67391539053b362b062a35263526152605276327532405153414031502163504350915095405210) = box27773_8_gram33_run32 :=
  run_from_eq row27773Orientation.signs 32 19 0xb0a5b065b574b764b593a0836072b362b062a35276327532b7a1a781a28153417321b49043509540a2b6b2a5b495a265b165a165b06571547054b593b193a67391539053b362b062a35263526152605276327532405153414031502163504350915095405210 box27773_8_gram33_run0_eq (box27773_8_gram33_run32_eq)

def box27773_8_gram33 : Tree 12 := .close 51 0xb0a5b065b574b764b593a0836072b362b062a35276327532b7a1a781a28153417321b49043509540a2b6b2a5b495a265b165a165b06571547054b593b193a67391539053b362b062a35263526152605276327532405153414031502163504350915095405210
private theorem box27773_8_gram33_checked : box27773_8_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram33_run (by decide +kernel)

private def box27773_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram32_right.bind (run row27773Orientation.signs 32 0xa2b660a5a083a621a321a2b661a4a621a450a2b661a4a083a352a621a321a450a2b661a4a08397539053a352a621a321a4509540a2b661a4a0839053a621a321a4509540a2b6a0839053a352a621a3219540a2b661a4a450a0839053a352a621a3219540a2b686a5a065b2644051423143508530))).map Grid.toRows)
private def box27773_8_gram34_run0 : Option (Grid 12) := box27773_8_gram34_run0Rows.map Grid.ofRows
private theorem box27773_8_gram34_run0_eq : (box27773_8_gram32_right.bind (run row27773Orientation.signs 32 0xa2b660a5a083a621a321a2b661a4a621a450a2b661a4a083a352a621a321a450a2b661a4a08397539053a352a621a321a4509540a2b661a4a0839053a621a321a4509540a2b6a0839053a352a621a3219540a2b661a4a450a0839053a352a621a3219540a2b686a5a065b2644051423143508530)) = box27773_8_gram34_run0 := by decide +kernel

private def box27773_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram34_run0.bind (run row27773Orientation.signs 26 0xa2b660a5a083a621a321a2b661a4a621a450a2b661a4a083a352a621a321a450a2b661a4a08397539053a352a621a321a4509540))).map Grid.toRows)
private def box27773_8_gram34_run32 : Option (Grid 12) := box27773_8_gram34_run32Rows.map Grid.ofRows
private theorem box27773_8_gram34_run32_eq : (box27773_8_gram34_run0.bind (run row27773Orientation.signs 26 0xa2b660a5a083a621a321a2b661a4a621a450a2b661a4a083a352a621a321a450a2b661a4a08397539053a352a621a321a4509540)) = box27773_8_gram34_run32 := by decide +kernel

private theorem box27773_8_gram34_run : box27773_8_gram32_right.bind (run row27773Orientation.signs 58 0xa2b660a5a083a621a321a2b661a4a621a450a2b661a4a083a352a621a321a450a2b661a4a08397539053a352a621a321a4509540a2b661a4a0839053a621a321a4509540a2b6a0839053a352a621a3219540a2b661a4a450a0839053a352a621a3219540a2b686a5a065b2644051423143508530) = box27773_8_gram34_run32 :=
  run_from_eq row27773Orientation.signs 32 26 0xa2b660a5a083a621a321a2b661a4a621a450a2b661a4a083a352a621a321a450a2b661a4a08397539053a352a621a321a4509540a2b661a4a0839053a621a321a4509540a2b6a0839053a352a621a3219540a2b661a4a450a0839053a352a621a3219540a2b686a5a065b2644051423143508530 box27773_8_gram34_run0_eq (box27773_8_gram34_run32_eq)

private def box27773_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram34_run32 0 0 0 5 (61701522137673) false).map Grid.toRows)
private def box27773_8_gram34_left : Option (Grid 12) := box27773_8_gram34_leftRows.map Grid.ofRows
private theorem box27773_8_gram34_left_eq : splitChild? row27773Orientation.signs box27773_8_gram34_run32 0 0 0 5 (61701522137673) false = box27773_8_gram34_left := by decide +kernel

private def box27773_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram34_run32 0 0 0 5 (61701522137673) true).map Grid.toRows)
private def box27773_8_gram34_right : Option (Grid 12) := box27773_8_gram34_rightRows.map Grid.ofRows
private theorem box27773_8_gram34_right_eq : splitChild? row27773Orientation.signs box27773_8_gram34_run32 0 0 0 5 (61701522137673) true = box27773_8_gram34_right := by decide +kernel

private def box27773_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram34_left.bind (run row27773Orientation.signs 32 0x64a06490a45096ba90baa6b9a0b9a9b660a5b065a065a684b064b593a0839653905386726072b362a3527632a281a341843182317321b490a9509650a4506350435095402130a2b6847686a560a5b495a065a684b2647054b093a08390536053b59286726372b062a352635260527632853275328132a2814051a3418431823142317321a45063504350925032509540853053105210))).map Grid.toRows)
private def box27773_8_gram35_run0 : Option (Grid 12) := box27773_8_gram35_run0Rows.map Grid.ofRows
private theorem box27773_8_gram35_run0_eq : (box27773_8_gram34_left.bind (run row27773Orientation.signs 32 0x64a06490a45096ba90baa6b9a0b9a9b660a5b065a065a684b064b593a0839653905386726072b362a3527632a281a341843182317321b490a9509650a4506350435095402130a2b6847686a560a5b495a065a684b2647054b093a08390536053b59286726372b062a352635260527632853275328132a2814051a3418431823142317321a45063504350925032509540853053105210)) = box27773_8_gram35_run0 := by decide +kernel

private def box27773_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram35_run0.bind (run row27773Orientation.signs 32 0x64a06490a45096ba90baa6b9a0b9a9b660a5b065a065a684b064b593a0839653905386726072b362a3527632a281a341843182317321b490a9509650a4506350435095402130a2b6847686a560a5b495a065a684b264))).map Grid.toRows)
private def box27773_8_gram35_run32 : Option (Grid 12) := box27773_8_gram35_run32Rows.map Grid.ofRows
private theorem box27773_8_gram35_run32_eq : (box27773_8_gram35_run0.bind (run row27773Orientation.signs 32 0x64a06490a45096ba90baa6b9a0b9a9b660a5b065a065a684b064b593a0839653905386726072b362a3527632a281a341843182317321b490a9509650a4506350435095402130a2b6847686a560a5b495a065a684b264)) = box27773_8_gram35_run32 := by decide +kernel

private def box27773_8_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram35_run32.bind (run row27773Orientation.signs 11 0x64a06490a45096ba90baa6b9a0b9a9b660a5b065a065))).map Grid.toRows)
private def box27773_8_gram35_run64 : Option (Grid 12) := box27773_8_gram35_run64Rows.map Grid.ofRows
private theorem box27773_8_gram35_run64_eq : (box27773_8_gram35_run32.bind (run row27773Orientation.signs 11 0x64a06490a45096ba90baa6b9a0b9a9b660a5b065a065)) = box27773_8_gram35_run64 := by decide +kernel

private theorem box27773_8_gram35_run : box27773_8_gram34_left.bind (run row27773Orientation.signs 75 0x64a06490a45096ba90baa6b9a0b9a9b660a5b065a065a684b064b593a0839653905386726072b362a3527632a281a341843182317321b490a9509650a4506350435095402130a2b6847686a560a5b495a065a684b2647054b093a08390536053b59286726372b062a352635260527632853275328132a2814051a3418431823142317321a45063504350925032509540853053105210) = box27773_8_gram35_run64 :=
  run_from_eq row27773Orientation.signs 32 43 0x64a06490a45096ba90baa6b9a0b9a9b660a5b065a065a684b064b593a0839653905386726072b362a3527632a281a341843182317321b490a9509650a4506350435095402130a2b6847686a560a5b495a065a684b2647054b093a08390536053b59286726372b062a352635260527632853275328132a2814051a3418431823142317321a45063504350925032509540853053105210 box27773_8_gram35_run0_eq (run_from_eq row27773Orientation.signs 32 11 0x64a06490a45096ba90baa6b9a0b9a9b660a5b065a065a684b064b593a0839653905386726072b362a3527632a281a341843182317321b490a9509650a4506350435095402130a2b6847686a560a5b495a065a684b264 box27773_8_gram35_run32_eq (box27773_8_gram35_run64_eq))

def box27773_8_gram35 : Tree 12 := .close 75 0x64a06490a45096ba90baa6b9a0b9a9b660a5b065a065a684b064b593a0839653905386726072b362a3527632a281a341843182317321b490a9509650a4506350435095402130a2b6847686a560a5b495a065a684b2647054b093a08390536053b59286726372b062a352635260527632853275328132a2814051a3418431823142317321a45063504350925032509540853053105210
private theorem box27773_8_gram35_checked : box27773_8_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram35_run (by decide +kernel)

private def box27773_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram34_right.bind (run row27773Orientation.signs 32 0x21a8a2b6b296b2a5a16596b4b593a28392536182a35282a1a321b490a6509650b37686a560a5a265a065b0939053b792b492b06263526152605276328532635092509540853053105210))).map Grid.toRows)
private def box27773_8_gram36_run0 : Option (Grid 12) := box27773_8_gram36_run0Rows.map Grid.ofRows
private theorem box27773_8_gram36_run0_eq : (box27773_8_gram34_right.bind (run row27773Orientation.signs 32 0x21a8a2b6b296b2a5a16596b4b593a28392536182a35282a1a321b490a6509650b37686a560a5a265a065b0939053b792b492b06263526152605276328532635092509540853053105210)) = box27773_8_gram36_run0 := by decide +kernel

private def box27773_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram36_run0.bind (run row27773Orientation.signs 5 0x21a8a2b6b296b2a5a165))).map Grid.toRows)
private def box27773_8_gram36_run32 : Option (Grid 12) := box27773_8_gram36_run32Rows.map Grid.ofRows
private theorem box27773_8_gram36_run32_eq : (box27773_8_gram36_run0.bind (run row27773Orientation.signs 5 0x21a8a2b6b296b2a5a165)) = box27773_8_gram36_run32 := by decide +kernel

private theorem box27773_8_gram36_run : box27773_8_gram34_right.bind (run row27773Orientation.signs 37 0x21a8a2b6b296b2a5a16596b4b593a28392536182a35282a1a321b490a6509650b37686a560a5a265a065b0939053b792b492b06263526152605276328532635092509540853053105210) = box27773_8_gram36_run32 :=
  run_from_eq row27773Orientation.signs 32 5 0x21a8a2b6b296b2a5a16596b4b593a28392536182a35282a1a321b490a6509650b37686a560a5a265a065b0939053b792b492b06263526152605276328532635092509540853053105210 box27773_8_gram36_run0_eq (box27773_8_gram36_run32_eq)

def box27773_8_gram36 : Tree 12 := .close 37 0x21a8a2b6b296b2a5a16596b4b593a28392536182a35282a1a321b490a6509650b37686a560a5a265a065b0939053b792b492b06263526152605276328532635092509540853053105210
private theorem box27773_8_gram36_checked : box27773_8_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram36_run (by decide +kernel)

def box27773_8_gram34 : Tree 12 := .split 58 0xa2b660a5a083a621a321a2b661a4a621a450a2b661a4a083a352a621a321a450a2b661a4a08397539053a352a621a321a4509540a2b661a4a0839053a621a321a4509540a2b6a0839053a352a621a3219540a2b661a4a450a0839053a352a621a3219540a2b686a5a065b2644051423143508530 0 5 (61701522137673) box27773_8_gram35 box27773_8_gram36
private theorem box27773_8_gram34_checked : box27773_8_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram34_run box27773_8_gram34_left_eq box27773_8_gram34_right_eq box27773_8_gram35_checked box27773_8_gram36_checked

def box27773_8_gram32 : Tree 12 := .split 32 0x80314031a621b264a67390534372604276328132a781a28182714231a32143509540a475a265715490534372a35263526152853275328132a281827153215210 0 5 (50675121975325) box27773_8_gram33 box27773_8_gram34
private theorem box27773_8_gram32_checked : box27773_8_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram32_run box27773_8_gram32_left_eq box27773_8_gram32_right_eq box27773_8_gram33_checked box27773_8_gram34_checked

private def box27773_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram31_right.bind (run row27773Orientation.signs 5 0x8031a321a283a2814051))).map Grid.toRows)
private def box27773_8_gram37_run0 : Option (Grid 12) := box27773_8_gram37_run0Rows.map Grid.ofRows
private theorem box27773_8_gram37_run0_eq : (box27773_8_gram31_right.bind (run row27773Orientation.signs 5 0x8031a321a283a2814051)) = box27773_8_gram37_run0 := by decide +kernel

private theorem box27773_8_gram37_run : box27773_8_gram31_right.bind (run row27773Orientation.signs 5 0x8031a321a283a2814051) = box27773_8_gram37_run0 :=
  box27773_8_gram37_run0_eq

private def box27773_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram37_run0 0 0 0 5 (94780722624718) false).map Grid.toRows)
private def box27773_8_gram37_left : Option (Grid 12) := box27773_8_gram37_leftRows.map Grid.ofRows
private theorem box27773_8_gram37_left_eq : splitChild? row27773Orientation.signs box27773_8_gram37_run0 0 0 0 5 (94780722624718) false = box27773_8_gram37_left := by decide +kernel

private def box27773_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram37_run0 0 0 0 5 (94780722624718) true).map Grid.toRows)
private def box27773_8_gram37_right : Option (Grid 12) := box27773_8_gram37_rightRows.map Grid.ofRows
private theorem box27773_8_gram37_right_eq : splitChild? row27773Orientation.signs box27773_8_gram37_run0 0 0 0 5 (94780722624718) true = box27773_8_gram37_right := by decide +kernel

private def box27773_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram37_left.bind (run row27773Orientation.signs 32 0xa162a281a6b9a9b6a16561828132a621a95096509540612096baa9b686a560a5a0839053853282a1a621a321a950965096409540612060a5a265a065a0839053a352a621a3219540a265a6539053635261526052405153219540853053105210))).map Grid.toRows)
private def box27773_8_gram38_run0 : Option (Grid 12) := box27773_8_gram38_run0Rows.map Grid.ofRows
private theorem box27773_8_gram38_run0_eq : (box27773_8_gram37_left.bind (run row27773Orientation.signs 32 0xa162a281a6b9a9b6a16561828132a621a95096509540612096baa9b686a560a5a0839053853282a1a621a321a950965096409540612060a5a265a065a0839053a352a621a3219540a265a6539053635261526052405153219540853053105210)) = box27773_8_gram38_run0 := by decide +kernel

private def box27773_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram38_run0.bind (run row27773Orientation.signs 16 0xa162a281a6b9a9b6a16561828132a621a95096509540612096baa9b686a560a5))).map Grid.toRows)
private def box27773_8_gram38_run32 : Option (Grid 12) := box27773_8_gram38_run32Rows.map Grid.ofRows
private theorem box27773_8_gram38_run32_eq : (box27773_8_gram38_run0.bind (run row27773Orientation.signs 16 0xa162a281a6b9a9b6a16561828132a621a95096509540612096baa9b686a560a5)) = box27773_8_gram38_run32 := by decide +kernel

private theorem box27773_8_gram38_run : box27773_8_gram37_left.bind (run row27773Orientation.signs 48 0xa162a281a6b9a9b6a16561828132a621a95096509540612096baa9b686a560a5a0839053853282a1a621a321a950965096409540612060a5a265a065a0839053a352a621a3219540a265a6539053635261526052405153219540853053105210) = box27773_8_gram38_run32 :=
  run_from_eq row27773Orientation.signs 32 16 0xa162a281a6b9a9b6a16561828132a621a95096509540612096baa9b686a560a5a0839053853282a1a621a321a950965096409540612060a5a265a065a0839053a352a621a3219540a265a6539053635261526052405153219540853053105210 box27773_8_gram38_run0_eq (box27773_8_gram38_run32_eq)

def box27773_8_gram38 : Tree 12 := .close 48 0xa162a281a6b9a9b6a16561828132a621a95096509540612096baa9b686a560a5a0839053853282a1a621a321a950965096409540612060a5a265a065a0839053a352a621a3219540a265a6539053635261526052405153219540853053105210
private theorem box27773_8_gram38_checked : box27773_8_gram38.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram38_run (by decide +kernel)

private def box27773_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram37_right.bind (run row27773Orientation.signs 25 0x218686a561a521a5a283a382a1828532813282a1a2818231a6218621a3215210321021a886a5a265a6216152853053105210))).map Grid.toRows)
private def box27773_8_gram39_run0 : Option (Grid 12) := box27773_8_gram39_run0Rows.map Grid.ofRows
private theorem box27773_8_gram39_run0_eq : (box27773_8_gram37_right.bind (run row27773Orientation.signs 25 0x218686a561a521a5a283a382a1828532813282a1a2818231a6218621a3215210321021a886a5a265a6216152853053105210)) = box27773_8_gram39_run0 := by decide +kernel

private theorem box27773_8_gram39_run : box27773_8_gram37_right.bind (run row27773Orientation.signs 25 0x218686a561a521a5a283a382a1828532813282a1a2818231a6218621a3215210321021a886a5a265a6216152853053105210) = box27773_8_gram39_run0 :=
  box27773_8_gram39_run0_eq

def box27773_8_gram39 : Tree 12 := .close 25 0x218686a561a521a5a283a382a1828532813282a1a2818231a6218621a3215210321021a886a5a265a6216152853053105210
private theorem box27773_8_gram39_checked : box27773_8_gram39.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram39_run (by decide +kernel)

def box27773_8_gram37 : Tree 12 := .split 5 0x8031a321a283a2814051 0 5 (94780722624718) box27773_8_gram38 box27773_8_gram39
private theorem box27773_8_gram37_checked : box27773_8_gram37.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram37_run box27773_8_gram37_left_eq box27773_8_gram37_right_eq box27773_8_gram38_checked box27773_8_gram39_checked

def box27773_8_gram31 : Tree 12 := .split 32 0x60728132613270328271823173212130321063728132827121303210813282712130321081328231213032102130321021303210a28776428032827121303210 0 5 (72727922300022) box27773_8_gram32 box27773_8_gram37
theorem box27773_8_gram31_checked : box27773_8_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram31_run box27773_8_gram31_left_eq box27773_8_gram31_right_eq box27773_8_gram32_checked box27773_8_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
